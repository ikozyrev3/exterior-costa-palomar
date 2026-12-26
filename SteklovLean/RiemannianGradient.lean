module

public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Topology.VectorBundle.FiniteDimensional

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The gradient of a covector field on a Riemannian bundle is continuous

This is the piece of infrastructure a Sobolev space on a manifold cannot do without.  `|df|_g` and
the gradient field are what `W^{1,2}` is built from, and both are meaningless until one knows that
raising an index — passing from `df` to `∇f` through the metric — preserves continuity.  Mathlib
has Riemannian bundles (`IsContinuousRiemannianBundle`) and it has the fibrewise Riesz
isomorphism, but nothing joining them: no statement that the fibrewise Riesz map varies
continuously with the base point.

The proof is the classical one, made explicit.  Over a trivialization the metric is a continuous
family of Gram matrices in a frame, raising an index is solving a linear system, and inverting a
matrix is continuous.  Nothing here is about manifolds; it is a statement about vector bundles.

## Main results

* `frame`, `gram` — the frame induced by a trivialization and its Gram matrix, both continuous.
* `isUnit_gramOp` — the Gram operator is invertible: a Gram matrix of a basis is nondegenerate.
* `continuousAt_gradient` — **if the components of a covector field along a continuous frame are
  continuous, its metric dual is a continuous section.**
* `tendsto_norm_of_tendsto_components` — pointwise: a covector whose components along the frame
  are small is small.  This is what turns "the components of `df` vanish" into "`|df|_g` vanishes",
  and it needs no uniformity in the base point, so no continuity.
-/

open Bundle Set Module Filter
open scoped Topology ContDiff Manifold

noncomputable section

namespace SteklovLean.RiemannianGradient

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-! ## 1. The frame of a trivialization -/

/-- the frame of `E x` obtained by pushing a basis of the model fibre through a trivialization -/
def frame (τ : Trivialization F (π F E)) [τ.IsLinear ℝ] (eb : Basis ι ℝ F) (i : ι) (x : B) :
    E x := τ.symmL ℝ x (eb i)

variable (τ : Trivialization F (π F E)) [τ.IsLinear ℝ] (eb : Basis ι ℝ F)

omit [VectorBundle ℝ F E] [Fintype ι] [DecidableEq ι] in
theorem continuousOn_frame (i : ι) :
    ContinuousOn (fun x ↦ (frame τ eb i x : TotalSpace F E)) τ.baseSet := by
  have hmap : MapsTo (fun x : B ↦ (x, eb i)) τ.baseSet (τ.baseSet ×ˢ (univ : Set F)) := by
    intro x hx
    exact ⟨hx, mem_univ _⟩
  have hcomp : ContinuousOn
      (fun x : B ↦ (TotalSpace.mk' F x (τ.symm x (eb i)))) τ.baseSet :=
    τ.continuousOn_symm.comp ((continuous_id.prodMk continuous_const).continuousOn) hmap
  refine hcomp.congr (fun x hx ↦ ?_)
  simp [frame, τ.symmL_apply hx]

/-- the frame really is a basis of the fibre -/
def frameBasis {x : B} (hx : x ∈ τ.baseSet) : Basis ι ℝ (E x) :=
  eb.map (τ.continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv

omit [VectorBundle ℝ F E] [Fintype ι] [DecidableEq ι] in
theorem frameBasis_apply {x : B} (hx : x ∈ τ.baseSet) (i : ι) :
    frameBasis τ eb hx i = frame τ eb i x := by
  have h : ((τ.continuousLinearEquivAt ℝ x hx).symm : F → E x) = τ.symmL ℝ x :=
    τ.symm_continuousLinearEquivAt_eq hx
  show (τ.continuousLinearEquivAt ℝ x hx).symm (eb i) = τ.symmL ℝ x (eb i)
  rw [← h]


section GramSchmidtFin2

variable [FiniteDimensional ℝ F]


end GramSchmidtFin2

omit [Fintype ι] [DecidableEq ι] in
/-- On the base set, the frame used for the Gram calculation is exactly Mathlib's atlas local
frame.  The equality makes the existing smooth-local-frame API available without claiming that a
trivialization's junk values outside its base set carry geometric meaning. -/
theorem frame_eq_localFrame_of_mem [MemTrivializationAtlas τ] {x : B} (hx : x ∈ τ.baseSet)
    (i : ι) : frame τ eb i x = τ.localFrame eb i x := by
  rw [τ.localFrame_apply_of_mem_baseSet eb hx]
  change τ.symmL ℝ x (eb i) = (τ.linearEquivAt ℝ x hx).symm (eb i)
  rw [τ.linearEquivAt_symm_apply]
  exact τ.symmL_apply (R := ℝ) hx (eb i)

omit [Fintype ι] [DecidableEq ι] in
/-- An atlas local trivialization supplies `C^n` regularity for the Gram frame at every point of
its base set.  This is a local fact about the actual frame used in the Riesz construction, not a
global frame or a chart-overlap assertion. -/
theorem contMDiffAt_frame_of_mem
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B] {n : ℕ∞ω}
    [ContMDiffVectorBundle n F E IB] [MemTrivializationAtlas τ] {x : B}
    (hx : x ∈ τ.baseSet) (i : ι) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ (frame τ eb i y : TotalSpace F E)) x := by
  have hlocal := contMDiffAt_localFrame_of_mem (I := IB) n τ eb i hx
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [τ.open_baseSet.mem_nhds hx] with y hy
  exact congrArg (TotalSpace.mk' F y) (frame_eq_localFrame_of_mem τ eb hy i)


/-- the linear combination map of the basis, as a continuous linear map -/
def combo : (ι → ℝ) →L[ℝ] F :=
  LinearMap.toContinuousLinearMap (eb.equivFun.symm : (ι → ℝ) →ₗ[ℝ] F)

omit [DecidableEq ι] in
theorem combo_apply (a : ι → ℝ) : combo eb a = ∑ j, a j • eb j := eb.equivFun_symm_apply a

omit [VectorBundle ℝ F E] [Fintype ι] [DecidableEq ι] in
/-- a vector orthogonal to the whole frame is zero -/
theorem eq_zero_of_inner_frame_eq_zero {x : B} (hx : x ∈ τ.baseSet) {w : E x}
    (h : ∀ i, ⟪w, frame τ eb i x⟫ = 0) : w = 0 := by
  have hbasis := frameBasis τ eb hx
  have hspan : ∀ v : E x, ⟪w, v⟫ = 0 := by
    intro v
    have hv : v ∈ Submodule.span ℝ (Set.range (fun i ↦ frame τ eb i x)) := by
      have hr : Set.range (fun i ↦ frame τ eb i x) = Set.range (frameBasis τ eb hx) := by
        ext y
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨i, (frameBasis_apply τ eb hx i)⟩
        · rintro ⟨i, rfl⟩
          exact ⟨i, (frameBasis_apply τ eb hx i).symm⟩
      rw [hr, (frameBasis τ eb hx).span_eq]
      trivial
    induction hv using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact h i
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [real_inner_smul_right, ha, mul_zero]
  exact inner_self_eq_zero.1 (hspan w)

omit [VectorBundle ℝ F E] [Fintype ι] [DecidableEq ι] in
theorem eq_of_inner_frame_eq {x : B} (hx : x ∈ τ.baseSet) {u u' : E x}
    (h : ∀ i, ⟪u, frame τ eb i x⟫ = ⟪u', frame τ eb i x⟫) : u = u' := by
  have hsub : u - u' = 0 := by
    refine eq_zero_of_inner_frame_eq_zero τ eb hx (fun i ↦ ?_)
    rw [inner_sub_left, h i, sub_self]
  exact sub_eq_zero.1 hsub

/-! ## 2. The Gram operator -/

variable [IsContinuousRiemannianBundle F E]

/-- the Gram matrix of the frame -/
def gram (i j : ι) (x : B) : ℝ := ⟪frame τ eb i x, frame τ eb j x⟫

omit [Fintype ι] [DecidableEq ι] in
theorem continuousOn_gram (i j : ι) : ContinuousOn (gram τ eb i j) τ.baseSet :=
  ContinuousOn.inner_bundle (continuousOn_frame τ eb i) (continuousOn_frame τ eb j)

omit [Fintype ι] [DecidableEq ι] [IsContinuousRiemannianBundle F E] in
/-- A Gram coefficient is `C^n` at a point as soon as the two frame sections are `C^n` there.
This uses the smooth Riemannian-metric hypothesis, but does not claim that an arbitrary continuous
trivialization frame is smooth; that separate local-frame premise is retained explicitly. -/
theorem contMDiffAt_gram_of_contMDiff_frame
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} [IsContMDiffRiemannianBundle IB n F E] {x : B} (i j : ι)
    (hi : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ (frame τ eb i y : TotalSpace F E)) x)
    (hj : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ (frame τ eb j y : TotalSpace F E)) x) :
    ContMDiffAt IB 𝓘(ℝ, ℝ) n (gram τ eb i j) x := by
  change ContMDiffAt IB 𝓘(ℝ, ℝ) n
    (fun y ↦ ⟪frame τ eb i y, frame τ eb j y⟫) x
  exact hi.inner_bundle hj

/-- the Gram matrix, as an operator on coordinate space -/
def gramOp (x : B) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ∑ i, ∑ j, (gram τ eb i j x) •
    ((ContinuousLinearMap.single ℝ (fun _ : ι ↦ ℝ) i).comp (ContinuousLinearMap.proj j))

omit [IsContinuousRiemannianBundle F E] in
/-- The coordinate Gram operator is `C^n` at a point when its frame sections are `C^n` there.
This is the smooth-metric half of the local Riesz calculation: it remains conditional on the
chosen frame's bundle regularity and does not assert a globally smooth trivialization. -/
theorem contMDiffAt_gramOp_of_contMDiff_frame
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} [IsContMDiffRiemannianBundle IB n F E] {x : B}
    (hframe : ∀ i, ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ (frame τ eb i y : TotalSpace F E)) x) :
    ContMDiffAt IB 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ)) n (gramOp τ eb) x := by
  unfold gramOp
  apply ContMDiffAt.sum
  intro i _
  apply ContMDiffAt.sum
  intro j _
  exact (contMDiffAt_gram_of_contMDiff_frame τ eb IB i j (hframe i) (hframe j)).smul
    contMDiffAt_const

omit [IsContinuousRiemannianBundle F E] in
/-- For an atlas trivialization, the local Gram operator is `C^n` without a separately supplied
frame-smoothness premise.  It uses precisely the standard smooth local frame of a
`ContMDiffVectorBundle`; this remains a pointwise chart statement. -/
theorem contMDiffAt_gramOp_of_atlas
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} [ContMDiffVectorBundle n F E IB] [MemTrivializationAtlas τ]
    [IsContMDiffRiemannianBundle IB n F E] {x : B} (hx : x ∈ τ.baseSet) :
    ContMDiffAt IB 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ)) n (gramOp τ eb) x :=
  contMDiffAt_gramOp_of_contMDiff_frame τ eb IB
    (fun i ↦ contMDiffAt_frame_of_mem τ eb IB hx i)

omit [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] in
theorem gramOp_apply (x : B) (a : ι → ℝ) (k : ι) :
    gramOp τ eb x a k = ∑ j, gram τ eb k j x * a j := by
  simp only [gramOp, sum_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  simp [Pi.single_apply]

theorem continuousOn_gramOp : ContinuousOn (gramOp τ eb) τ.baseSet := by
  refine continuousOn_finsetSum _ (fun i _ ↦ continuousOn_finsetSum _ (fun j _ ↦ ?_))
  exact (continuousOn_gram τ eb i j).smul continuousOn_const

omit [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] in
/-- **The Gram operator of a frame is invertible.** -/
theorem isUnit_gramOp {x : B} (hx : x ∈ τ.baseSet) : IsUnit (gramOp τ eb x) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Function.Injective ((gramOp τ eb x) : (ι → ℝ) → (ι → ℝ)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha'
    set u : E x := ∑ j, a j • frame τ eb j x with hu
    have hzero : ∀ i, ⟪frame τ eb i x, u⟫ = 0 := by
      intro i
      rw [hu, inner_sum]
      have : ∀ j, ⟪frame τ eb i x, a j • frame τ eb j x⟫ = gram τ eb i j x * a j := by
        intro j
        rw [real_inner_smul_right, gram]
        ring
      rw [Finset.sum_congr rfl (fun j _ ↦ this j), ← gramOp_apply τ eb x a i, ha']
      rfl
    have hu0 : u = 0 := by
      refine eq_zero_of_inner_frame_eq_zero τ eb hx (fun i ↦ ?_)
      rw [real_inner_comm]
      exact hzero i
    have hli := (frameBasis τ eb hx).linearIndependent
    have hrep : ∑ j, a j • (frameBasis τ eb hx) j = 0 := by
      rw [Finset.sum_congr rfl (fun j _ ↦ by rw [frameBasis_apply])]
      exact hu0
    have hzeroa := (Fintype.linearIndependent_iff.1 hli) a hrep
    funext k
    exact hzeroa k
  refine ⟨hinj, ?_⟩
  have hlin : Function.Injective ((gramOp τ eb x : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : (ι → ℝ) → (ι → ℝ)) :=
    hinj
  exact (LinearMap.injective_iff_surjective).1 hlin

omit [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] in
/-- On a manifold base, inversion preserves the `C^n` regularity of an invertible Gram operator.
Unlike the Euclidean `ContDiffAt` version, this keeps the manifold source model explicit. -/
theorem contMDiffAt_inverse_gramOp_of_contMDiff_frame
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} {x : B} (hx : x ∈ τ.baseSet)
    (hgram : ContMDiffAt IB 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ)) n (gramOp τ eb) x) :
    ContMDiffAt IB 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ)) n
      (fun y ↦ Ring.inverse (gramOp τ eb y)) x := by
  obtain ⟨u, hu⟩ := isUnit_gramOp τ eb hx
  have hinv : ContMDiffAt 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ))
      𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ)) n Ring.inverse (gramOp τ eb x) := by
    rw [← hu]
    exact (contDiffAt_ringInverse ℝ u).contMDiffAt
  exact hinv.comp x hgram

omit [IsContinuousRiemannianBundle F E] in
/-- The actual atlas frame makes the inverse Gram operator `C^n` at each base-set point. -/
theorem contMDiffAt_inverse_gramOp_of_atlas
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} [ContMDiffVectorBundle n F E IB] [MemTrivializationAtlas τ]
    [IsContMDiffRiemannianBundle IB n F E] {x : B} (hx : x ∈ τ.baseSet) :
    ContMDiffAt IB 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ)) n
      (fun y ↦ Ring.inverse (gramOp τ eb y)) x :=
  contMDiffAt_inverse_gramOp_of_contMDiff_frame τ eb IB hx
    (contMDiffAt_gramOp_of_atlas τ eb IB hx)

omit [IsContinuousRiemannianBundle F E] in
/-- Solving a Gram system on an atlas chart preserves the `C^n` regularity of its coordinate
right-hand side.  This is the local Riesz-coordinate conclusion; it does not identify that
right-hand side with the derivative coordinates of a particular scalar field. -/
theorem contMDiffAt_inverse_gramOp_apply_of_atlas
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} [ContMDiffVectorBundle n F E IB] [MemTrivializationAtlas τ]
    [IsContMDiffRiemannianBundle IB n F E] {x : B} (hx : x ∈ τ.baseSet)
    {c : B → (ι → ℝ)} (hc : ContMDiffAt IB 𝓘(ℝ, ι → ℝ) n c x) :
    ContMDiffAt IB 𝓘(ℝ, ι → ℝ) n
      (fun y ↦ Ring.inverse (gramOp τ eb y) (c y)) x :=
  (contMDiffAt_inverse_gramOp_of_atlas τ eb IB hx).clm_apply hc


section ContinuousGramSchmidtFin2


end ContinuousGramSchmidtFin2

/-! ## 3. Components control the norm, pointwise -/


/-! ## 4. Raising an index preserves continuity -/

/-- **The metric dual of a covector field with continuous components is a continuous section.**
This is the statement Mathlib is missing: the fibrewise Riesz isomorphism of a Riemannian bundle
varies continuously with the base point. -/
theorem continuousAt_gradient {ξ : Π x : B, E x →L[ℝ] ℝ} {X : Π x : B, E x}
    (hX : ∀ (x : B) (w : E x), ξ x w = ⟪X x, w⟫)
    {x₀ : B} (hx₀ : x₀ ∈ τ.baseSet)
    (hc : ∀ i, ContinuousAt (fun x ↦ ξ x (frame τ eb i x)) x₀) :
    ContinuousAt (fun x ↦ (X x : TotalSpace F E)) x₀ := by
  set c : B → (ι → ℝ) := fun x i ↦ ξ x (frame τ eb i x) with hcdef
  have hcc : ContinuousAt c x₀ := continuousAt_pi.2 hc
  set a : B → (ι → ℝ) := fun x ↦ Ring.inverse (gramOp τ eb x) (c x) with hadef
  -- the coordinates are continuous at `x₀`
  have hgop : ContinuousAt (gramOp τ eb) x₀ :=
    (continuousOn_gramOp τ eb).continuousAt (τ.open_baseSet.mem_nhds hx₀)
  obtain ⟨u, hu⟩ := isUnit_gramOp τ eb hx₀
  have hinv : ContinuousAt (fun x ↦ Ring.inverse (gramOp τ eb x)) x₀ := by
    have := NormedRing.inverse_continuousAt u
    rw [hu] at this
    exact this.comp hgop
  have haa : ContinuousAt a x₀ :=
    (isBoundedBilinearMap_apply.continuous.continuousAt).comp (hinv.prodMk hcc)
  -- on the base set the gradient is the frame combination with those coordinates
  have hEq : ∀ x ∈ τ.baseSet, X x = τ.symmL ℝ x (combo eb (a x)) := by
    intro x hx
    refine eq_of_inner_frame_eq τ eb hx (fun i ↦ ?_)
    have hsolve : gramOp τ eb x (a x) = c x := by
      have h1 : ((gramOp τ eb x) * (Ring.inverse (gramOp τ eb x))) (c x)
          = (1 : (ι → ℝ) →L[ℝ] (ι → ℝ)) (c x) := by
        rw [Ring.mul_inverse_cancel _ (isUnit_gramOp τ eb hx)]
      exact h1
    have hright : ⟪τ.symmL ℝ x (combo eb (a x)), frame τ eb i x⟫ = c x i := by
      have hexp : τ.symmL ℝ x (combo eb (a x)) = ∑ j, a x j • frame τ eb j x := by
        rw [combo_apply, map_sum]
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        rw [map_smul]
        rfl
      rw [hexp, sum_inner]
      have hterm : ∀ j, ⟪a x j • frame τ eb j x, frame τ eb i x⟫ = gram τ eb i j x * a x j := by
        intro j
        rw [real_inner_smul_left, gram, real_inner_comm]
        ring
      rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), ← gramOp_apply τ eb x (a x) i, hsolve]
    rw [hright, ← hX x (frame τ eb i x)]
  -- and that expression is continuous
  have hsec : ContinuousAt
      (fun x ↦ (TotalSpace.mk' F x (τ.symm x (combo eb (a x))))) x₀ := by
    have hpair : ContinuousAt (fun x : B ↦ (x, combo eb (a x))) x₀ :=
      continuousAt_id.prodMk ((combo eb).continuous.continuousAt.comp haa)
    have hopen : IsOpen (τ.baseSet ×ˢ (univ : Set F)) := τ.open_baseSet.prod isOpen_univ
    have hCA : ContinuousAt (fun z : B × F ↦ (TotalSpace.mk' F z.1 (τ.symm z.1 z.2)))
        (x₀, combo eb (a x₀)) :=
      τ.continuousOn_symm.continuousAt (hopen.mem_nhds ⟨hx₀, mem_univ _⟩)
    exact ContinuousAt.comp (x := x₀) hCA hpair
  refine hsec.congr ?_
  filter_upwards [τ.open_baseSet.mem_nhds hx₀] with x hx
  rw [hEq x hx]
  simp [τ.symmL_apply hx]

/-! ## 5. The bound, uniform on a compact

§3 controls a covector by its components at a single point, with a constant depending on that
point.  A gluing argument needs one constant for a whole compact piece — otherwise "each component
is small in `L²`" does not give "`|df|_g` is small".  The constant is `√‖(gram)⁻¹‖`, and it is
bounded on a compact because inverting is continuous. -/


end SteklovLean.RiemannianGradient

section AxiomCheck


end AxiomCheck
