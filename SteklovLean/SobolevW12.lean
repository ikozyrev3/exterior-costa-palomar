module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import SteklovLean.SobolevObstruction
public import SteklovLean.WeightedL2

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The weighted space `W^{1,2}_delta` as a completion

`HasContGrad I f`: the function `f` is differentiable and its differential is represented by a continuous vector field. `C1d` is the
submodule of such functions with finite norm `N(f) = sqrt(||f||^2_{L^2_delta} + || |df|_g ||^2_{L^2_{delta+1}})`, and `W12` is
its completion. The completion is a Hilbert space, and `inclusionW12` is the continuous extension of `f |-> f` into `L^2_delta`.
The type `C1dT` is a wrapper: a subtype of `M -> R` would inherit the uniformity of uniform convergence.
-/


open MeasureTheory SteklovLean.Pointwise Bundle
open scoped ENNReal Manifold RealInnerProductSpace ContDiff


noncomputable section

namespace SteklovLean.MS

/-! ## 1. Fibre-dual facts -/

section Fibre

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]


theorem dual_norm_smul (x : M) (c : ℝ) (φ : TangentSpace I x →L[ℝ] ℝ) :
    ‖c • φ‖ = |c| * ‖φ‖ := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : CompleteSpace (TangentSpace I x) := FiniteDimensional.complete ℝ (TangentSpace I x)
  set L := InnerProductSpace.toDual ℝ (TangentSpace I x)
  have h1 : ∀ χ : TangentSpace I x →L[ℝ] ℝ, ‖L.symm χ‖ = ‖χ‖ := fun χ ↦ L.symm.norm_map χ
  have hs : L.symm (c • φ) = c • L.symm φ := by simp
  rw [← h1 (c • φ), hs, norm_smul, Real.norm_eq_abs, h1]


/-- absolute homogeneity of `|df|_g` -/
theorem dfNorm_smul {f : M → ℝ} (c : ℝ) {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    dfNorm I (fun y ↦ c * f y) x = |c| * dfNorm I f x := by
  unfold dfNorm
  have : (fun y ↦ c * f y) = (fun _ : M ↦ c) • f := by funext y; simp [Pi.smul_apply']
  rw [this, mvfderiv_smul (mdifferentiableAt_const) hf, mvfderiv_const]
  simp only [ContinuousLinearMap.zero_smulRight, add_zero]
  exact dual_norm_smul I x c (mvfderiv I f x)

end Fibre

/-! ## 2. The carrier: `C¹` with a continuous gradient field -/

section Carrier

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]

/-- `f` is `C¹` with a *continuous gradient field*: it is `MDifferentiable`, and its differential
is represented, metrically, by a continuous section `X` of the tangent bundle. -/
def HasContGrad (f : M → ℝ) : Prop :=
  MDifferentiable I 𝓘(ℝ, ℝ) f ∧
    ∃ X : ∀ x : M, TangentSpace I x,
      Continuous (fun x : M ↦
        (TotalSpace.mk' E x (X x) : TotalSpace E (fun x : M ↦ TangentSpace I x))) ∧
      ∀ (x : M) (w : TangentSpace I x), mvfderiv I f x w = ⟪X x, w⟫

omit [FiniteDimensional ℝ E] [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)] in
theorem HasContGrad.mdifferentiable {f : M → ℝ} (hf : HasContGrad I f) :
    MDifferentiable I 𝓘(ℝ, ℝ) f := hf.1

omit [FiniteDimensional ℝ E] [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)] in
theorem HasContGrad.const (c : ℝ) : HasContGrad I (fun _ : M ↦ c) := by
  refine ⟨fun x ↦ mdifferentiableAt_const, fun x ↦ (0 : TangentSpace I x), ?_, ?_⟩
  · exact Trivialization.continuous_zeroSection ℝ (F := E) (E := fun x : M ↦ TangentSpace I x)
  · intro x w
    rw [mvfderiv_const]
    simp

omit [FiniteDimensional ℝ E] [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)] in
theorem HasContGrad.zero : HasContGrad I (0 : M → ℝ) := HasContGrad.const I 0

omit [FiniteDimensional ℝ E] [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)] in
theorem HasContGrad.add {f g : M → ℝ} (hf : HasContGrad I f) (hg : HasContGrad I g) :
    HasContGrad I (f + g) := by
  obtain ⟨hfd, X, hXc, hXr⟩ := hf
  obtain ⟨hgd, Y, hYc, hYr⟩ := hg
  refine ⟨fun x ↦ (hfd x).add (hgd x), X + Y, ?_, ?_⟩
  · rw [← contMDiff_zero_iff (I := I) (I' := I.prod 𝓘(ℝ, E))] at hXc hYc ⊢
    exact hXc.add_section hYc
  · intro x w
    rw [mvfderiv_add (hfd x) (hgd x)]
    simp only [add_apply, hXr x w, hYr x w, Pi.add_apply]
    rw [inner_add_left]

omit [FiniteDimensional ℝ E] [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)] in
theorem HasContGrad.const_smul {f : M → ℝ} (c : ℝ) (hf : HasContGrad I f) :
    HasContGrad I (c • f) := by
  obtain ⟨hfd, X, hXc, hXr⟩ := hf
  refine ⟨fun x ↦ (hfd x).const_smul c, c • X, ?_, ?_⟩
  · rw [← contMDiff_zero_iff (I := I) (I' := I.prod 𝓘(ℝ, E))] at hXc ⊢
    exact hXc.const_smul_section
  · intro x w
    have hcf : (c • f) = (fun _ : M ↦ c) • f := rfl
    rw [hcf, mvfderiv_smul mdifferentiableAt_const (hfd x), mvfderiv_const]
    simp only [ContinuousLinearMap.zero_smulRight, add_zero,
      FunLike.coe_smul, Pi.smul_apply, hXr x w, smul_eq_mul, real_inner_smul_left]


omit [FiniteDimensional ℝ E] in
theorem HasContGrad.continuous_dfNorm {f : M → ℝ} (hf : HasContGrad I f) :
    Continuous (dfNorm I f) := by
  obtain ⟨-, X, hXc, hXr⟩ := hf
  exact continuous_dfNorm_of_representative I hXc hXr

omit [FiniteDimensional ℝ E] in
theorem HasContGrad.measurable_dfNorm [MeasurableSpace M] [BorelSpace M] {f : M → ℝ}
    (hf : HasContGrad I f) : Measurable (dfNorm I f) :=
  (hf.continuous_dfNorm I).measurable

end Carrier

/-! ## 3. `ℓ²`-combination of two nonnegative quantities -/

theorem l2pair_mono {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ a') (hb' : b ≤ b') :
    Real.sqrt (a * a + b * b) ≤ Real.sqrt (a' * a' + b' * b') :=
  Real.sqrt_le_sqrt (add_le_add (mul_self_le_mul_self ha ha') (mul_self_le_mul_self hb hb'))

theorem l2pair_triangle (a b a' b' : ℝ) :
    Real.sqrt ((a + a') * (a + a') + (b + b') * (b + b'))
      ≤ Real.sqrt (a * a + b * b) + Real.sqrt (a' * a' + b' * b') := by
  have key : ∀ u v : ℝ, ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖
      = Real.sqrt (u * u + v * v) := by
    intro u v
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_two, sq]
  have h := norm_add_le (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))
    (WithLp.toLp 2 ![a', b'] : EuclideanSpace ℝ (Fin 2))
  rw [key a b, key a' b'] at h
  refine le_trans (le_of_eq ?_) h
  rw [← key (a + a') (b + b')]
  congr 1
  ext i
  fin_cases i <;> simp


/-! ## 4. `L²`-squared norms as integrals; the parallelogram trick -/


/-! ## 5. The pre-Hilbert carrier `C¹_δ` -/

section Space

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
  (rho : M → ℝ) (δ : ℝ)

/-- the weighted measure of the `j = 0` term -/
abbrev mu0 : Measure M := (riemannianMeasure (M := M) I μ b).withDensity (wt rho (2 * δ))

/-- the weighted measure of the `j = 1` term (exponent `2δ + 2`: the weight RISES with each
derivative — the dissertation's convention `∑_j ∫ |∇^j f|² ρ^{2δ+2j}`).

The sign of the shift is `+`, not `-`, precisely so that both terms of the norm impose the SAME
admissibility threshold on a mode `r^α`, namely `α < -δ-1`: differentiating a mode lowers its
growth rate by one, and the RISING weight exactly pays that back, so no term of the norm is
strictly weaker or stronger than another.  (A `-` here would make the two terms disagree.) -/
abbrev mu1 : Measure M := (riemannianMeasure (M := M) I μ b).withDensity (wt rho (2 * δ + 2))


/-- `‖f‖_{L²_δ}` -/
def aTerm (f : M → ℝ) : ℝ := (eLpNorm f 2 (mu0 I μ b rho δ)).toReal

/-- `‖ |df|_g ‖_{L²_{δ+1}}` -/
def bTerm (f : M → ℝ) : ℝ := (eLpNorm (dfNorm I f) 2 (mu1 I μ b rho δ)).toReal

/-- `N(f) = sqrt( ‖f‖²_{L²_δ} + ‖|df|_g‖²_{L²_{δ+1}} )` -/
def w12Norm (f : M → ℝ) : ℝ :=
  Real.sqrt (aTerm I μ b rho δ f * aTerm I μ b rho δ f
    + bTerm I μ b rho δ f * bTerm I μ b rho δ f)

theorem aTerm_nonneg (f : M → ℝ) : 0 ≤ aTerm I μ b rho δ f := ENNReal.toReal_nonneg
theorem bTerm_nonneg (f : M → ℝ) : 0 ≤ bTerm I μ b rho δ f := ENNReal.toReal_nonneg

/-- **The carrier**: `C¹` functions with continuous gradient and finite `W^{1,2}_δ` norm.
This IS a linear subspace: the previous, pointwise, definition was not. -/
def C1d : Submodule ℝ (M → ℝ) where
  carrier := {f | HasContGrad I f ∧ MemW12Pointwise I μ b rho δ f}
  zero_mem' := ⟨HasContGrad.zero I, MemW12Pointwise.zero I μ b δ⟩
  add_mem' := by
    rintro f g ⟨hfc, hfm⟩ ⟨hgc, hgm⟩
    refine ⟨hfc.add I hgc, ?_⟩
    exact MemW12Pointwise.add I μ b hfm hgm (fun x ↦ hfc.1 x) (fun x ↦ hgc.1 x)
      (((hfc.add I hgc).measurable_dfNorm I).aestronglyMeasurable)
  smul_mem' := by
    rintro c f ⟨hfc, hfm⟩
    refine ⟨hfc.const_smul I c, hfm.1.const_smul c, ?_⟩
    have hpt : dfNorm I (c • f) = |c| • dfNorm I f := by
      funext x
      have : (c • f) = fun y ↦ c * f y := rfl
      rw [this, dfNorm_smul I c (hfc.1 x)]
      rfl
    rw [hpt]
    exact hfm.2.const_smul _

@[simp] theorem mem_C1d {f : M → ℝ} :
    f ∈ C1d I μ b rho δ ↔ HasContGrad I f ∧ MemW12Pointwise I μ b rho δ f := Iff.rfl

/-- **The carrier, as a type of its own.**  Deliberately a `def`, not an abbreviation: `M → ℝ` is
a Pi type and so carries `Pi.uniformSpace`, whence the subtype `↥(C1d …)` inherits a uniform
structure (uniform convergence) that has nothing to do with the `W^{1,2}_δ` seminorm.  Completing
the bare subtype would complete it for the WRONG uniformity — the instance is found, and silently.
The wrapper blocks it, so that the seminorm's own uniformity is the only one available. -/
def C1dT : Type _ := ↥(C1d I μ b rho δ)

namespace C1dT

instance instAddCommGroup : AddCommGroup (C1dT I μ b rho δ) :=
  inferInstanceAs (AddCommGroup ↥(C1d I μ b rho δ))


/-- the underlying honest function of an element of the carrier -/
def fn (v : C1dT I μ b rho δ) : M → ℝ := ((show ↥(C1d I μ b rho δ) from v) : M → ℝ)

theorem hasContGrad (v : C1dT I μ b rho δ) : HasContGrad I (fn I μ b rho δ v) :=
  (show ↥(C1d I μ b rho δ) from v).2.1

theorem memW12 (v : C1dT I μ b rho δ) : MemW12Pointwise I μ b rho δ (fn I μ b rho δ v) :=
  (show ↥(C1d I μ b rho δ) from v).2.2

theorem mdiff (v : C1dT I μ b rho δ) (x : M) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fn I μ b rho δ v) x := (hasContGrad I μ b rho δ v).1 x

@[simp] theorem fn_zero : fn I μ b rho δ 0 = 0 := rfl

@[simp] theorem fn_add (u v : C1dT I μ b rho δ) :
    fn I μ b rho δ (u + v) = fn I μ b rho δ u + fn I μ b rho δ v := rfl

@[simp] theorem fn_neg (v : C1dT I μ b rho δ) :
    fn I μ b rho δ (-v) = -fn I μ b rho δ v := rfl

@[simp] theorem fn_sub (u v : C1dT I μ b rho δ) :
    fn I μ b rho δ (u - v) = fn I μ b rho δ u - fn I μ b rho δ v := rfl


end C1dT

/-! ### The seminorm -/

theorem aTerm_add_le {f g : M → ℝ} (hf : MemW12Pointwise I μ b rho δ f)
    (hg : MemW12Pointwise I μ b rho δ g) :
    aTerm I μ b rho δ (f + g) ≤ aTerm I μ b rho δ f + aTerm I μ b rho δ g := by
  have h1 : eLpNorm (f + g) 2 (mu0 I μ b rho δ)
      ≤ eLpNorm f 2 (mu0 I μ b rho δ) + eLpNorm g 2 (mu0 I μ b rho δ) :=
    eLpNorm_add_le (by norm_num)
  have hne : eLpNorm f 2 (mu0 I μ b rho δ) + eLpNorm g 2 (mu0 I μ b rho δ) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hf.1.eLpNorm_ne_top, hg.1.eLpNorm_ne_top⟩
  calc aTerm I μ b rho δ (f + g) ≤ _ := ENNReal.toReal_mono hne h1
    _ = aTerm I μ b rho δ f + aTerm I μ b rho δ g := ENNReal.toReal_add hf.1.eLpNorm_ne_top hg.1.eLpNorm_ne_top

theorem bTerm_add_le {f g : M → ℝ} (hf : MemW12Pointwise I μ b rho δ f)
    (hg : MemW12Pointwise I μ b rho δ g)
    (hfd : ∀ x, MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hgd : ∀ x, MDifferentiableAt I 𝓘(ℝ, ℝ) g x)
    (hsm : AEStronglyMeasurable (dfNorm I (f + g)) (mu1 I μ b rho δ)) :
    bTerm I μ b rho δ (f + g) ≤ bTerm I μ b rho δ f + bTerm I μ b rho δ g := by
  have h0 : eLpNorm (dfNorm I (f + g)) 2 (mu1 I μ b rho δ)
      ≤ eLpNorm (dfNorm I f + dfNorm I g) 2 (mu1 I μ b rho δ) := by
    refine eLpNorm_mono_real hsm (fun x ↦ ?_)
    rw [Real.norm_of_nonneg (dfNorm_nonneg I _ x)]
    exact dfNorm_add_le I (hfd x) (hgd x)
  have h1 : eLpNorm (dfNorm I f + dfNorm I g) 2 (mu1 I μ b rho δ)
      ≤ eLpNorm (dfNorm I f) 2 (mu1 I μ b rho δ) + eLpNorm (dfNorm I g) 2 (mu1 I μ b rho δ) :=
    eLpNorm_add_le (by norm_num)
  have hne : eLpNorm (dfNorm I f) 2 (mu1 I μ b rho δ)
      + eLpNorm (dfNorm I g) 2 (mu1 I μ b rho δ) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hf.2.eLpNorm_ne_top, hg.2.eLpNorm_ne_top⟩
  calc bTerm I μ b rho δ (f + g) ≤ _ := ENNReal.toReal_mono hne (h0.trans h1)
    _ = bTerm I μ b rho δ f + bTerm I μ b rho δ g := ENNReal.toReal_add hf.2.eLpNorm_ne_top hg.2.eLpNorm_ne_top

theorem aTerm_neg (f : M → ℝ) : aTerm I μ b rho δ (-f) = aTerm I μ b rho δ f := by
  unfold aTerm; rw [eLpNorm_neg]

theorem bTerm_neg (f : M → ℝ) : bTerm I μ b rho δ (-f) = bTerm I μ b rho δ f := by
  unfold bTerm; rw [dfNorm_neg]


/-- **`N` is a seminorm on the carrier.**  This is the step at which the previous, pointwise,
definition died: there the carrier was not even closed under addition. -/
def w12Seminorm : AddGroupSeminorm (C1dT I μ b rho δ) where
  toFun v := w12Norm I μ b rho δ (C1dT.fn I μ b rho δ v)
  map_zero' := by
    show w12Norm I μ b rho δ (C1dT.fn I μ b rho δ 0) = 0
    rw [C1dT.fn_zero]
    unfold w12Norm aTerm bTerm
    rw [show (0 : M → ℝ) = fun _ : M ↦ (0:ℝ) from rfl, dfNorm_const]
    simp
  add_le' := by
    intro u v
    show w12Norm I μ b rho δ (C1dT.fn I μ b rho δ (u + v)) ≤ _
    rw [C1dT.fn_add]
    unfold w12Norm
    refine le_trans (l2pair_mono (aTerm_nonneg I μ b rho δ _) (bTerm_nonneg I μ b rho δ _)
      (aTerm_add_le I μ b rho δ (C1dT.memW12 I μ b rho δ u) (C1dT.memW12 I μ b rho δ v))
      (bTerm_add_le I μ b rho δ (C1dT.memW12 I μ b rho δ u) (C1dT.memW12 I μ b rho δ v)
        (C1dT.mdiff I μ b rho δ u) (C1dT.mdiff I μ b rho δ v)
        (((C1dT.hasContGrad I μ b rho δ u).add I (C1dT.hasContGrad I μ b rho δ v)).measurable_dfNorm I).aestronglyMeasurable)) ?_
    exact l2pair_triangle _ _ _ _
  neg' := by
    intro v
    show w12Norm I μ b rho δ (C1dT.fn I μ b rho δ (-v)) = _
    rw [C1dT.fn_neg]
    unfold w12Norm
    rw [aTerm_neg, bTerm_neg]


/-! ### The normed structure on the carrier -/

instance instSeminormedC1dT : SeminormedAddCommGroup (C1dT I μ b rho δ) :=
  (w12Seminorm I μ b rho δ).toSeminormedAddCommGroup


/-! ### The parallelogram law on the carrier -/


/-! ## 6. The completion: a Hilbert space -/

/-- **`W^{1,2}_δ`**, defined à la Meyers–Serrin as the completion of the `C¹` functions of finite
norm. -/
abbrev W12 : Type _ := UniformSpace.Completion (C1dT I μ b rho δ)


/-! ## 7. The continuous inclusion `W^{1,2}_δ → L²_δ` -/


end Space

/-! ## 8. Non-vacuity on the two-chart witness `Set.Icc (0:ℝ) 1`

The manifold has two provably distinct charts (`SteklovLean.charts_ne`), so this is not the
"charted on itself" degenerate witness.  Section 8.2 uses the weight `rhoPos`, which is bounded by `1` but VANISHES at the left
endpoint, so `ρ^{2δ}` is unbounded for `δ < 0`;
(`lintegral_rhoPos_neg_two : ∫ ρ^{-2} = ⊤`), so `δ` is not inert either.

Section 8.4 exhibits an element whose GRADIENT TERM is nonzero, so the `2δ+2` slot is not
decoration; `RefuterCheck.incl_strict_lt` turns that into a strict inequality of norms. -/

namespace Icc

open REF SteklovLean.Pointwise.Icc

attribute [local instance] REF.RBstd

/-! ### 8.1 The space is instantiated and is not the zero space (`ρ ≡ 1`) -/


/-! ### 8.2 `δ` is not inert: a weight vanishing at an endpoint moves the carrier -/


/-! ### 8.3 The carrier is a PROPER subset: an explicit function outside it -/


/-! ### 8.4 The GRADIENT SLOT is not degenerate

Everything above would be formally indistinguishable from `W^{0,2}_δ` if every named inhabitant
had `|df|_g ≡ 0`.  It is not: the coordinate function `p ↦ p` on `Icc 0 1` lies in the carrier
and has `|df|_g ≡ 1`.  The differential is computed BY HAND in both charts, through
`writtenInExtChartAt`, at every point INCLUDING the two boundary points; the right chart reverses
orientation, so the gradient field is `+e₀` in the left chart and `-e₀` at `⊤`, and its continuity
as a section of the tangent bundle is proved through the chart frames. -/

set_option backward.isDefEq.respectTransparency false


/-! #### the gradient field is a continuous section -/


/-! #### the coordinate function is in the carrier, with nonzero gradient term -/


end Icc

end SteklovLean.MS

end


/-! ###################  REFUTER PROBES  ################### -/

namespace RefuterCheck

open SteklovLean.MS SteklovLean.Pointwise REF SteklovLean.Pointwise.Icc
open SteklovLean.MS.Icc

noncomputable section

section Std
attribute [local instance] REF.RBstd

abbrev CT (δ : ℝ) := C1dT (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
  (fun _ : REF.MI ↦ (1:ℝ)) δ
abbrev WT (δ : ℝ) := W12 (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
  (fun _ : REF.MI ↦ (1:ℝ)) δ

#synth UniformSpace (CT 0)
#synth CompleteSpace (WT 0)

-- (B) the carrier is dense in the completion
example : DenseRange ((↑) : CT 0 → WT 0) := UniformSpace.Completion.denseRange_coe

-- (C) a nonzero element with a nonzero gradient slot


-- (D) the OLD (refuted) set is strictly bigger

-- (E) `rhoPos` is BOUNDED: the δ-sensitivity comes from it vanishing at an endpoint,
-- not from the weight being large.

end Std

end

end RefuterCheck

section ProbeAxioms


end ProbeAxioms


