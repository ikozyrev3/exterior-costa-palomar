module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! Full local weighted Holder spaces on compact metric carriers, with actual
weighted values and the exact pairs in the prescribed local balls. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped Topology ENNReal NNReal

abbrev LocalWeightedHolderPairs (X : Type*) [MetricSpace X] (ρ : X → ℝ) :=
  {p : X × (X × X) // p.2.1 ≠ p.2.2 ∧ dist p.2.1 p.1 < ρ p.1 ∧ dist p.2.2 p.1 < ρ p.1}

section General
variable {X F : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def localWeightedHolderScalarMultiplier (a : C(X, ℝ)) : C(X, F) →L[ℝ] C(X, F) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ a • f
      map_add' := by
        intro f g
        ext x
        exact smul_add (a x) (f x) (g x)
      map_smul' := by
        intro c f
        ext x
        exact smul_comm (a x) c (f x) }
    ‖a‖ (by
      intro f
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg a) (norm_nonneg f))).mpr
      intro x
      change ‖a x • f x‖ ≤ ‖a‖ * ‖f‖
      rw [norm_smul]
      exact mul_le_mul (a.norm_coe_le_norm x) (f.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))

lemma localWeightedHolderScalarMultiplier_apply (a : C(X, ℝ)) (f : C(X, F)) (x : X) :
    localWeightedHolderScalarMultiplier a f x = a x • f x := rfl

def localWeightedHolderInverseWeight (a : C(X, ℝ)) (ha : ∀ x, a x ≠ 0) : C(X, ℝ) :=
  ⟨fun x ↦ (a x)⁻¹, a.continuous.inv₀ ha⟩

def localWeightedHolderDifferenceReading (α : ℝ≥0) (a : C(X, ℝ)) (b ρ : X → ℝ)
    (p : LocalWeightedHolderPairs X ρ) : C(X, F) →L[ℝ] F :=
  (b p.val.1 * (dist p.val.2.1 p.val.2.2 ^ (α : ℝ))⁻¹) •
    ((a p.val.2.1)⁻¹ • ContinuousMap.evalCLM (R := ℝ) (M := F) p.val.2.1 -
      (a p.val.2.2)⁻¹ • ContinuousMap.evalCLM (R := ℝ) (M := F) p.val.2.2)

omit [CompactSpace X] in
lemma localWeightedHolderDifferenceReading_apply (α : ℝ≥0) (a : C(X, ℝ)) (b ρ : X → ℝ)
    (p : LocalWeightedHolderPairs X ρ) (v : C(X, F)) :
    localWeightedHolderDifferenceReading α a b ρ p v =
      (b p.val.1 * (dist p.val.2.1 p.val.2.2 ^ (α : ℝ))⁻¹) •
        ((a p.val.2.1)⁻¹ • v p.val.2.1 - (a p.val.2.2)⁻¹ • v p.val.2.2) := rfl

def localWeightedHolderDifference (α : ℝ≥0) (b ρ : X → ℝ) (f : X → F)
    (p : LocalWeightedHolderPairs X ρ) : F :=
  (b p.val.1 * (dist p.val.2.1 p.val.2.2 ^ (α : ℝ))⁻¹) • (f p.val.2.1-f p.val.2.2)

omit [CompactSpace X] in
lemma localWeightedHolderDifferenceReading_encode (α : ℝ≥0) (a : C(X, ℝ))
    (ha : ∀ x, a x ≠ 0) (b ρ : X → ℝ) (f : C(X, F)) (p : LocalWeightedHolderPairs X ρ) :
    localWeightedHolderDifferenceReading α a b ρ p (a • f) = localWeightedHolderDifference α b ρ f p := by
  simp only [localWeightedHolderDifferenceReading_apply, ContinuousMap.smul_apply', smul_smul,
    inv_mul_cancel₀ (ha _), one_smul, localWeightedHolderDifference]

def localWeightedHolderGraph (α : ℝ≥0) (a : C(X, ℝ)) (b ρ : X → ℝ) :
    Submodule ℝ (C(X, F) × lp (fun _ : LocalWeightedHolderPairs X ρ ↦ F) ∞) where
  carrier := {v | ∀ p, v.2 p = localWeightedHolderDifferenceReading α a b ρ p v.1}
  zero_mem' := by intro p; simp
  add_mem' := by
    intro v w hv hw p
    change v.2 p + w.2 p = localWeightedHolderDifferenceReading α a b ρ p (v.1+w.1)
    rw [map_add, hv p, hw p]
  smul_mem' := by
    intro c v hv p
    change c • v.2 p = localWeightedHolderDifferenceReading α a b ρ p (c • v.1)
    rw [map_smul, hv p]

omit [CompactSpace X] in
lemma localWeightedHolderGraph_isClosed (α : ℝ≥0) (a : C(X, ℝ)) (b ρ : X → ℝ) :
    IsClosed (localWeightedHolderGraph (F := F) α a b ρ :
      Set (C(X, F) × lp (fun _ : LocalWeightedHolderPairs X ρ ↦ F) ∞)) := by
  have he : (localWeightedHolderGraph (F := F) α a b ρ :
      Set (C(X, F) × lp (fun _ : LocalWeightedHolderPairs X ρ ↦ F) ∞)) =
      ⋂ p : LocalWeightedHolderPairs X ρ,
        {v : C(X, F) × lp (fun _ : LocalWeightedHolderPairs X ρ ↦ F) ∞ |
          v.2 p = localWeightedHolderDifferenceReading α a b ρ p v.1} := by
    ext v
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [he]
  apply isClosed_iInter
  intro p
  exact isClosed_eq
    ((lp.evalCLM ℝ (fun _ : LocalWeightedHolderPairs X ρ ↦ F) ∞ p).continuous.comp continuous_snd)
    ((localWeightedHolderDifferenceReading α a b ρ p).continuous.comp continuous_fst)

abbrev LocalWeightedHolderSpace (α : ℝ≥0) (a : C(X, ℝ)) (b ρ : X → ℝ) :=
  localWeightedHolderGraph (F := F) α a b ρ

instance localWeightedHolderSpace_complete [CompleteSpace F]
    (α : ℝ≥0) (a : C(X, ℝ)) (b ρ : X → ℝ) :
    CompleteSpace (LocalWeightedHolderSpace (F := F) α a b ρ) :=
  (localWeightedHolderGraph_isClosed α a b ρ).completeSpace_coe

def localWeightedHolderWeightedReading (α : ℝ≥0) (a : C(X, ℝ)) (b ρ : X → ℝ) :
    LocalWeightedHolderSpace (F := F) α a b ρ →L[ℝ] C(X, F) :=
  (ContinuousLinearMap.fst ℝ C(X, F) (lp (fun _ : LocalWeightedHolderPairs X ρ ↦ F) ∞)).comp
    (localWeightedHolderGraph α a b ρ).subtypeL

def localWeightedHolderToContinuous (α : ℝ≥0) (a : C(X, ℝ)) (ha : ∀ x, a x ≠ 0) (b ρ : X → ℝ) :
    LocalWeightedHolderSpace (F := F) α a b ρ →L[ℝ] C(X, F) :=
  (localWeightedHolderScalarMultiplier (localWeightedHolderInverseWeight a ha)).comp
    (localWeightedHolderWeightedReading α a b ρ)


lemma localWeightedHolderToContinuous_encode (α : ℝ≥0) (a : C(X, ℝ))
    (ha : ∀ x, a x ≠ 0) (b ρ : X → ℝ) (u : LocalWeightedHolderSpace (F := F) α a b ρ) :
    a • localWeightedHolderToContinuous α a ha b ρ u = u.val.1 := by
  ext x
  change a x • ((a x)⁻¹ • u.val.1 x) = u.val.1 x
  simp only [smul_smul, mul_inv_cancel₀ (ha x), one_smul]

lemma localWeightedHolderToContinuous_injective (α : ℝ≥0) (a : C(X, ℝ))
    (ha : ∀ x, a x ≠ 0) (b ρ : X → ℝ) :
    Function.Injective (localWeightedHolderToContinuous (F := F) α a ha b ρ) := by
  intro u v huv
  have hv : u.val.1 = v.val.1 := by
    rw [← localWeightedHolderToContinuous_encode α a ha b ρ u,
      ← localWeightedHolderToContinuous_encode α a ha b ρ v, huv]
  apply Subtype.ext
  apply Prod.ext hv
  apply lp.ext
  funext p
  rw [u.property p, v.property p, hv]

lemma localWeightedHolderSpace_norm_eq (α : ℝ≥0) (a : C(X, ℝ)) (b ρ : X → ℝ)
    (u : LocalWeightedHolderSpace (F := F) α a b ρ) :
    ‖u‖ = max ‖u.val.1‖ ‖u.val.2‖ := rfl


def LocalWeightedHolderMember (α : ℝ≥0) (b ρ : X → ℝ) (f : X → F) : Prop :=
  Memℓp (localWeightedHolderDifference α b ρ f) ∞

lemma localWeightedHolderSpace_difference (α : ℝ≥0) (a : C(X, ℝ))
    (ha : ∀ x, a x ≠ 0) (b ρ : X → ℝ) (u : LocalWeightedHolderSpace (F := F) α a b ρ)
    (p : LocalWeightedHolderPairs X ρ) :
    u.val.2 p = localWeightedHolderDifference α b ρ (localWeightedHolderToContinuous α a ha b ρ u) p :=
  u.property p

lemma localWeightedHolderSpace_member (α : ℝ≥0) (a : C(X, ℝ))
    (ha : ∀ x, a x ≠ 0) (b ρ : X → ℝ) (u : LocalWeightedHolderSpace (F := F) α a b ρ) :
    LocalWeightedHolderMember α b ρ (localWeightedHolderToContinuous α a ha b ρ u) := by
  have he : localWeightedHolderDifference α b ρ (localWeightedHolderToContinuous α a ha b ρ u) = u.val.2 :=
    funext (fun p ↦ (localWeightedHolderSpace_difference α a ha b ρ u p).symm)
  rw [LocalWeightedHolderMember, he]
  exact u.val.2.property

def localWeightedHolderOfMember (α : ℝ≥0) (a : C(X, ℝ))
    (ha : ∀ x, a x ≠ 0) (b ρ : X → ℝ) (f : C(X, F)) (hf : LocalWeightedHolderMember α b ρ f) :
    LocalWeightedHolderSpace (F := F) α a b ρ :=
  ⟨(a • f, ⟨localWeightedHolderDifference α b ρ f, hf⟩), fun p ↦
    (localWeightedHolderDifferenceReading_encode α a ha b ρ f p).symm⟩

lemma localWeightedHolderOfMember_toContinuous (α : ℝ≥0) (a : C(X, ℝ))
    (ha : ∀ x, a x ≠ 0) (b ρ : X → ℝ) (f : C(X, F)) (hf : LocalWeightedHolderMember α b ρ f) :
    localWeightedHolderToContinuous α a ha b ρ (localWeightedHolderOfMember α a ha b ρ f hf) = f := by
  ext x
  change (a x)⁻¹ • (a x • f x) = f x
  simp only [smul_smul, inv_mul_cancel₀ (ha x), one_smul]

lemma localWeightedHolderToContinuous_range (α : ℝ≥0) (a : C(X, ℝ))
    (ha : ∀ x, a x ≠ 0) (b ρ : X → ℝ) :
    Set.range (localWeightedHolderToContinuous (F := F) α a ha b ρ) =
      {f : C(X, F) | LocalWeightedHolderMember α b ρ f} := by
  ext f
  constructor
  · rintro ⟨u, rfl⟩
    exact localWeightedHolderSpace_member α a ha b ρ u
  · intro hf
    exact ⟨localWeightedHolderOfMember α a ha b ρ f hf, localWeightedHolderOfMember_toContinuous α a ha b ρ f hf⟩

lemma localWeightedHolderSpace_difference_norm_bound (α : ℝ≥0) (a : C(X, ℝ))
    (ha : ∀ x, a x ≠ 0) (b ρ : X → ℝ) (u : LocalWeightedHolderSpace (F := F) α a b ρ)
    (p : LocalWeightedHolderPairs X ρ) :
    ‖localWeightedHolderDifference α b ρ (localWeightedHolderToContinuous α a ha b ρ u) p‖ ≤ ‖u.val.2‖ := by
  rw [← localWeightedHolderSpace_difference α a ha b ρ u p]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero u.val.2 p

lemma localWeightedHolderSpace_pair_bound (α : ℝ≥0) (a : C(X, ℝ))
    (ha : ∀ x, a x ≠ 0) (b ρ : X → ℝ) (hb : ∀ x, 0 ≤ b x)
    (u : LocalWeightedHolderSpace (F := F) α a b ρ) (p : LocalWeightedHolderPairs X ρ) :
    b p.val.1 * ‖localWeightedHolderToContinuous α a ha b ρ u p.val.2.1 -
      localWeightedHolderToContinuous α a ha b ρ u p.val.2.2‖ ≤
      ‖u.val.2‖ * dist p.val.2.1 p.val.2.2 ^ (α : ℝ) := by
  have hd : 0 < dist p.val.2.1 p.val.2.2 ^ (α : ℝ) :=
    Real.rpow_pos_of_pos (dist_pos.mpr p.property.1) _
  have h := localWeightedHolderSpace_difference_norm_bound α a ha b ρ u p
  rw [localWeightedHolderDifference, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (hb _) (inv_nonneg.mpr hd.le))] at h
  apply (div_le_iff₀ hd).mp
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

lemma localWeightedHolderSpace_norm_iff (α : ℝ≥0) (a : C(X, ℝ))
    (ha : ∀ x, a x ≠ 0) (b ρ : X → ℝ) (u : LocalWeightedHolderSpace (F := F) α a b ρ)
    (K : ℝ) (hK : 0 ≤ K) :
    ‖u‖ ≤ K ↔
      (∀ x, ‖a x • localWeightedHolderToContinuous α a ha b ρ u x‖ ≤ K) ∧
      (∀ p : LocalWeightedHolderPairs X ρ,
        ‖localWeightedHolderDifference α b ρ (localWeightedHolderToContinuous α a ha b ρ u) p‖ ≤ K) := by
  have he := localWeightedHolderToContinuous_encode α a ha b ρ u
  constructor
  · intro h
    constructor
    · intro x
      have hx := congrArg (fun f : C(X, F) ↦ f x) he
      change a x • localWeightedHolderToContinuous α a ha b ρ u x = u.val.1 x at hx
      rw [hx]
      exact (u.val.1.norm_coe_le_norm x).trans ((le_max_left _ _).trans h)
    · intro p
      exact (localWeightedHolderSpace_difference_norm_bound α a ha b ρ u p).trans ((le_max_right _ _).trans h)
  · rintro ⟨hv, hd⟩
    rw [localWeightedHolderSpace_norm_eq]
    apply max_le
    · apply (ContinuousMap.norm_le _ hK).mpr
      intro x
      have hx := congrArg (fun f : C(X, F) ↦ f x) he
      change a x • localWeightedHolderToContinuous α a ha b ρ u x = u.val.1 x at hx
      exact hx ▸ hv x
    · apply lp.norm_le_of_forall_le hK
      intro p
      rw [localWeightedHolderSpace_difference α a ha b ρ u p]
      exact hd p

def localWeightedHolderSumSize (α : ℝ≥0) (a : C(X, ℝ)) (b ρ : X → ℝ)
    (u : LocalWeightedHolderSpace (F := F) α a b ρ) : ℝ := ‖u.val.1‖ + ‖u.val.2‖

lemma localWeightedHolderSumSize_comparison (α : ℝ≥0) (a : C(X, ℝ)) (b ρ : X → ℝ)
    (u : LocalWeightedHolderSpace (F := F) α a b ρ) :
    ‖u‖ ≤ localWeightedHolderSumSize α a b ρ u ∧ localWeightedHolderSumSize α a b ρ u ≤ 2*‖u‖ := by
  rw [localWeightedHolderSpace_norm_eq]
  change max ‖u.val.1‖ ‖u.val.2‖ ≤ ‖u.val.1‖ + ‖u.val.2‖ ∧
    ‖u.val.1‖ + ‖u.val.2‖ ≤ 2*max ‖u.val.1‖ ‖u.val.2‖
  constructor
  · exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  · linarith [le_max_left ‖u.val.1‖ ‖u.val.2‖, le_max_right ‖u.val.1‖ ‖u.val.2‖]

abbrev ScaledLocalHolderSpace (α : ℝ≥0) (w : C(X, ℝ)) :=
  LocalWeightedHolderSpace (F := F) α w (fun x ↦ w x ^ (1+(α : ℝ))) (fun x ↦ w x/(8*Real.pi))

def scaledLocalHolderToContinuous (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x) :
    ScaledLocalHolderSpace (F := F) α w →L[ℝ] C(X, F) :=
  localWeightedHolderToContinuous α w (fun x ↦ (hw x).ne') _ _

lemma scaledLocalHolderToContinuous_injective (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x) :
    Function.Injective (scaledLocalHolderToContinuous (F := F) α w hw) :=
  localWeightedHolderToContinuous_injective α w (fun x ↦ (hw x).ne') _ _

lemma scaledLocalHolderToContinuous_range (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x) :
    Set.range (scaledLocalHolderToContinuous (F := F) α w hw) =
      {f : C(X, F) | LocalWeightedHolderMember α
        (fun x ↦ w x ^ (1+(α : ℝ))) (fun x ↦ w x/(8*Real.pi)) f} :=
  localWeightedHolderToContinuous_range α w (fun x ↦ (hw x).ne') _ _

lemma scaledLocalHolderSpace_norm_iff (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (u : ScaledLocalHolderSpace (F := F) α w) (K : ℝ) (hK : 0 ≤ K) :
    ‖u‖ ≤ K ↔
      (∀ x, w x * ‖scaledLocalHolderToContinuous α w hw u x‖ ≤ K) ∧
      (∀ p : LocalWeightedHolderPairs X (fun x ↦ w x/(8*Real.pi)),
        ‖localWeightedHolderDifference α (fun x ↦ w x ^ (1+(α : ℝ)))
          (fun x ↦ w x/(8*Real.pi)) (scaledLocalHolderToContinuous α w hw u) p‖ ≤ K) := by
  have h := localWeightedHolderSpace_norm_iff α w (fun x ↦ (hw x).ne')
    (fun x ↦ w x ^ (1+(α : ℝ))) (fun x ↦ w x/(8*Real.pi)) u K hK
  simpa only [scaledLocalHolderToContinuous, norm_smul, Real.norm_eq_abs, abs_of_pos (hw _)] using h

omit [CompactSpace X] in
lemma LocalWeightedHolderMember_iff_bound (α : ℝ≥0) (b ρ : X → ℝ) (f : X → F) :
    LocalWeightedHolderMember α b ρ f ↔ ∃ K : ℝ, 0 ≤ K ∧
      ∀ p : LocalWeightedHolderPairs X ρ, ‖localWeightedHolderDifference α b ρ f p‖ ≤ K := by
  constructor
  · intro hf
    obtain ⟨K, hK⟩ := memℓp_infty_iff.mp hf
    refine ⟨max K 0, le_max_right _ _, fun p ↦ ?_⟩
    exact (hK (Set.mem_range_self p)).trans (le_max_left _ _)
  · rintro ⟨K, _, hK⟩
    apply memℓp_infty
    refine ⟨K, ?_⟩
    rintro c ⟨p, rfl⟩
    exact hK p

omit [CompactSpace X] in
lemma localWeightedHolderDifference_norm (α : ℝ≥0) (b ρ : X → ℝ) (hb : ∀ x, 0 ≤ b x)
    (f : X → F) (p : LocalWeightedHolderPairs X ρ) :
    ‖localWeightedHolderDifference α b ρ f p‖ =
      b p.val.1 * ‖f p.val.2.1-f p.val.2.2‖ / dist p.val.2.1 p.val.2.2 ^ (α : ℝ) := by
  rw [localWeightedHolderDifference, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (hb _) (inv_nonneg.mpr (Real.rpow_nonneg dist_nonneg _)))]
  ring

lemma scaledLocalHolderSpace_pair_bound (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (u : ScaledLocalHolderSpace (F := F) α w)
    (p : LocalWeightedHolderPairs X (fun x ↦ w x/(8*Real.pi))) :
    w p.val.1 ^ (1+(α : ℝ)) *
      ‖scaledLocalHolderToContinuous α w hw u p.val.2.1 -
        scaledLocalHolderToContinuous α w hw u p.val.2.2‖ ≤
      ‖u.val.2‖ * dist p.val.2.1 p.val.2.2 ^ (α : ℝ) :=
  localWeightedHolderSpace_pair_bound α w (fun x ↦ (hw x).ne') _ _
    (fun x ↦ Real.rpow_nonneg (hw x).le _) u p

end General
end SteklovLean.Costa
