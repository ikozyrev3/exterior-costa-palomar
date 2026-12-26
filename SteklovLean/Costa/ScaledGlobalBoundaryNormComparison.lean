module

public import SteklovLean.Costa.QuantitativeCanonicalBoundaryHolder
public import SteklovLean.Costa.ReverseCanonicalBoundaryHolder

@[expose] public section

/-! Actual epsilon-scaled global boundary norm comparison. -/
noncomputable section
universe u
namespace SteklovLean.Costa
open Filter Set Manifold Bundle
open scoped Topology NNReal ContDiff Manifold Bundle

section Generic
variable {M ι : Type*} [TopologicalSpace M] [CompactSpace M] [Fintype ι]
  [ChartedSpace ℝ M]
  [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, ℝ) p)]

set_option maxHeartbeats 1200000 in
lemma chartHolderScaledReading_norm_le_of_local_seminorm_bound
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (α : ℝ≥0)
    (c : ι → OpenPartialHomeomorph M ℝ)
    (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ M)
    (hsub : ∀ i, Icc (-r i) (r i) ⊆ (c i).target)
    (hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i))
    (hunit : ∀ i, ∀ t ∈ (c i).target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (c i).symm t 1‖ = 1)
    (ε : ℝ) (hε : 0 < ε) (u : chartHolderBoundaryGraph r hr α c) (T : ℝ)
    (hT : ∀ i, (nnHolderNorm α (compactHolderToContinuous α
      (intervalHolderC1Derivative (-r i) (r i) (by linarith [hr i]) α (u.val.2 i))) : ℝ) ≤ T) :
    ‖chartHolderScaledReading r hr α c ε u‖ ≤ max ‖chartHolderBoundaryToContinuous r hr α c u‖
      (max (ε * ‖chartHolderBoundaryDifferentialNorm r hr α c hc hsub hcover hunit u‖)
        (ε ^ (1 + (α : ℝ)) * T)) := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))).mpr
  intro i
  let D := intervalHolderC1Derivative (-r i) (r i) (by linarith [hr i]) α (u.val.2 i)
  have hv : ‖intervalHolderC1ToContinuous (-r i) (r i) (by linarith [hr i]) α (u.val.2 i)‖ ≤
      ‖chartHolderBoundaryToContinuous r hr α c u‖ := by
    rw [chartHolderBoundary_value_norm_eq_family r hr α c hcover u]
    exact norm_le_pi_norm (fun j => intervalHolderC1ToContinuous (-r j) (r j) (by linarith [hr j]) α (u.val.2 j)) i
  have hd : ‖compactHolderToContinuous α D‖ ≤
      ‖chartHolderBoundaryDifferentialNorm r hr α c hc hsub hcover hunit u‖ := by
    rw [chartHolderBoundary_differential_norm_eq_family r hr α c hc hsub hcover hunit u]
    exact norm_le_pi_norm (fun j => compactHolderToContinuous α
      (intervalHolderC1Derivative (-r j) (r j) (by linarith [hr j]) α (u.val.2 j))) i
  rw [chartHolderScaledReading_apply, intervalHolderScaledReading_norm_eq_Holder _ _ _ _ ε hε]
  exact max_le (hv.trans (le_max_left _ _))
    (max_le ((mul_le_mul_of_nonneg_left hd hε.le).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
      ((mul_le_mul_of_nonneg_left (hT i) (Real.rpow_nonneg hε.le _)).trans
        ((le_max_right _ _).trans (le_max_right _ _))))

end Generic
set_option maxHeartbeats 2400000 in
lemma costaBoundary_scaled_global_Holder_norm_comparison
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let := costaBoundaryFlatRiemannianBundle hHM ε hε (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    ∀ {ι : Type u} [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i) (α : ℝ≥0)
      (c : ι → OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ)
      (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε))
      (hsub : ∀ i, Icc (-r i) (r i) ⊆ (c i).target)
      (hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i))
      (hunit : ∀ i, ∀ t ∈ (c i).target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (c i).symm t 1‖ = 1)
,
      let S := fun u : chartHolderBoundaryGraph r hr α c =>
        ‖chartHolderBoundaryToContinuous r hr α c u‖ +
        ε * ‖chartHolderBoundaryDifferentialNorm r hr α c hc hsub hcover hunit u‖ +
        ε ^ (1 + (α : ℝ)) * (nnHolderNorm α (costaBoundaryArclengthDerivative hHM ε hε hερ
          (chartHolderBoundaryToContinuous r hr α c u)) : ℝ)
      ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ u, S u ≤ A * ‖chartHolderScaledReading r hr α c ε u‖ ∧
        ‖chartHolderScaledReading r hr α c ε u‖ ≤ B * S u := by
  classical
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ {ι : Type u} [Fintype ι] r hr α c hc hsub hcover hunit, _
  intro ι _ r hr α c hc hsub hcover hunit
  obtain ⟨A, hA, hforward⟩ := costaBoundaryArclength_global_seminorm_bound
    hHM ε hε hερ r hr α c hc hsub hcover hunit
  obtain ⟨B, hreverse⟩ := costaBoundaryArclength_all_core_seminorm_reverse_bound
    hHM ε hε hερ r hr α c hc hsub hcover hunit
  let P : ℝ := ε ^ (1 + (α : ℝ))
  let K : ℝ := max 1 (max ε⁻¹ P⁻¹)
  have hP : 0 ≤ P := Real.rpow_nonneg hε.le _
  have hK : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  refine ⟨2 + P * A * K, max 1 (B : ℝ), by positivity, by positivity, ?_⟩
  intro u
  let f := chartHolderBoundaryToContinuous r hr α c u
  let G := chartHolderBoundaryDifferentialNorm r hr α c hc hsub hcover hunit u
  let H : ℝ := nnHolderNorm α (costaBoundaryArclengthDerivative hHM ε hε hερ f)
  let R : ℝ := ‖chartHolderScaledReading r hr α c ε u‖
  change ‖f‖ + ε * ‖G‖ + P * H ≤ (2 + P * A * K) * R ∧
    R ≤ max 1 (B : ℝ) * (‖f‖ + ε * ‖G‖ + P * H)
  have hsup := chartHolderBoundary_scaled_intrinsic_supremum_bounds
    r hr α c hc hsub hcover hunit ε hε u
  have hv : ‖f‖ ≤ R := hsup.1
  have hd : ε * ‖G‖ ≤ R := hsup.2
  have hh : H ≤ A * ‖u‖ := hforward u
  have hu : ‖u‖ ≤ K * R := chartHolder_norm_le_scaledReading r hr α c hcover ε hε u
  have hH : 0 ≤ H := NNReal.coe_nonneg _
  constructor
  · have hweighted : P * H ≤ (P * A * K) * R := by
      calc
        P * H ≤ P * (A * ‖u‖) := mul_le_mul_of_nonneg_left hh hP
        _ ≤ P * (A * (K * R)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hA) hP
        _ = (P * A * K) * R := by ring
    nlinarith
  · have hlocal : ∀ i, (nnHolderNorm α (compactHolderToContinuous α
        (intervalHolderC1Derivative (-r i) (r i) (by linarith [hr i]) α (u.val.2 i))) : ℝ) ≤
        H * (B : ℝ) := by
      intro i
      exact_mod_cast hreverse u i
    have hn := chartHolderScaledReading_norm_le_of_local_seminorm_bound
      r hr α c hc hsub hcover hunit ε hε u (H * (B : ℝ)) hlocal
    have hsum : 0 ≤ ‖f‖ + ε * ‖G‖ + P * H := by positivity
    have hvs : ‖f‖ ≤ ‖f‖ + ε * ‖G‖ + P * H := by
      linarith [mul_nonneg hε.le (norm_nonneg G), mul_nonneg hP hH]
    have hgs : ε * ‖G‖ ≤ ‖f‖ + ε * ‖G‖ + P * H := by
      linarith [norm_nonneg f, mul_nonneg hP hH]
    have hhs : P * H ≤ ‖f‖ + ε * ‖G‖ + P * H := by
      linarith [norm_nonneg f, mul_nonneg hε.le (norm_nonneg G)]
    have hscale : ‖f‖ + ε * ‖G‖ + P * H ≤
        max 1 (B : ℝ) * (‖f‖ + ε * ‖G‖ + P * H) := by
      nlinarith [le_max_left (1 : ℝ) (B : ℝ)]
    apply hn.trans
    apply max_le (hvs.trans hscale)
    apply max_le (hgs.trans hscale)
    calc
      P * (H * (B : ℝ)) = (P * H) * (B : ℝ) := by ring
      _ ≤ (‖f‖ + ε * ‖G‖ + P * H) * (B : ℝ) :=
        mul_le_mul_of_nonneg_right hhs B.coe_nonneg
      _ ≤ (‖f‖ + ε * ‖G‖ + P * H) * max 1 (B : ℝ) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hsum
      _ = max 1 (B : ℝ) * (‖f‖ + ε * ‖G‖ + P * H) := mul_comm _ _

end SteklovLean.Costa
