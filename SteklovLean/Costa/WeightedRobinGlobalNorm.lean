module

public import SteklovLean.Costa.BoundedWeightedRobinTrace
public import SteklovLean.Costa.ScaledGlobalBoundaryNormComparison

@[expose] public section

/-! Global value/arclength-derivative Holder estimates for the actual full-source Robin map.
Constants in this file may depend on epsilon and the verified finite cover. -/
noncomputable section
universe u
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2400000
namespace SteklovLean.Costa
open Set Manifold Bundle Filter
open scoped Topology NNReal ContDiff Manifold Bundle

attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
attribute [local instance] weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

lemma chartHolderScaledReading_inverse_norm
    {M ι : Type*} [TopologicalSpace M] [CompactSpace M] [Fintype ι]
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (α : ℝ≥0)
    (c : ι → OpenPartialHomeomorph M ℝ)
    (hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i))
    (ε : ℝ) (hε : 0 < ε) (z : chartHolderScaledRange r hr α c ε) :
    ‖chartHolderScaledReading r hr α c ε
      ((chartHolderScaledEquiv r hr α c hcover ε hε).symm z)‖ = ‖z‖ := by
  have he := congrArg (fun v : chartHolderScaledRange r hr α c ε => ‖v‖)
    ((chartHolderScaledEquiv r hr α c hcover ε hε).apply_symm_apply z)
  exact he

lemma costaBoundary_scaled_range_global_Holder_norm_comparison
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
      let S := fun z : chartHolderScaledRange r hr α c ε =>
        let f := chartHolderScaledToContinuous r hr α c hcover ε hε z
        let hf := chartHolderScaled_contMDiff r hr α c hc hcover ε hε z
        ‖f‖ + ε * ‖costaBoundaryArclengthDerivativeCMap hHM ε hε hερ f hf‖ +
          ε ^ (1 + (α : ℝ)) * (nnHolderNorm α
            (costaBoundaryArclengthDerivative hHM ε hε hερ f) : ℝ)
      ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z, S z ≤ A * ‖z‖ ∧ ‖z‖ ≤ B * S z := by
  classical
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ {ι : Type u} [Fintype ι] r hr α c hc hsub hcover hunit, _
  intro ι _ r hr α c hc hsub hcover hunit
  obtain ⟨A, B, hA, hB, hbound⟩ := costaBoundary_scaled_global_Holder_norm_comparison
    hHM ε hε hερ r hr α c hc hsub hcover hunit
  refine ⟨A, B, hA, hB, ?_⟩
  intro z
  let v := (chartHolderScaledEquiv r hr α c hcover ε hε).symm z
  let f := chartHolderScaledToContinuous r hr α c hcover ε hε z
  let hf := chartHolderScaled_contMDiff r hr α c hc hcover ε hε z
  have hnorm : ‖costaBoundaryArclengthDerivativeCMap hHM ε hε hερ f hf‖ =
      ‖chartHolderBoundaryDifferentialNorm r hr α c hc hsub hcover hunit v‖ := by
    rw [ContinuousMap.norm_eq_iSup_norm, ContinuousMap.norm_eq_iSup_norm]
    apply congrArg
    funext q
    change ‖costaBoundaryArclengthDerivative hHM ε hε hερ f q‖ =
      ‖‖mvfderiv 𝓘(ℝ, ℝ) (chartHolderBoundaryToContinuous r hr α c v) q‖‖
    calc
      ‖costaBoundaryArclengthDerivative hHM ε hε hερ f q‖ =
          ‖mvfderiv 𝓘(ℝ, ℝ) f q‖ := by
        rw [Real.norm_eq_abs, abs_costaBoundaryArclengthDerivative hHM ε hε hερ f q]
      _ = ‖‖mvfderiv 𝓘(ℝ, ℝ) f q‖‖ :=
        (Real.norm_of_nonneg (norm_nonneg (mvfderiv 𝓘(ℝ, ℝ) f q))).symm
  have hz := chartHolderScaledReading_inverse_norm r hr α c hcover ε hε z
  have hb := hbound v
  change ‖f‖ + ε * ‖costaBoundaryArclengthDerivativeCMap hHM ε hε hερ f hf‖ +
      ε ^ (1 + (α : ℝ)) * (nnHolderNorm α (costaBoundaryArclengthDerivative hHM ε hε hερ f) : ℝ) ≤ A * ‖z‖ ∧
    ‖z‖ ≤ B * (‖f‖ + ε * ‖costaBoundaryArclengthDerivativeCMap hHM ε hε hερ f hf‖ +
      ε ^ (1 + (α : ℝ)) * (nnHolderNorm α (costaBoundaryArclengthDerivative hHM ε hε hερ f) : ℝ))
  rw [hnorm]
  simpa only [v, f, chartHolderScaledToContinuous, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, hz] using hb

/-- The genuine Robin trace has a global scaled value/derivative/Holder bound,
for every full weighted source element. The constant is for fixed epsilon. -/
lemma costaWeightedRobin_global_scaled_norm_bound
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaWeightedRobinOperatorRadius hHM) (α : ℝ≥0) (hα : α ≤ 1) :
    let hεnormal := hερ.trans_le (costaWeightedRobinOperatorRadius_le hHM)
    let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
    ∃ C : ℝ, 0 < C ∧ ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
      let f := costaWeightedSourceBoundaryRobinContinuousOperator hHM ε hε hεnormal α u
      let hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f :=
        (costaWeightedRobinOperator_function_class hHM ε hε hερ α hα u).1
      ‖f‖ + ε * ‖costaBoundaryArclengthDerivativeCMap hHM ε hε hεnormal f hf‖ +
        ε ^ (1 + (α : ℝ)) * (nnHolderNorm α
          (costaBoundaryArclengthDerivative hHM ε hε hεnormal f) : ℝ) ≤ C * ‖u‖ := by
  classical
  let hεnormal := hερ.trans_le (costaWeightedRobinOperatorRadius_le hHM)
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  obtain ⟨s, c, r, hr, hcover, hp, _⟩ := costaBoundary_exists_complete_scaled_Holder_graph hHM ε hε hεatlas
  let hc := fun q : s => (hp q).2.2.1
  let hsub := fun q : s => (hp q).2.2.2.2
  let hunit := fun q : s => (hp q).2.2.2.1
  obtain ⟨A, B, hA, hB, hcompare⟩ := costaBoundary_scaled_range_global_Holder_norm_comparison
    hHM ε hε hεnormal (fun q : s => r q) (fun q => hr q) α (fun q => c q) hc hsub hcover hunit
  let L := costaWeightedRobinToScaledBoundary hHM ε hε hερ α hα
    (fun q : s => r q) (fun q => hr q) (fun q => c q) hc hsub hcover hunit
  obtain ⟨K, hK, hbound⟩ := L.bound
  refine ⟨(A + 1) * K, mul_pos (by linarith) hK, ?_⟩
  intro u
  have hs := (hcompare (L u)).1
  have hread := costaWeightedRobinToScaledBoundary_read hHM ε hε hερ α hα
    (fun q : s => r q) (fun q => hr q) (fun q => c q) hc hsub hcover hunit u
  have hn : A * ‖L u‖ ≤ ((A + 1) * K) * ‖u‖ := by
    have hfirst := mul_le_mul_of_nonneg_left (hbound u) hA
    have hn := norm_nonneg u
    nlinarith
  apply le_trans ?_ hn
  simpa only [L, hread] using hs


end SteklovLean.Costa
