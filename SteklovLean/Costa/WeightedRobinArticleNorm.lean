module

public import SteklovLean.Costa.WeightedRobinGlobalNorm
public import SteklovLean.Costa.WeightedSourceArticleNorm

@[expose] public section

/-! Robin estimates with the weighted supremum-of-sum source expression.
The source tensor norm and boundary distance conventions remain explicit. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2400000
namespace SteklovLean.Costa
open Manifold
open scoped Topology NNReal ContDiff Manifold Bundle
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
attribute [local instance] weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

lemma costaWeightedRobin_global_scaled_article_norm_bound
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
          (costaBoundaryArclengthDerivative hHM ε hε hεnormal f) : ℝ) ≤ C * costaPhysicalHoleWeightedArticleSize hHM ε hε α u := by
  let hεnormal := hερ.trans_le (costaWeightedRobinOperatorRadius_le hHM)
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  obtain ⟨C, hC, hbound⟩ := costaWeightedRobin_global_scaled_norm_bound hHM ε hε hερ α hα
  refine ⟨C, hC, ?_⟩
  intro u
  exact (hbound u).trans (mul_le_mul_of_nonneg_left
    (costaPhysicalHoleWeightedArticleSize_comparison hHM ε hε α u).1 hC.le)

end SteklovLean.Costa
