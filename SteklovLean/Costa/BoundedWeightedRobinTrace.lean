module

public import SteklovLean.Costa.BoundaryHolderRange
public import SteklovLean.Costa.BoundedRangeReadingLift
public import SteklovLean.Costa.WeightedRobinContinuousOperator
public import SteklovLean.Costa.WeightedRobinHolderRegularity

@[expose] public section

/-! Actual bounded full weighted-source Robin operators into the complete
scaled physical-boundary Holder carrier, for every verified unit chart cover. -/
noncomputable section
universe u
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1600000
namespace SteklovLean.Costa
open Set Manifold Bundle
open scoped Topology ContDiff Manifold Bundle NNReal

attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace

local instance weightedRobinSourceNormedAddCommGroup
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    NormedAddCommGroup (CostaPhysicalHoleWeightedSource hHM ε hε α) := inferInstance

local instance weightedRobinSourceNormedSpace
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    NormedSpace ℝ (CostaPhysicalHoleWeightedSource hHM ε hε α) := inferInstance

local instance weightedRobinSourceCompleteSpace
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    CompleteSpace (CostaPhysicalHoleWeightedSource hHM ε hε α) :=
  costaPhysicalHoleWeightedSource_complete hHM ε hε α

def costaWeightedRobinOperatorRadius (hHM : HoffmanMeeks1985CostaEmbeddedness) : ℝ :=
  (costa_exists_weighted_Robin_C1_Holder_radius hHM).choose

lemma costaWeightedRobinOperatorRadius_pos (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    0 < costaWeightedRobinOperatorRadius hHM :=
  (costa_exists_weighted_Robin_C1_Holder_radius hHM).choose_spec.1

lemma costaWeightedRobinOperatorRadius_le (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    costaWeightedRobinOperatorRadius hHM ≤ costaBoundaryNormalRadius hHM :=
  (costa_exists_weighted_Robin_C1_Holder_radius hHM).choose_spec.2.choose

lemma costaWeightedRobinOperator_function_class
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaWeightedRobinOperatorRadius hHM) (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    let hεnormal := hερ.trans_le (costaWeightedRobinOperatorRadius_le hHM)
    let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (costaWeightedSourceBoundaryRobinReading hHM ε hε hεatlas α u) ∧
      MemHolder α (costaBoundaryArclengthDerivative hHM ε hε hεnormal
        (costaWeightedSourceBoundaryRobinReading hHM ε hε hεatlas α u)) :=
  (costa_exists_weighted_Robin_C1_Holder_radius hHM).choose_spec.2.choose_spec ε hε hερ α hα u

lemma costaWeightedRobinContinuousOperator_mem_scaled_range
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaWeightedRobinOperatorRadius hHM) (α : ℝ≥0) (hα : α ≤ 1) :
    let hεnormal := hερ.trans_le (costaWeightedRobinOperatorRadius_le hHM)
    let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
    let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
    ∀ {ι : Type u} [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i)
      (c : ι → OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ)
      (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε))
      (hsub : ∀ i, Icc (-r i) (r i) ⊆ (c i).target)
      (hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i))
      (hunit : ∀ i, ∀ t ∈ (c i).target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (c i).symm t 1‖ = 1),
      ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
        costaWeightedSourceBoundaryRobinContinuousOperator hHM ε hε hεnormal α u ∈
          Set.range (chartHolderScaledToContinuous r hr α c hcover ε hε) := by
  let hεnormal := hερ.trans_le (costaWeightedRobinOperatorRadius_le hHM)
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ {ι : Type u} [Fintype ι] r hr c hc hsub hcover hunit u, _
  intro ι _ r hr c hc hsub hcover hunit u
  apply (costaBoundary_scaled_Holder_graph_range_iff hHM ε hε hεnormal
    r hr α c hc hsub hcover hunit _).mpr
  have he : (costaWeightedSourceBoundaryRobinContinuousOperator hHM ε hε hεnormal α u :
      CostaPhysicalHoleBoundary ε → ℝ) = costaWeightedSourceBoundaryRobinReading hHM ε hε hεatlas α u := by
    funext q
    exact costaWeightedSourceBoundaryRobinContinuousOperator_apply hHM ε hε hεnormal α u q
  rw [he]
  exact costaWeightedRobinOperator_function_class hHM ε hε hερ α hα u

def costaWeightedRobinToScaledBoundary
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaWeightedRobinOperatorRadius hHM) (α : ℝ≥0) (hα : α ≤ 1) :
    let hεnormal := hερ.trans_le (costaWeightedRobinOperatorRadius_le hHM)
    let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
    let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
    ∀ {ι : Type u} [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i)
      (c : ι → OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ)
      (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε))
      (hsub : ∀ i, Icc (-r i) (r i) ⊆ (c i).target)
      (hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i))
      (hunit : ∀ i, ∀ t ∈ (c i).target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (c i).symm t 1‖ = 1),
      CostaPhysicalHoleWeightedSource hHM ε hε α →L[ℝ] chartHolderScaledRange r hr α c ε := by
  let hεnormal := hερ.trans_le (costaWeightedRobinOperatorRadius_le hHM)
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ {ι : Type u} [Fintype ι] r hr c hc hsub hcover hunit, _
  intro ι _ r hr c hc hsub hcover hunit
  let : CompleteSpace (chartHolderScaledRange r hr α c ε) := chartHolderScaledRange_complete r hr α c hcover ε hε
  exact boundedLiftIntoReading (chartHolderScaledToContinuous r hr α c hcover ε hε)
    (chartHolderScaledToContinuous_injective r hr α c hcover ε hε)
    (costaWeightedSourceBoundaryRobinContinuousOperator hHM ε hε hεnormal α)
    (costaWeightedRobinContinuousOperator_mem_scaled_range hHM ε hε hερ α hα r hr c hc hsub hcover hunit)

lemma costaWeightedRobinToScaledBoundary_read
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaWeightedRobinOperatorRadius hHM) (α : ℝ≥0) (hα : α ≤ 1) :
    let hεnormal := hερ.trans_le (costaWeightedRobinOperatorRadius_le hHM)
    let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
    let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
    ∀ {ι : Type u} [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i)
      (c : ι → OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ)
      (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε))
      (hsub : ∀ i, Icc (-r i) (r i) ⊆ (c i).target)
      (hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i))
      (hunit : ∀ i, ∀ t ∈ (c i).target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (c i).symm t 1‖ = 1),
      ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
        chartHolderScaledToContinuous r hr α c hcover ε hε
          (costaWeightedRobinToScaledBoundary hHM ε hε hερ α hα r hr c hc hsub hcover hunit u) =
        costaWeightedSourceBoundaryRobinContinuousOperator hHM ε hε hεnormal α u := by
  let hεnormal := hερ.trans_le (costaWeightedRobinOperatorRadius_le hHM)
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ {ι : Type u} [Fintype ι] r hr c hc hsub hcover hunit u, _
  intro ι _ r hr c hc hsub hcover hunit u
  let : CompleteSpace (chartHolderScaledRange r hr α c ε) := chartHolderScaledRange_complete r hr α c hcover ε hε
  exact boundedLiftIntoReading_read (chartHolderScaledToContinuous r hr α c hcover ε hε)
    (chartHolderScaledToContinuous_injective r hr α c hcover ε hε)
    (costaWeightedSourceBoundaryRobinContinuousOperator hHM ε hε hεnormal α)
    (costaWeightedRobinContinuousOperator_mem_scaled_range hHM ε hε hερ α hα r hr c hc hsub hcover hunit) u


end SteklovLean.Costa
