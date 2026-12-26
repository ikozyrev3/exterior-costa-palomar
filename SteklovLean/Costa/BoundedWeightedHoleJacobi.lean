module

public import SteklovLean.Costa.WeightedHoleValueHolder

@[expose] public section

/-! The genuine Jacobi operator from the entire weighted source into the full
weighted Holder target. Bounds in this file are for fixed epsilon. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa
open Complex InnerProductSpace Laplacian
open scoped Topology NNReal
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
attribute [local instance] weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace
attribute [local instance] weightedRobinSourceCompleteSpace

section QuantitativeHolder
variable {X F : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


end QuantitativeHolder


lemma costaPhysicalHolePotential_memHolder (ε : ℝ) (α : ℝ≥0) (hα : α ≤ 1) :
    MemHolder α (costaPhysicalHolePotential ε) := by
  have hval : LipschitzWith 1 (Subtype.val : CostaPhysicalHoleCarrier ε → CostaParameterTorus) :=
    isometry_subtype_coe.lipschitzWith
  have h := (costaCompactifiedPotential_memHolder α hα).holderWith.comp hval.holderWith
  change MemHolder α (costaCompactifiedPotential ∘ (Subtype.val : CostaPhysicalHoleCarrier ε → CostaParameterTorus))
  simpa only [mul_one] using h.memHolder

lemma costaWeightedHoleJacobiContinuousOperator_memHolder
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM) (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    MemHolder α (costaWeightedHoleJacobiContinuousOperator hHM ε hε α u) := by
  have hLap := scaledLocalHolderSpace_memHolder α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) (costaWeightedHoleLaplacian hHM ε hε α u)
  have hProd := compactHolder_mul_memHolder α (costaPhysicalHolePotential ε)
    (costaWeightedSourceValueContinuousOperator hHM ε hε α u)
    (costaPhysicalHolePotential_memHolder ε α hα)
    (costaWeightedSourceValue_memHolder hHM ε hε hερ α α hα u)
  change MemHolder α (fun q => costaWeightedHoleJacobiContinuousOperator hHM ε hε α u q)
  simp_rw [costaWeightedHoleJacobiContinuousOperator_apply]
  exact hLap.add hProd

lemma costaWeightedHoleJacobiContinuousOperator_mem_target_range
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM) (α : ℝ≥0) (hα : α ≤ 1) :
    ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
      costaWeightedHoleJacobiContinuousOperator hHM ε hε α u ∈
        Set.range (costaPhysicalHoleHolderTargetToContinuous hHM ε hε α) := by
  intro u
  change costaWeightedHoleJacobiContinuousOperator hHM ε hε α u ∈
    Set.range (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε))
  rw [scaledLocalHolderToContinuous_range_memHolder]
  exact costaWeightedHoleJacobiContinuousOperator_memHolder hHM ε hε hερ α hα u

def costaWeightedHoleJacobi
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM) (α : ℝ≥0) (hα : α ≤ 1) :
    CostaPhysicalHoleWeightedSource hHM ε hε α →L[ℝ] CostaPhysicalHoleHolderTarget hHM ε α :=
  boundedLiftIntoReading (costaPhysicalHoleHolderTargetToContinuous hHM ε hε α)
    (costaPhysicalHoleHolderTargetToContinuous_injective hHM ε hε α)
    (costaWeightedHoleJacobiContinuousOperator hHM ε hε α)
    (costaWeightedHoleJacobiContinuousOperator_mem_target_range hHM ε hε hερ α hα)

lemma costaWeightedHoleJacobi_read
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM) (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaPhysicalHoleHolderTargetToContinuous hHM ε hε α (costaWeightedHoleJacobi hHM ε hε hερ α hα u) =
      costaWeightedHoleJacobiContinuousOperator hHM ε hε α u :=
  boundedLiftIntoReading_read (costaPhysicalHoleHolderTargetToContinuous hHM ε hε α)
    (costaPhysicalHoleHolderTargetToContinuous_injective hHM ε hε α)
    (costaWeightedHoleJacobiContinuousOperator hHM ε hε α)
    (costaWeightedHoleJacobiContinuousOperator_mem_target_range hHM ε hε hερ α hα) u


end SteklovLean.Costa
