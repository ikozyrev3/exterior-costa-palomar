module

public import SteklovLean.Costa.WeightedHoleValueHolder

@[expose] public section

/-! The full actual weighted physical-hole Jacobi/Robin boundary operator.
All target charts are genuine geometric charts; bounds are for fixed epsilon. -/
noncomputable section
universe u
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1600000
namespace SteklovLean.Costa
open Set Manifold Bundle
open scoped Topology NNReal ContDiff Manifold Bundle
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
attribute [local instance] weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

local instance weightedHoleTargetNormedAddCommGroup
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (α : ℝ≥0) :
    NormedAddCommGroup (CostaPhysicalHoleHolderTarget hHM ε α) := inferInstance

local instance weightedHoleTargetNormedSpace
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (α : ℝ≥0) :
    NormedSpace ℝ (CostaPhysicalHoleHolderTarget hHM ε α) := inferInstance

local instance weightedHoleTargetCompleteSpace
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (α : ℝ≥0) :
    CompleteSpace (CostaPhysicalHoleHolderTarget hHM ε α) :=
  costaPhysicalHoleHolderTarget_complete hHM ε α

def costaWeightedHoleBoundaryRadius (hHM : HoffmanMeeks1985CostaEmbeddedness) : ℝ :=
  min (costaWeightedSourceValueHolderRadius hHM) (costaWeightedRobinOperatorRadius hHM)

lemma costaWeightedHoleBoundaryRadius_pos (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    0 < costaWeightedHoleBoundaryRadius hHM :=
  lt_min (costaWeightedSourceValueHolderRadius_pos hHM) (costaWeightedRobinOperatorRadius_pos hHM)

lemma costaWeightedHoleBoundaryRadius_le_value (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    costaWeightedHoleBoundaryRadius hHM ≤ costaWeightedSourceValueHolderRadius hHM := min_le_left _ _

lemma costaWeightedHoleBoundaryRadius_le_Robin (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    costaWeightedHoleBoundaryRadius hHM ≤ costaWeightedRobinOperatorRadius hHM := min_le_right _ _


end SteklovLean.Costa
