module

public import SteklovLean.Costa.BoundedWeightedRobinTrace
public import SteklovLean.Costa.CompactHolderLaplacian
public import SteklovLean.Costa.LocalWeightedHolderLinearMap

@[expose] public section

/-! The actual flat Laplacian on the full weighted physical-hole source.
The bound two is independent of epsilon and the weight. No potential term,
Jacobi inverse, or uniform Robin estimate is asserted here. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1600000
namespace SteklovLean.Costa
open Complex InnerProductSpace Laplacian
open scoped Topology NNReal
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
attribute [local instance] weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace
attribute [local instance] costaFlatHessianTraceNorm

def costaWeightedSourceHessian
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    CostaPhysicalHoleWeightedSource hHM ε hε α →L[ℝ]
      ScaledLocalHolderSpace (F := ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) α (costaPhysicalHoleWeight hHM ε) :=
  ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
    (CostaPhysicalHoleWeightedSource hHM ε hε α).subtypeL


def costaWeightedHoleLaplacian
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    CostaPhysicalHoleWeightedSource hHM ε hε α →L[ℝ] CostaPhysicalHoleHolderTarget hHM ε α :=
  (scaledLocalHolderPostCLM α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) costaFlatHessianTrace).comp
      (costaWeightedSourceHessian hHM ε hε α)

lemma costaWeightedHoleLaplacian_apply
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (q : CostaPhysicalHoleCarrier ε) :
    costaPhysicalHoleHolderTargetToContinuous hHM ε hε α (costaWeightedHoleLaplacian hHM ε hε α u) q =
      costaFlatHessianTrace (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q) :=
  scaledLocalHolderPostCLM_read α _ _ _ _ q


lemma costaWeightedHoleLaplacian_actual
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (z : costaPhysicalHoleInteriorLift ε) :
    costaPhysicalHoleHolderTargetToContinuous hHM ε hε α (costaWeightedHoleLaplacian hHM ε hε α u)
      (costaPhysicalHoleInteriorReading ε z) =
      laplacian (openLiftReading (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε)
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)) z.val := by
  rw [costaWeightedHoleLaplacian_apply]
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  rw [weightedOpenC2Graph_second_fderiv α _ _ _ (costaPhysicalHoleInteriorLift_isOpen ε) _ u z]
  rfl


end SteklovLean.Costa
