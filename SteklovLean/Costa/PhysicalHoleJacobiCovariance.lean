module

public import SteklovLean.Costa.BoundedWeightedHoleJacobi
public import SteklovLean.Costa.PhysicalHoleHolderPullback
public import SteklovLean.Costa.PhysicalHoleLiftSymmetry

@[expose] public section

/-! Covariance of the actual flat Jacobi operator under the article
symmetries. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 8000000
namespace SteklovLean.Costa
open Complex Laplacian
open scoped Topology NNReal

local instance jacobiCovarianceHessianNormedAddCommGroup :
    NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := inferInstance
local instance jacobiCovarianceHessianNormedSpace :
    NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := inferInstance

lemma costaFlatHessianTrace_physicalHolePullback
    (e : costaArticleSymmetryGroup) (H : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) :
    costaFlatHessianTrace (costaPhysicalHoleHessianPullback e H) =
      costaFlatHessianTrace H := by
  rw [costaFlatHessianTrace_apply, costaPhysicalHoleHessianPullback_apply,
    costaPhysicalHoleHessianPullback_apply, costaFlatHessianTrace_apply]
  cases h : costaArticleDihedralEquiv.symm e with
  | r i =>
      fin_cases i <;>
        simp [costaPhysicalHolePlaneIsometry, h, costaPlaneQuarterTurnIsometry_apply,
          costaPlaneQuarterTurnIsometry_pow_apply, ZMod.val] <;> abel
  | sr i =>
      fin_cases i <;>
        simp [costaPhysicalHolePlaneIsometry, h, costaPlaneQuarterTurnIsometry_apply,
          costaPlaneQuarterTurnIsometry_pow_apply, ZMod.val] <;> abel

lemma costaWeightedHoleLaplacian_continuous_covariant
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaPhysicalHoleHolderTargetToContinuous hHM ε hε α
      (costaWeightedHoleLaplacian hHM ε hε α
        (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u)) =
    costaPhysicalHoleContinuousPullback ε e
      (costaPhysicalHoleHolderTargetToContinuous hHM ε hε α
        (costaWeightedHoleLaplacian hHM ε hε α u)) := by
  ext q
  rw [costaWeightedHoleLaplacian_apply, costaPhysicalHoleWeightedSourcePullback_apply]
  simp only [costaPhysicalHoleContinuousPullback, ContinuousMap.compCLM_apply,
    ContinuousMap.comp_apply, costaWeightedHoleLaplacian_apply,
    costaPhysicalHoleWeightedSourcePullbackValue]
  change costaFlatHessianTrace
      (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε)
        (costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e u.val.2.2) q) =
    costaFlatHessianTrace
      (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
        (costaPhysicalHoleAction ε e q))
  rw [costaPhysicalHoleHessianHolderPullbackValue_read,
    costaPhysicalHoleHessianPullbackContinuous_apply]
  exact costaFlatHessianTrace_physicalHolePullback e
    (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 (costaPhysicalHoleAction ε e q))

lemma costaWeightedHoleJacobiContinuous_covariant
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaWeightedHoleJacobiContinuousOperator hHM ε hε α
      (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u) =
    costaPhysicalHoleContinuousPullback ε e
      (costaWeightedHoleJacobiContinuousOperator hHM ε hε α u) := by
  ext q
  simp only [costaPhysicalHoleContinuousPullback, ContinuousMap.compCLM_apply,
    ContinuousMap.comp_apply]
  have hLap := congrArg (fun f : C(CostaPhysicalHoleCarrier ε, ℝ) => f q)
    (costaWeightedHoleLaplacian_continuous_covariant hHM ε hε α e u)
  change costaPhysicalHoleHolderTargetToContinuous hHM ε hε α
      (costaWeightedHoleLaplacian hHM ε hε α
        (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u)) q =
    costaPhysicalHoleHolderTargetToContinuous hHM ε hε α
      (costaWeightedHoleLaplacian hHM ε hε α u)
      (costaPhysicalHoleAction ε e q) at hLap
  have hValue := congrArg (fun f : C(CostaPhysicalHoleCarrier ε, ℝ) => f q)
    (costaPhysicalHoleWeightedSourceValuePullback_eq hHM ε hε α e u)
  change costaWeightedSourceValueContinuousOperator hHM ε hε α
      (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u) q =
    costaWeightedSourceValueContinuousOperator hHM ε hε α u
      (costaPhysicalHoleAction ε e q) at hValue
  rw [costaWeightedHoleJacobiContinuousOperator_apply,
    costaWeightedHoleJacobiContinuousOperator_apply]
  have hPot : costaPhysicalHolePotential ε (costaPhysicalHoleAction ε e q) =
      costaPhysicalHolePotential ε q :=
    costaPhysicalHolePotential_action ε e q
  calc
    _ = costaPhysicalHoleHolderTargetToContinuous hHM ε hε α
          (costaWeightedHoleLaplacian hHM ε hε α u)
          (costaPhysicalHoleAction ε e q) +
        costaPhysicalHolePotential ε (costaPhysicalHoleAction ε e q) *
          costaWeightedSourceValueContinuousOperator hHM ε hε α u
            (costaPhysicalHoleAction ε e q) := by
      rw [hLap, hValue, hPot]
    _ = _ :=
      (costaWeightedHoleJacobiContinuousOperator_apply hHM ε hε α u
        (costaPhysicalHoleAction ε e q)).symm

lemma costaWeightedHoleJacobi_covariant
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1) (e : costaArticleSymmetryGroup)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaWeightedHoleJacobi hHM ε hε hερ α hα
      (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u) =
      costaPhysicalHoleHolderPullback hHM ε hε α e
      (costaWeightedHoleJacobi hHM ε hε hερ α hα u) := by
  apply costaPhysicalHoleHolderTargetToContinuous_injective hHM ε hε α
  calc
    costaPhysicalHoleHolderTargetToContinuous hHM ε hε α
        (costaWeightedHoleJacobi hHM ε hε hερ α hα
          (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u)) =
      costaWeightedHoleJacobiContinuousOperator hHM ε hε α
        (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u) :=
      costaWeightedHoleJacobi_read hHM ε hε hερ α hα _
    _ = costaPhysicalHoleContinuousPullback ε e
          (costaWeightedHoleJacobiContinuousOperator hHM ε hε α u) :=
      costaWeightedHoleJacobiContinuous_covariant hHM ε hε α e u
    _ = costaPhysicalHoleHolderTargetToContinuous hHM ε hε α
          (costaPhysicalHoleHolderPullback hHM ε hε α e
            (costaWeightedHoleJacobi hHM ε hε hερ α hα u)) :=
      (congrArg (costaPhysicalHoleContinuousPullback ε e)
        (costaWeightedHoleJacobi_read hHM ε hε hερ α hα u)).symm.trans
        (costaPhysicalHoleHolderPullback_read hHM ε hε α e
          (costaWeightedHoleJacobi hHM ε hε hερ α hα u)).symm

end SteklovLean.Costa
