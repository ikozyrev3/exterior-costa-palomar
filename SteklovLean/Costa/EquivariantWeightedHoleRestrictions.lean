module

public import SteklovLean.Costa.EquivariantWeightedHoleSpaces
public import SteklovLean.Costa.PhysicalHoleInteriorDensity
public import SteklovLean.Costa.PhysicalHoleJacobiCovariance

@[expose] public section

/-! The actual Jacobi and Robin maps preserve the exact signed character
subspaces of the full weighted carriers. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 3000000
namespace SteklovLean.Costa
open Set Manifold Bundle
open scoped Topology NNReal ContDiff Manifold Bundle
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
attribute [local instance] weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace weightedRobinSourceCompleteSpace
attribute [local instance] weightedHoleTargetNormedAddCommGroup weightedHoleTargetNormedSpace weightedHoleTargetCompleteSpace

lemma costaPhysicalHoleArticleWeightedSource_pullback_eq_smul
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (hu : u ∈ costaPhysicalHoleArticleWeightedSource hHM ε hε α) :
    costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u =
      costaArticleCharacter e • u := by
  apply costaPhysicalHoleWeightedSource_value_injective hHM ε hε hεnormal α
  change costaWeightedSourceValueContinuousOperator hHM ε hε α
      (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u) =
    costaWeightedSourceValueContinuousOperator hHM ε hε α (costaArticleCharacter e • u)
  calc
    costaWeightedSourceValueContinuousOperator hHM ε hε α
        (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u) =
      costaPhysicalHoleContinuousPullback ε e
        (costaWeightedSourceValueContinuousOperator hHM ε hε α u) :=
      costaPhysicalHoleWeightedSourceValuePullback_eq hHM ε hε α e u
    _ = costaArticleCharacter e • costaWeightedSourceValueContinuousOperator hHM ε hε α u := by
      ext q
      change costaWeightedSourceValueContinuousOperator hHM ε hε α u
          (costaPhysicalHoleAction ε e q) =
        costaArticleCharacter e * costaWeightedSourceValueContinuousOperator hHM ε hε α u q
      exact (costaPhysicalHoleArticleWeightedSource_mem hHM ε hε α u).mp hu e q
    _ = costaWeightedSourceValueContinuousOperator hHM ε hε α
        (costaArticleCharacter e • u) := by rw [map_smul]


lemma costaWeightedHoleJacobi_maps_articleSubmodule
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (hu : u ∈ costaPhysicalHoleArticleWeightedSource hHM ε hε α) :
    costaWeightedHoleJacobi hHM ε hε hερ α hα u ∈
      costaPhysicalHoleArticleWeightedTarget hHM ε hε α := by
  apply (costaPhysicalHoleArticleWeightedTarget_mem_iff_pullback hHM ε hε α _).2
  intro e
  have hsource := costaPhysicalHoleArticleWeightedSource_pullback_eq_smul
    hHM ε hε hεnormal α e u hu
  have hcov := costaWeightedHoleJacobi_covariant hHM ε hε hερ α hα e u
  rw [hsource, map_smul] at hcov
  exact hcov.symm

def costaWeightedHoleJacobiArticleRestriction
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1) :
    costaPhysicalHoleArticleWeightedSource hHM ε hε α →L[ℝ]
      costaPhysicalHoleArticleWeightedTarget hHM ε hε α :=
  ((costaWeightedHoleJacobi hHM ε hε hερ α hα).comp
      (costaPhysicalHoleArticleWeightedSource hHM ε hε α).subtypeL).codRestrict
    (costaPhysicalHoleArticleWeightedTarget hHM ε hε α)
    (fun u => costaWeightedHoleJacobi_maps_articleSubmodule hHM ε hε hερ hεnormal
      α hα u.val u.property)


end SteklovLean.Costa
