module

public import SteklovLean.Costa.EquivariantContinuousReading
public import SteklovLean.Costa.PhysicalHoleHolderPullback
public import SteklovLean.Costa.WeightedHoleBoundaryOperator

@[expose] public section

/-! Closed, complete full weighted physical-hole spaces with the actual article
character. Operator covariance and signed restrictions are proved separately. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000
namespace SteklovLean.Costa
open Set
open scoped Topology NNReal
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
attribute [local instance] weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace weightedRobinSourceCompleteSpace
attribute [local instance] weightedHoleTargetNormedAddCommGroup weightedHoleTargetNormedSpace weightedHoleTargetCompleteSpace

def costaPhysicalHoleArticleWeightedSource
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    Submodule ℝ (CostaPhysicalHoleWeightedSource hHM ε hε α) :=
  readingCharacterSubmodule (costaWeightedSourceValueContinuousOperator hHM ε hε α)
    (costaPhysicalHoleAction ε) costaArticleCharacter

def costaPhysicalHoleArticleWeightedTarget
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    Submodule ℝ (CostaPhysicalHoleHolderTarget hHM ε α) :=
  readingCharacterSubmodule (costaPhysicalHoleHolderTargetToContinuous hHM ε hε α)
    (costaPhysicalHoleAction ε) costaArticleCharacter

lemma costaPhysicalHoleArticleWeightedSource_mem
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    u ∈ costaPhysicalHoleArticleWeightedSource hHM ε hε α ↔
      ∀ e q, costaWeightedSourceValueContinuousOperator hHM ε hε α u (costaPhysicalHoleAction ε e q) =
        costaArticleCharacter e * costaWeightedSourceValueContinuousOperator hHM ε hε α u q := Iff.rfl

lemma costaPhysicalHoleArticleWeightedTarget_mem
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (f : CostaPhysicalHoleHolderTarget hHM ε α) :
    f ∈ costaPhysicalHoleArticleWeightedTarget hHM ε hε α ↔
      ∀ e q, costaPhysicalHoleHolderTargetToContinuous hHM ε hε α f (costaPhysicalHoleAction ε e q) =
        costaArticleCharacter e * costaPhysicalHoleHolderTargetToContinuous hHM ε hε α f q := Iff.rfl

lemma costaPhysicalHoleArticleWeightedSource_isClosed
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    IsClosed (costaPhysicalHoleArticleWeightedSource hHM ε hε α : Set (CostaPhysicalHoleWeightedSource hHM ε hε α)) :=
  readingCharacterSubmodule_isClosed _ _ _


instance costaPhysicalHoleArticleWeightedSource_complete
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    CompleteSpace (costaPhysicalHoleArticleWeightedSource hHM ε hε α) :=
  (costaPhysicalHoleArticleWeightedSource_isClosed hHM ε hε α).completeSpace_coe


lemma costaPhysicalHoleArticleWeightedTarget_reading_range
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    Set.range ((costaPhysicalHoleHolderTargetToContinuous hHM ε hε α).comp
      (costaPhysicalHoleArticleWeightedTarget hHM ε hε α).subtypeL) =
      {f : C(CostaPhysicalHoleCarrier ε, ℝ) | LocalWeightedHolderMember α
        (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
        (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi)) f ∧
        ∀ e q, f (costaPhysicalHoleAction ε e q) = costaArticleCharacter e * f q} := by
  unfold costaPhysicalHoleArticleWeightedTarget
  rw [readingCharacterSubmodule_range, costaPhysicalHoleHolderTargetToContinuous_range]
  rfl

lemma costaPhysicalHoleArticleWeightedTarget_mem_iff_pullback
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (f : CostaPhysicalHoleHolderTarget hHM ε α) :
    f ∈ costaPhysicalHoleArticleWeightedTarget hHM ε hε α ↔
      ∀ e, costaPhysicalHoleHolderPullback hHM ε hε α e f = costaArticleCharacter e • f := by
  rw [costaPhysicalHoleArticleWeightedTarget_mem]
  constructor
  · intro hf e
    apply costaPhysicalHoleHolderTargetToContinuous_injective hHM ε hε α
    rw [costaPhysicalHoleHolderPullback_read, map_smul]
    ext q
    change costaPhysicalHoleHolderTargetToContinuous hHM ε hε α f (costaPhysicalHoleAction ε e q) =
      costaArticleCharacter e * costaPhysicalHoleHolderTargetToContinuous hHM ε hε α f q
    exact hf e q
  · intro hf e q
    have H := congrArg (costaPhysicalHoleHolderTargetToContinuous hHM ε hε α) (hf e)
    rw [costaPhysicalHoleHolderPullback_read, map_smul] at H
    have hq := congrArg (fun g : C(CostaPhysicalHoleCarrier ε, ℝ) => g q) H
    exact hq

lemma costaPhysicalHoleArticleWeightedSource_mem_iff_normalized_value
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    u ∈ costaPhysicalHoleArticleWeightedSource hHM ε hε α ↔
      ∀ e q, u.val.1 (costaPhysicalHoleAction ε e q) = costaArticleCharacter e * u.val.1 q := by
  rw [costaPhysicalHoleArticleWeightedSource_mem]
  constructor
  · intro hu e q
    have he := hu e q
    rw [costaWeightedSourceValueContinuousOperator_apply, costaWeightedSourceValueContinuousOperator_apply] at he
    change costaPhysicalHoleWeight hHM ε (costaPhysicalHoleAction ε e q) *
        u.val.1 (costaPhysicalHoleAction ε e q) =
      costaArticleCharacter e * (costaPhysicalHoleWeight hHM ε q * u.val.1 q) at he
    rw [costaPhysicalHoleWeight_action] at he
    apply mul_left_cancel₀ (costaPhysicalHoleWeight_pos hHM ε hε q).ne'
    exact he.trans (by ring)
  · intro hu e q
    rw [costaWeightedSourceValueContinuousOperator_apply, costaWeightedSourceValueContinuousOperator_apply]
    change costaPhysicalHoleWeight hHM ε (costaPhysicalHoleAction ε e q) *
        u.val.1 (costaPhysicalHoleAction ε e q) =
      costaArticleCharacter e * (costaPhysicalHoleWeight hHM ε q * u.val.1 q)
    rw [costaPhysicalHoleWeight_action, hu e q]
    ring

end SteklovLean.Costa
