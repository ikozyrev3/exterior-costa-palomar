module

public import SteklovLean.Costa.PhysicalHoleSymmetryAction

@[expose] public section

/-! Actual symmetry pullbacks on the full weighted Holder target.
They preserve its weighted value and exact local quotient norm, uniformly in epsilon. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000
namespace SteklovLean.Costa
open scoped Topology NNReal

lemma costaPhysicalHoleHolderPullback_member
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup) (u : CostaPhysicalHoleHolderTarget hHM ε α) :
    LocalWeightedHolderMember α (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
      (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))
      (costaPhysicalHoleContinuousPullback ε e (costaPhysicalHoleHolderTargetToContinuous hHM ε hε α u)) := by
  have hu := (costaPhysicalHoleHolderTarget_norm_iff hHM ε hε α u ‖u‖ (norm_nonneg u)).mp le_rfl
  apply (LocalWeightedHolderMember_iff_bound α _ _ _).mpr
  refine ⟨‖u‖, norm_nonneg u, ?_⟩
  intro p
  change ‖localWeightedHolderDifference α _ _
    (fun q => costaPhysicalHoleHolderTargetToContinuous hHM ε hε α u (costaPhysicalHoleAction ε e q)) p‖ ≤ ‖u‖
  rw [costaPhysicalHoleHolderDifference_action]
  exact hu.2 (costaPhysicalHoleHolderPairAction hHM ε e p)

def costaPhysicalHoleHolderPullbackValue
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup) (u : CostaPhysicalHoleHolderTarget hHM ε α) :
    CostaPhysicalHoleHolderTarget hHM ε α :=
  localWeightedHolderOfMember α (costaPhysicalHoleWeight hHM ε)
    (fun q => (costaPhysicalHoleWeight_pos hHM ε hε q).ne')
    (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
    (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))
    (costaPhysicalHoleContinuousPullback ε e (costaPhysicalHoleHolderTargetToContinuous hHM ε hε α u))
    (costaPhysicalHoleHolderPullback_member hHM ε hε α e u)

lemma costaPhysicalHoleHolderPullbackValue_read
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup) (u : CostaPhysicalHoleHolderTarget hHM ε α) :
    costaPhysicalHoleHolderTargetToContinuous hHM ε hε α (costaPhysicalHoleHolderPullbackValue hHM ε hε α e u) =
      costaPhysicalHoleContinuousPullback ε e (costaPhysicalHoleHolderTargetToContinuous hHM ε hε α u) :=
  localWeightedHolderOfMember_toContinuous _ _ _ _ _ _ _

lemma costaPhysicalHoleHolderPullbackValue_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup) (u : CostaPhysicalHoleHolderTarget hHM ε α) :
    ‖costaPhysicalHoleHolderPullbackValue hHM ε hε α e u‖ ≤ ‖u‖ := by
  have hu := (costaPhysicalHoleHolderTarget_norm_iff hHM ε hε α u ‖u‖ (norm_nonneg u)).mp le_rfl
  apply (costaPhysicalHoleHolderTarget_norm_iff hHM ε hε α _ ‖u‖ (norm_nonneg u)).mpr
  rw [costaPhysicalHoleHolderPullbackValue_read]
  constructor
  · intro q
    change costaPhysicalHoleWeight hHM ε q *
      ‖costaPhysicalHoleHolderTargetToContinuous hHM ε hε α u (costaPhysicalHoleAction ε e q)‖ ≤ ‖u‖
    rw [← costaPhysicalHoleWeight_action hHM ε e q]
    exact hu.1 (costaPhysicalHoleAction ε e q)
  · intro p
    change ‖localWeightedHolderDifference α _ _
      (fun q => costaPhysicalHoleHolderTargetToContinuous hHM ε hε α u (costaPhysicalHoleAction ε e q)) p‖ ≤ ‖u‖
    rw [costaPhysicalHoleHolderDifference_action]
    exact hu.2 (costaPhysicalHoleHolderPairAction hHM ε e p)

def costaPhysicalHoleHolderPullback
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup) :
    CostaPhysicalHoleHolderTarget hHM ε α →L[ℝ] CostaPhysicalHoleHolderTarget hHM ε α :=
  LinearMap.mkContinuous
    { toFun := fun u : CostaPhysicalHoleHolderTarget hHM ε α =>
        (costaPhysicalHoleHolderPullbackValue hHM ε hε α e u : CostaPhysicalHoleHolderTarget hHM ε α)
      map_add' := by
        intro u v
        apply costaPhysicalHoleHolderTargetToContinuous_injective hHM ε hε α
        simp only [costaPhysicalHoleHolderPullbackValue_read, map_add]
      map_smul' := by
        intro t u
        apply costaPhysicalHoleHolderTargetToContinuous_injective hHM ε hε α
        simp only [costaPhysicalHoleHolderPullbackValue_read, map_smul, RingHom.id_apply] }
    1 (by
      intro u
      change ‖costaPhysicalHoleHolderPullbackValue hHM ε hε α e u‖ ≤ 1 * ‖u‖
      simpa only [one_mul] using costaPhysicalHoleHolderPullbackValue_norm_le hHM ε hε α e u)

lemma costaPhysicalHoleHolderPullback_read
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup) (u : CostaPhysicalHoleHolderTarget hHM ε α) :
    costaPhysicalHoleHolderTargetToContinuous hHM ε hε α (costaPhysicalHoleHolderPullback hHM ε hε α e u) =
      costaPhysicalHoleContinuousPullback ε e (costaPhysicalHoleHolderTargetToContinuous hHM ε hε α u) :=
  costaPhysicalHoleHolderPullbackValue_read hHM ε hε α e u


end SteklovLean.Costa
