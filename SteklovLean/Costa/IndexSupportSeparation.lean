module

public import SteklovLean.Costa.CostaIndexGlobalCutoff

@[expose] public section

/-! Separation of compact index tests from the saddle and the shrinking ball. -/
noncomputable section
namespace SteklovLean.Costa
open Set Filter
open scoped Topology


/-- Every globally cut off test vanishes in a neighborhood of the saddle. -/
theorem costa_index_cutoff_eventually_zero (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1)
    (u : costaRegularTorusOpen → ℝ) :
    (fun q ↦ costaIndexGlobalSmoothLogCutoff δ q * u q) =ᶠ[
      𝓝 costaIndexSaddleRegularPoint] 0 := by
  have hs : Continuous (fun q : costaRegularTorusOpen ↦
      costaInvariantTorusSaddleScale q.val) :=
    costaInvariantTorusSaddleScale_continuous.comp continuous_subtype_val
  have hz : costaInvariantTorusSaddleScale
      costaIndexSaddleRegularPoint.val = 0 :=
    costaInvariantTorusSaddleScale_zero_iff _ |>.mpr rfl
  have hnear : ∀ᶠ q in 𝓝 costaIndexSaddleRegularPoint,
      costaInvariantTorusSaddleScale q.val < δ^2 := by
    apply hs.continuousAt.eventually_lt continuousAt_const
    rw [hz]
    exact sq_pos_of_pos hδ
  filter_upwards [hnear] with q hq
  simp [costaIndexGlobalSmoothLogCutoff_zero_of_inner δ hδ hδone q hq.le]


end SteklovLean.Costa
