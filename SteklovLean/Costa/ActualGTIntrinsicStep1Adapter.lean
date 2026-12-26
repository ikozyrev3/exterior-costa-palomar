module

public import SteklovLean.Costa.ActualGTRobinZContinuous

@[expose] public section

/-! Feed the proved full weighted-X Step 1 estimate into the actual
article-equivariant contradiction carrier, retaining the intrinsic Robin Z
norm as the residual. -/

noncomputable section
namespace SteklovLean.Costa

open Filter Topology
open scoped NNReal
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 4000000

attribute [local instance] weightedRobinSourceNormedAddCommGroup
  weightedRobinSourceNormedSpace weightedHoleTargetNormedAddCommGroup
  weightedHoleTargetNormedSpace

/-- Failure of the article's uniform X-to-(Y×Z) estimate yields normalized
actual equivariant sources with vanishing Jacobi-plus-intrinsic-Robin residual.
The target is exactly the intrinsic physical Z datum from the proposition. -/
theorem costa_exists_unit_sequence_of_no_uniform_intrinsic_article_estimate
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hα : α ≤ 1)
    (hno : ¬ ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ e : CostaSmallParameter (costaUniformSequenceCutoff hHM),
        (e : ℝ) < δ →
        ∀ u : CostaUniformSequenceSource hHM α e,
          costaPhysicalHoleWeightedArticleSize hHM e.val e.property.1 α u.val ≤
            C * costaUniformIntrinsicArticleResidual hHM α hα e u) :
    ∃ e : ℕ → CostaSmallParameter (costaUniformSequenceCutoff hHM),
      ∃ u : ∀ n, CostaUniformSequenceSource hHM α (e n),
        (∀ n, ‖u n‖ = 1) ∧
        Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun n => costaUniformIntrinsicArticleResidual hHM α hα
          (e n) (u n)) atTop (𝓝 0) := by
  exact costa_exists_unit_sequence_of_no_uniform_article_estimate hHM α hα
    (fun e u => costaUniformIntrinsicArticleResidual hHM α hα e u)
    (costaUniformIntrinsicArticleResidual_zero hHM α hα)
    (costaUniformIntrinsicArticleResidual_smul hHM α hα)
    (costaUniformIntrinsicArticleResidual_nonneg hHM α hα) hno

/-- The intrinsic failed-estimate residual forces the true continuous Robin
boundary residual to vanish, using the physical Z term directly. -/
theorem costaWeightedRobinContinuousOperator_tendsto_zero_of_intrinsic_residual
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hα : α ≤ 1)
    (e : ℕ → CostaSmallParameter (costaUniformSequenceCutoff hHM))
    (u : ∀ n, CostaUniformSequenceSource hHM α (e n))
    (hR : Tendsto
      (fun n => costaUniformIntrinsicArticleResidual hHM α hα (e n) (u n))
      atTop (𝓝 0)) :
    Tendsto (fun n => ‖costaWeightedSourceBoundaryRobinContinuousOperator hHM
      (e n : ℝ) (e n).property.1
      (((costaUniformSequenceParameter_lt_boundaryRadius hHM (e n)).trans_le
        (costaWeightedHoleBoundaryRadius_le_Robin hHM)).trans_le
          (costaWeightedRobinOperatorRadius_le hHM)) α (u n).val‖)
      atTop (𝓝 0) := by
  let hεop : ∀ n, (e n : ℝ) < costaWeightedRobinOperatorRadius hHM := fun n =>
    (costaUniformSequenceParameter_lt_boundaryRadius hHM (e n)).trans_le
      (costaWeightedHoleBoundaryRadius_le_Robin hHM)
  have hZle (n : ℕ) :
      costaActualGTArticleRobinZData hHM (e n : ℝ) (e n).property.1
        (hεop n) α hα (u n).val ≤
        costaUniformIntrinsicArticleResidual hHM α hα (e n) (u n) := by
    dsimp [costaUniformIntrinsicArticleResidual, hεop]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hZ : Tendsto
      (fun n => costaActualGTArticleRobinZData hHM (e n : ℝ)
        (e n).property.1 (hεop n) α hα (u n).val) atTop (𝓝 0) := by
    apply squeeze_zero (fun n =>
      costaActualGTArticleRobinZData_nonneg hHM (e n : ℝ)
        (e n).property.1 (hεop n) α hα (u n).val) hZle
    exact hR
  simpa [hεop] using
    (costaWeightedRobinContinuousOperator_tendsto_zero_of_actual_Z
      hHM (fun n => (e n : ℝ)) (fun n => (e n).property.1) hεop α hα
      (fun n => (u n).val) hZ)


end SteklovLean.Costa
