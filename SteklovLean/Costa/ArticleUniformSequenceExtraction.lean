module

public import SteklovLean.Costa.EquivariantWeightedHoleSpaces
public import SteklovLean.Costa.UniformSequenceExtraction
public import SteklovLean.Costa.WeightedSourceArticleNorm

@[expose] public section

/-! A Costa-source instance of the abstract contradiction-sequence lemma.
The Robin target is the actual verified finite-chart scaled Holder target. -/

noncomputable section

namespace SteklovLean.Costa

open Filter Topology
open scoped NNReal
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

attribute [local instance] weightedRobinSourceNormedAddCommGroup
  weightedRobinSourceNormedSpace weightedHoleTargetNormedAddCommGroup
  weightedHoleTargetNormedSpace

/-- The contradiction scales stay below both the weighted Jacobi/Robin radius
and the geometric Costa scale required by the rescaled-source compactness. -/
abbrev costaUniformSequenceCutoff (hHM : HoffmanMeeks1985CostaEmbeddedness) : ℝ :=
  min (costaWeightedHoleBoundaryRadius hHM / 2) (costaArticleScaleRadius hHM / 2)

lemma costaUniformSequenceParameter_lt_boundaryRadius
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (e : CostaSmallParameter (costaUniformSequenceCutoff hHM)) :
    (e : ℝ) < costaWeightedHoleBoundaryRadius hHM := by
  have hcut : costaUniformSequenceCutoff hHM ≤ costaWeightedHoleBoundaryRadius hHM / 2 :=
    min_le_left _ _
  have hhalf : costaWeightedHoleBoundaryRadius hHM / 2 <
      costaWeightedHoleBoundaryRadius hHM := by
    linarith [costaWeightedHoleBoundaryRadius_pos hHM]
  exact (e.property.2.trans_le hcut).trans hhalf

lemma costaUniformSequenceParameter_lt_articleScaleRadius
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (e : CostaSmallParameter (costaUniformSequenceCutoff hHM)) :
    (e : ℝ) < costaArticleScaleRadius hHM := by
  have hcut : costaUniformSequenceCutoff hHM ≤ costaArticleScaleRadius hHM / 2 :=
    min_le_right _ _
  have hhalf : costaArticleScaleRadius hHM / 2 < costaArticleScaleRadius hHM := by
    linarith [costaArticleScaleRadius_pos hHM]
  exact (e.property.2.trans_le hcut).trans hhalf

lemma costaUniformSequenceCutoff_le_sourceValueRadius
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    costaUniformSequenceCutoff hHM ≤ costaWeightedSourceValueHolderRadius hHM := by
  calc
    costaUniformSequenceCutoff hHM ≤ costaWeightedHoleBoundaryRadius hHM / 2 :=
      min_le_left _ _
    _ ≤ costaWeightedHoleBoundaryRadius hHM := by
      linarith [costaWeightedHoleBoundaryRadius_pos hHM]
    _ ≤ costaWeightedSourceValueHolderRadius hHM :=
      costaWeightedHoleBoundaryRadius_le_value hHM

/-- Exact equivariant source carrier at a scale in the Costa contradiction
range. -/
abbrev CostaUniformSequenceSource (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (e : CostaSmallParameter (costaUniformSequenceCutoff hHM)) :=
  ↥(costaPhysicalHoleArticleWeightedSource hHM e.val e.property.1 α)


/-- Failure of a uniform estimate in the actual article source norm and the
actual Jacobi/verified-Robin target norms yields a normalized Costa source
sequence with vanishing residual. The returned normalization is the Banach
graph norm; the existing factor-four comparison relates it to the article
source norm. -/
theorem costa_exists_unit_sequence_of_no_uniform_article_estimate
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (_hα : α ≤ 1)
    (F : ∀ e : CostaSmallParameter (costaUniformSequenceCutoff hHM),
      CostaUniformSequenceSource hHM α e → ℝ)
    (hFzero : ∀ e, F e 0 = 0)
    (hFsmul : ∀ e c u, F e (c • u) = |c| * F e u)
    (hFnonneg : ∀ e u, 0 ≤ F e u)
    (hno : ¬ ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ e : CostaSmallParameter (costaUniformSequenceCutoff hHM),
        (e : ℝ) < δ → ∀ u : CostaUniformSequenceSource hHM α e,
          costaPhysicalHoleWeightedArticleSize hHM e.val e.property.1 α u.val ≤
            C * F e u) :
    ∃ e : ℕ → CostaSmallParameter (costaUniformSequenceCutoff hHM),
      ∃ u : ∀ n, CostaUniformSequenceSource hHM α (e n),
        (∀ n, ‖u n‖ = 1) ∧
        Tendsto (fun n => ((e n : ℝ))) atTop (𝓝 0) ∧
        Tendsto (fun n => F (e n) (u n))
          atTop (𝓝 0) := by
  let ρ := costaUniformSequenceCutoff hHM
  have hρ : 0 < ρ := by
    dsimp [ρ, costaUniformSequenceCutoff]
    apply lt_min
    · exact half_pos (costaWeightedHoleBoundaryRadius_pos hHM)
    · exact half_pos (costaArticleScaleRadius_pos hHM)
  have hnoGraph : ¬ ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ e : CostaSmallParameter ρ, (e : ℝ) < δ →
        ∀ u : CostaUniformSequenceSource hHM α e,
        ‖u‖ ≤ C * F e u := by
    intro hbound
    obtain ⟨δ, C, hδ, hC, hbound⟩ := hbound
    apply hno
    refine ⟨δ, 4 * C, hδ, by positivity, ?_⟩
    intro e he u
    have harticle := costaPhysicalHoleWeightedArticleSize_comparison
      hHM e.val e.property.1 α u.val
    have hgraph : ‖u.val‖ ≤ C * F e u := by
      simpa using hbound e he u
    calc
      costaPhysicalHoleWeightedArticleSize hHM e.val e.property.1 α u.val ≤
          4 * ‖u.val‖ := harticle.2
      _ ≤ 4 * (C * F e u) :=
        mul_le_mul_of_nonneg_left hgraph (by norm_num)
      _ = (4 * C) * F e u := by ring
  rcases exists_unit_sequence_residual_tendsto_zero_of_no_uniform_estimate
      (CostaUniformSequenceSource hHM α) hρ
      (fun _ u => ‖u‖) (fun _ => 0) (fun _ c u => c • u)
      F
      (fun _ _ => norm_nonneg _) (fun _ => norm_zero)
      (fun _ _ h => norm_eq_zero.mp h) (fun _ c u => norm_smul c u)
      hFzero hFsmul hFnonneg hnoGraph with
    ⟨e, u, hu, he, hres⟩
  exact ⟨e, u, hu, he, hres⟩

end SteklovLean.Costa
