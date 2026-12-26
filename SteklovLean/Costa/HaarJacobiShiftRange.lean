module

public import SteklovLean.Costa.HaarJacobiBounds

@[expose] public section

/-! Actual shifted Jacobi closed range and inverse on that range. No
surjectivity onto all Haar L2, or resolvent, is assumed or asserted. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped Topology NNReal

instance costaHaarJacobiGraphComplete : CompleteSpace costaHaarJacobiClosedRealization.graph :=
  costaHaarJacobiClosedRealization_isClosed.completeSpace_coe

def costaHaarJacobiShiftGraphMap (s : ℝ) :
    costaHaarJacobiClosedRealization.graph →L[ℝ] CostaTorusHaarL2 :=
  (s • ContinuousLinearMap.fst ℝ CostaTorusHaarL2 CostaTorusHaarL2 -
    ContinuousLinearMap.snd ℝ CostaTorusHaarL2 CostaTorusHaarL2).comp
      costaHaarJacobiClosedRealization.graph.subtypeL


def costaHaarJacobiShiftGraphBound (s : ℝ) : ℝ :=
  max (s - costaCompactifiedPotentialSup)⁻¹ (|s| * (s - costaCompactifiedPotentialSup)⁻¹ + 1)

lemma costaHaarJacobiShiftGraphMap_norm_bound (s : ℝ) (hs : costaCompactifiedPotentialSup < s)
    (p : costaHaarJacobiClosedRealization.graph) :
    ‖p‖ ≤ costaHaarJacobiShiftGraphBound s * ‖costaHaarJacobiShiftGraphMap s p‖ := by
  obtain ⟨u, hu⟩ := (costaHaarJacobiClosedRealization.mem_graph_iff').mp p.property
  have hM : costaHaarJacobiShiftGraphMap s p =
      s • (u : CostaTorusHaarL2) - costaHaarJacobiClosedRealization u := by
    change s • p.val.1 - p.val.2 = _
    rw [← hu]
  have hN : ‖p‖ = max ‖(u : CostaTorusHaarL2)‖ ‖costaHaarJacobiClosedRealization u‖ := by
    change ‖p.val‖ = _
    rw [← hu, Prod.norm_def]
  have hδ := sub_pos.mpr hs
  have hU : ‖(u : CostaTorusHaarL2)‖ ≤ (s - costaCompactifiedPotentialSup)⁻¹ *
      ‖s • (u : CostaTorusHaarL2) - costaHaarJacobiClosedRealization u‖ := by
    have h := costaHaarJacobiClosedRealization_shift_norm_bound s u
    have hh : ‖(u : CostaTorusHaarL2)‖ ≤
        ‖s • (u : CostaTorusHaarL2) - costaHaarJacobiClosedRealization u‖ /
          (s - costaCompactifiedPotentialSup) := (le_div_iff₀ hδ).mpr (by nlinarith)
    simpa only [div_eq_mul_inv, mul_comm] using hh
  have hT : ‖costaHaarJacobiClosedRealization u‖ ≤
      (|s| * (s - costaCompactifiedPotentialSup)⁻¹ + 1) *
        ‖s • (u : CostaTorusHaarL2) - costaHaarJacobiClosedRealization u‖ := by
    calc
      _ = ‖s • (u : CostaTorusHaarL2) -
          (s • (u : CostaTorusHaarL2) - costaHaarJacobiClosedRealization u)‖ := by
        congr 1
        module
      _ ≤ ‖s • (u : CostaTorusHaarL2)‖ +
          ‖s • (u : CostaTorusHaarL2) - costaHaarJacobiClosedRealization u‖ := norm_sub_le _ _
      _ = |s| * ‖(u : CostaTorusHaarL2)‖ +
          ‖s • (u : CostaTorusHaarL2) - costaHaarJacobiClosedRealization u‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hU (abs_nonneg s)]
  rw [hN, hM, costaHaarJacobiShiftGraphBound, max_mul_of_nonneg _ _ (norm_nonneg _)]
  exact max_le_max hU hT

lemma costaHaarJacobiShiftGraphMap_antilipschitz (s : ℝ) (hs : costaCompactifiedPotentialSup < s) :
    ∃ K : ℝ≥0, AntilipschitzWith K (costaHaarJacobiShiftGraphMap s) := by
  have hK : 0 ≤ costaHaarJacobiShiftGraphBound s :=
    le_trans (inv_nonneg.mpr (sub_nonneg.mpr hs.le)) (le_max_left _ _)
  exact ⟨⟨costaHaarJacobiShiftGraphBound s, hK⟩,
    (costaHaarJacobiShiftGraphMap s).antilipschitz_of_bound
      (fun p ↦ costaHaarJacobiShiftGraphMap_norm_bound s hs p)⟩

lemma costaHaarJacobiShiftGraphMap_injective (s : ℝ) (hs : costaCompactifiedPotentialSup < s) :
    Function.Injective (costaHaarJacobiShiftGraphMap s) := by
  obtain ⟨_, h⟩ := costaHaarJacobiShiftGraphMap_antilipschitz s hs
  exact h.injective


end SteklovLean.Costa
