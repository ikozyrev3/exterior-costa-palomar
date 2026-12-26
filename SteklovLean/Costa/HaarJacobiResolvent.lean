module

public import SteklovLean.Costa.HaarJacobiShiftRange
public import SteklovLean.Costa.HaarLaplacianResolvent
public import SteklovLean.Costa.HaarPotentialMultiplication

@[expose] public section

/-! Full positive shifted solvability for the actual closed Costa Jacobi
operator, obtained from the actual flat resolvent and bounded potential. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped Topology

lemma costaHaarLaplacianResolvent_potential_norm_lt_one (s : ℝ)
    (hs : costaCompactifiedPotentialSup < s) :
    ‖(costaHaarLaplacianResolvent s (lt_of_le_of_lt costaCompactifiedPotentialSup_nonneg hs)).comp
      costaHaarPotentialMultiplication‖ < 1 := by
  have hs0 : 0 < s := lt_of_le_of_lt costaCompactifiedPotentialSup_nonneg hs
  have hB : ‖(costaHaarLaplacianResolvent s hs0).comp costaHaarPotentialMultiplication‖ ≤
      s⁻¹ * costaCompactifiedPotentialSup := by
    calc
      _ ≤ ‖costaHaarLaplacianResolvent s hs0‖ * ‖costaHaarPotentialMultiplication‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ _ := mul_le_mul (costaHaarLaplacianResolvent_opNorm_bound s hs0)
        costaHaarPotentialMultiplication_opNorm_bound (norm_nonneg _) (inv_nonneg.mpr hs0.le)
  have hlt : costaCompactifiedPotentialSup / s < 1 := (div_lt_one hs0).mpr hs
  exact hB.trans_lt (by simpa only [div_eq_mul_inv, mul_comm] using hlt)

lemma costaHaarJacobiClosedRealization_shift_solvable (s : ℝ)
    (hs : costaCompactifiedPotentialSup < s) (f : CostaTorusHaarL2) :
    ∃ u : costaHaarJacobiClosedRealization.domain,
      s • (u : CostaTorusHaarL2) - costaHaarJacobiClosedRealization u = f := by
  have hs0 : 0 < s := lt_of_le_of_lt costaCompactifiedPotentialSup_nonneg hs
  let R := costaHaarLaplacianResolvent s hs0
  let V := costaHaarPotentialMultiplication
  have hunit : IsUnit (1 - R.comp V) :=
    isUnit_one_sub_of_norm_lt_one (costaHaarLaplacianResolvent_potential_norm_lt_one s hs)
  obtain ⟨u, hu⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).surjective (R f)
  have hu' : u - R (V u) = R f := hu
  have hre : R (f + V u) = u := by
    rw [map_add]
    exact (sub_eq_iff_eq_add.mp hu').symm
  obtain ⟨v, hv, hL⟩ := costaHaarLaplacianResolvent_solves s hs0 (f + V u)
  have hvu : (v : CostaTorusHaarL2) = u := hv.trans hre
  have hg := (costaHaarJacobiClosed_graph_add_potential_iff
    (v : CostaTorusHaarL2) (costaHaarLaplacianClosedRealization v)).mpr
      (costaHaarLaplacianClosedRealization.mem_graph v)
  obtain ⟨w, hw⟩ := (costaHaarJacobiClosedRealization.mem_graph_iff').mp hg
  refine ⟨w, ?_⟩
  have hwv := congrArg Prod.fst hw
  have hJw := congrArg Prod.snd hw
  change (w : CostaTorusHaarL2) = (v : CostaTorusHaarL2) at hwv
  change costaHaarJacobiClosedRealization w =
    costaHaarLaplacianClosedRealization v + V (v : CostaTorusHaarL2) at hJw
  rw [hwv, hJw, sub_add_eq_sub_sub, hL, hvu, add_sub_cancel_right]

lemma costaHaarJacobiShiftGraphMap_surjective (s : ℝ) (hs : costaCompactifiedPotentialSup < s) :
    Function.Surjective (costaHaarJacobiShiftGraphMap s) := by
  intro f
  obtain ⟨u, hu⟩ := costaHaarJacobiClosedRealization_shift_solvable s hs f
  exact ⟨⟨((u : CostaTorusHaarL2), costaHaarJacobiClosedRealization u),
    costaHaarJacobiClosedRealization.mem_graph u⟩, hu⟩


def costaHaarJacobiShiftGraphEquiv (s : ℝ) (hs : costaCompactifiedPotentialSup < s) :
    costaHaarJacobiClosedRealization.graph ≃L[ℝ] CostaTorusHaarL2 :=
  ContinuousLinearEquiv.ofBijective (costaHaarJacobiShiftGraphMap s)
    (LinearMap.ker_eq_bot.mpr (costaHaarJacobiShiftGraphMap_injective s hs))
    (LinearMap.range_eq_top.mpr (costaHaarJacobiShiftGraphMap_surjective s hs))

def costaHaarJacobiResolvent (s : ℝ) (hs : costaCompactifiedPotentialSup < s) :
    CostaTorusHaarL2 →L[ℝ] CostaTorusHaarL2 :=
  (ContinuousLinearMap.fst ℝ CostaTorusHaarL2 CostaTorusHaarL2).comp
    (costaHaarJacobiClosedRealization.graph.subtypeL.comp
      (costaHaarJacobiShiftGraphEquiv s hs).symm.toContinuousLinearMap)

lemma costaHaarJacobiResolvent_solves (s : ℝ) (hs : costaCompactifiedPotentialSup < s)
    (f : CostaTorusHaarL2) :
    ∃ u : costaHaarJacobiClosedRealization.domain,
      (u : CostaTorusHaarL2) = costaHaarJacobiResolvent s hs f ∧
        s • (u : CostaTorusHaarL2) - costaHaarJacobiClosedRealization u = f := by
  let p := (costaHaarJacobiShiftGraphEquiv s hs).symm f
  obtain ⟨u, hu⟩ := (costaHaarJacobiClosedRealization.mem_graph_iff').mp p.property
  have hp : costaHaarJacobiShiftGraphMap s p = f :=
    (costaHaarJacobiShiftGraphEquiv s hs).apply_symm_apply f
  refine ⟨u, ?_, ?_⟩
  · change (u : CostaTorusHaarL2) = p.val.1
    exact congrArg Prod.fst hu
  · change s • p.val.1 - p.val.2 = f at hp
    rw [← hu] at hp
    exact hp

lemma costaHaarJacobiResolvent_graphMap (s : ℝ) (hs : costaCompactifiedPotentialSup < s)
    (p : costaHaarJacobiClosedRealization.graph) :
    costaHaarJacobiResolvent s hs (costaHaarJacobiShiftGraphMap s p) = p.val.1 := by
  change ((costaHaarJacobiShiftGraphEquiv s hs).symm
    (costaHaarJacobiShiftGraphMap s p)).val.1 = _
  have he : costaHaarJacobiShiftGraphMap s p = costaHaarJacobiShiftGraphEquiv s hs p := rfl
  rw [he, ContinuousLinearEquiv.symm_apply_apply]

lemma costaHaarJacobiResolvent_norm_bound (s : ℝ) (hs : costaCompactifiedPotentialSup < s)
    (f : CostaTorusHaarL2) :
    ‖costaHaarJacobiResolvent s hs f‖ ≤ (s - costaCompactifiedPotentialSup)⁻¹ * ‖f‖ := by
  obtain ⟨u, hu, hsol⟩ := costaHaarJacobiResolvent_solves s hs f
  have h := costaHaarJacobiClosedRealization_shift_norm_bound s u
  rw [hsol, hu] at h
  have hh : ‖costaHaarJacobiResolvent s hs f‖ ≤ ‖f‖ / (s - costaCompactifiedPotentialSup) :=
    (le_div_iff₀ (sub_pos.mpr hs)).mpr (by nlinarith)
  simpa only [div_eq_mul_inv, mul_comm] using hh


lemma costaHaarJacobiResolvent_projection (s : ℝ) (hs : costaCompactifiedPotentialSup < s)
    (f : CostaTorusHaarL2) :
    costaHaarJacobiResolvent s hs (costaHaarL2OrthogonalProjection f) =
      costaHaarL2OrthogonalProjection (costaHaarJacobiResolvent s hs f) := by
  let p := (costaHaarJacobiShiftGraphEquiv s hs).symm f
  let q : costaHaarJacobiClosedRealization.graph :=
    ⟨(costaHaarL2OrthogonalProjection p.val.1, costaHaarL2OrthogonalProjection p.val.2),
      costaHaarJacobiClosedRealization_graph_projection_invariant p.property⟩
  have hp : costaHaarJacobiShiftGraphMap s p = f :=
    (costaHaarJacobiShiftGraphEquiv s hs).apply_symm_apply f
  have hq : costaHaarJacobiShiftGraphMap s q = costaHaarL2OrthogonalProjection f := by
    change s • costaHaarL2OrthogonalProjection p.val.1 - costaHaarL2OrthogonalProjection p.val.2 = _
    rw [← map_smul, ← map_sub, ← hp]
    rfl
  rw [← hq, costaHaarJacobiResolvent_graphMap]
  rfl

end SteklovLean.Costa
