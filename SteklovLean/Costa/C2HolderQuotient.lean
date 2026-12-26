module

public import SteklovLean.Costa.C2HolderClass
public import SteklovLean.Costa.FlowHeightCutoff
public import SteklovLean.Costa.FlowHeightFlatFirstJet

@[expose] public section

/-!
# Regularity of the cutoff difference quotients in the flat chart

If the second derivative of `u` is Hölder near `x`, then the difference
quotients of `u`, read in the flat chart at `x` and multiplied by the vertical
cutoff, have Hölder second derivatives on the closed half-square.
-/

noncomputable section
namespace SteklovLean.Costa
open Set Metric Filter
open scoped NNReal ContDiff Topology

theorem outerSquare_convex : Convex ℝ costaGTOuterHalfSquare :=
  (convex_Icc _ _).prod (convex_Icc _ _)

theorem costaHeightFlatChart_contDiff (p : ℂ) (r : ℝ) :
    ContDiff ℝ ∞ (costaHeightFlatChart p r) :=
  contDiff_const.add (costaHeightFlatLinear r).contDiff

/-- The flat chart preserves the class. -/
theorem C2Holder.flat {α : ℝ≥0} (ha : (α:ℝ) ≤ 1) {f : ℂ → ℝ} {S : Set ℂ} (h : C2Holder α f S)
    (p : ℂ) (r : ℝ) (hm : MapsTo (costaHeightFlatChart p r) costaGTOuterHalfSquare S) :
    C2Holder α (f ∘ costaHeightFlatChart p r) costaGTOuterHalfSquare :=
  h.comp hm (fun _ _ => (costaHeightFlatChart_contDiff p r).contDiffAt.of_le (by simp))
    outerSquare_compact outerSquare_convex outerSquare_diam ha

/-- The vertical cutoff preserves the class. -/
theorem C2Holder.cutoff {α : ℝ≥0} (ha : (α:ℝ) ≤ 1) {w : CostaGTPlane → ℝ}
    (h : C2Holder α w costaGTOuterHalfSquare) :
    C2Holder α (fun z => costaHeightCutoff z * w z) costaGTOuterHalfSquare :=
  (C2Holder.of_contDiffAt outerSquare_compact outerSquare_convex outerSquare_diam ha
    (fun _ _ => costaHeightCutoff_smooth.contDiffAt.of_le (by simp))).mul h
    outerSquare_compact outerSquare_convex outerSquare_diam ha

/-- All short difference quotients in small flat charts are in the class. -/
theorem C2Germ.flat_quotient {α : ℝ≥0} (ha : (α:ℝ) ≤ 1) {u : ℂ → ℝ} {x : ℂ}
    (h : C2Germ α u x) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r ≤ R → ∀ a : ℂ, ‖a‖ ≤ R → ∀ c : ℝ,
      C2Holder α ((c • ((fun y => u (y+a)) - u)) ∘
        costaHeightFlatChart (costaHeightFlatOrigin x r) r) costaGTOuterHalfSquare := by
  obtain ⟨ρ,hρ,hu⟩ := h
  refine ⟨min (ρ/2) (1/2),by positivity,fun r hr hrR a haR c => ?_⟩
  have h1 : r ≤ ρ/2 := hrR.trans (min_le_left _ _)
  have h2 : ‖a‖ ≤ ρ/2 := haR.trans (min_le_left _ _)
  have h3 : C2Holder α (c • ((fun y => u (y+a)) - u)) (closedBall x r) := by
    refine hu.quotient c a (closedBall_subset_closedBall (by linarith)) (fun y hy => ?_)
      (isCompact_closedBall _ _) (convex_closedBall _ _)
      (closedBall_diam_le_one (hrR.trans (min_le_right _ _))) ha
    rw [mem_closedBall] at hy ⊢
    refine (dist_triangle _ y _).trans ?_
    rw [dist_eq_norm (y+a),add_sub_cancel_left]
    linarith
  exact h3.flat ha _ r (fun z hz => costaHeightFlatOrigin_ball x r hr z hz)

end SteklovLean.Costa
