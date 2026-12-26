module

public import SteklovLean.Costa.FlowHeightFlatFirstJet
public import SteklovLean.Costa.FlowHeightWeightedFirstJet

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1200000

theorem costaArticle_flat_quotient_first_jet (H : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (x : costaPhysicalHoleInteriorLift ε) :
    ∃ R M L : ℝ, 0 < R ∧ 0 < M ∧ 0 ≤ L ∧
      ∀ r : ℝ, 0 < r → r ≤ R → ∀ a : ℂ, ∀ h : ℝ, ‖a‖ ≤ R → ‖a‖ = |h| → h ≠ 0 →
        let φ := costaHeightFlatChart (costaHeightFlatOrigin x.val r) r
        let w := h⁻¹ • ((fun y => costaTimeReading H ε hε α u (y+a)) -
          costaTimeReading H ε hε α u)
        let A := costaHeightFlatLinear r
        (∀ z ∈ costaGTOuterHalfSquare, ‖(w ∘ φ) z‖ ≤ M ∧
          ‖fderiv ℝ (w ∘ φ) z‖ ≤ M * ‖A‖) ∧
        (∀ y ∈ costaGTOuterHalfSquare, ∀ z ∈ costaGTOuterHalfSquare,
          dist ((w ∘ φ) y) ((w ∘ φ) z) ≤ M * ‖A‖ * dist y z) ∧
        ∀ y ∈ costaGTOuterHalfSquare, ∀ z ∈ costaGTOuterHalfSquare,
          dist (fderiv ℝ (w ∘ φ) y) (fderiv ℝ (w ∘ φ) z) ≤
            (L * ‖A‖ ^ (α:ℝ) * ‖A‖) * dist y z ^ (α:ℝ) := by
  obtain ⟨S,M,L,hS,hM,hL,h⟩ := costaArticle_height_quotient_value_lipschitz H ε hε α u x
  have hi := (costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds x.property
  obtain ⟨T,hT,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hi
  let R := min S (T/2)
  refine ⟨R,M,L,by dsimp [R]; positivity,hM,hL,?_⟩
  intro r hr hrR a k ha hk hn φ w A
  have hRS : R ≤ S := min_le_left _ _
  have hRT : R ≤ T/2 := min_le_right _ _
  have hw := h a k (ha.trans hRS) hk hn
  have hmem (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) :
      φ z ∈ closedBall x.val R :=
    closedBall_subset_closedBall hrR (costaHeightFlatOrigin_ball x.val r hr z hz)
  have hd (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) :
      DifferentiableAt ℝ w (φ z) := by
    have h1 : φ z ∈ costaPhysicalHoleInteriorLift ε :=
      hsub (mem_closedBall.mpr (le_trans (mem_closedBall.mp (hmem z hz)) (by linarith)))
    have h2 : φ z+a ∈ costaPhysicalHoleInteriorLift ε := by
      apply hsub
      apply mem_closedBall.mpr
      apply (dist_triangle _ (φ z) _).trans
      rw [dist_eq_norm,add_sub_cancel_left]
      have hz' := mem_closedBall.mp (hmem z hz)
      linarith
    have hf := costaPhysicalHoleWeightedSource_contDiffOn H ε hε α u
    have hf1 := (hf.contDiffAt ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds h1)).differentiableAt (by norm_num)
    have hf2 := (hf.contDiffAt ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds h2)).differentiableAt (by norm_num)
    exact ((hf2.comp (φ z) (differentiableAt_id.add (differentiableAt_const a))).sub hf1).const_smul _
  have hg := costaHeightFlatChart_gradient_control (costaHeightFlatOrigin x.val r) r w
    costaGTOuterHalfSquare M L α hL α.coe_nonneg hd
    (fun z hz => (hw.1 (φ z) (closedBall_subset_closedBall hRS (hmem z hz))).2)
    (fun y hy z hz => hw.2.2 (φ y) (closedBall_subset_closedBall hRS (hmem y hy))
      (φ z) (closedBall_subset_closedBall hRS (hmem z hz)))
  refine ⟨?_,?_,hg.2⟩
  · intro z hz
    exact ⟨(hw.1 (φ z) (closedBall_subset_closedBall hRS (hmem z hz))).1,hg.1 z hz⟩
  · intro y hy z hz
    have hv := hw.2.1 (φ y) (closedBall_subset_closedBall hRS (hmem y hy))
      (φ z) (closedBall_subset_closedBall hRS (hmem z hz))
    have ht := costaHeightFlatChart_dist (costaHeightFlatOrigin x.val r) r y z
    exact hv.trans (by nlinarith [mul_le_mul_of_nonneg_left ht hM.le])

end SteklovLean.Costa
