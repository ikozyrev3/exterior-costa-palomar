module

public import SteklovLean.Costa.FlowHeightWeightedGradient

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1200000

theorem costaArticle_height_quotient_first_jet (H : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (x : costaPhysicalHoleInteriorLift ε) :
    ∃ r M L : ℝ, 0 < r ∧ 0 < M ∧ 0 ≤ L ∧
      ∀ a : ℂ, ∀ h : ℝ, ‖a‖ ≤ r → ‖a‖ = |h| → h ≠ 0 →
        let w := h⁻¹ • ((fun y => costaTimeReading H ε hε α u (y+a)) -
          costaTimeReading H ε hε α u)
        (∀ y ∈ closedBall x.val r, ‖w y‖ ≤ M ∧ ‖fderiv ℝ w y‖ ≤ M) ∧
        ∀ y ∈ closedBall x.val r, ∀ z ∈ closedBall x.val r,
          dist (fderiv ℝ w y) (fderiv ℝ w z) ≤ L * dist y z ^ (α:ℝ) := by
  let f := costaTimeReading H ε hε α u
  have hi := (costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds x.property
  have hu := (costaPhysicalHoleWeightedSource_contDiffOn H ε hε α u).contDiffAt hi
  have hc := (hu.fderiv_right (m := 1) (by norm_num)).continuousAt.norm
  have hb := hc.eventually (gt_mem_nhds
    (show ‖fderiv ℝ f x.val‖ < ‖fderiv ℝ f x.val‖+1 by linarith))
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hi hb)
  obtain ⟨s,M,L,hs,hM,hL,hgrad⟩ := costaArticle_height_quotient_gradient H ε hε α u x
  let r := min s (R/2)
  let N := max M (‖fderiv ℝ f x.val‖+1)
  refine ⟨r,N,L,by dsimp [r]; positivity,by dsimp [N]; positivity,hL,?_⟩
  intro a h ha hh hn w
  have hrs : r ≤ s := min_le_left _ _
  have hrR : r ≤ R/2 := min_le_right _ _
  have hw := hgrad a h (ha.trans hrs) hh hn
  have hsmall : closedBall x.val r ⊆ closedBall x.val s := closedBall_subset_closedBall hrs
  constructor
  · intro y hy
    have hmem (b : ℂ) (hb : b ∈ closedBall (0:ℂ) r) : y+b ∈ closedBall x.val R := by
      rw [mem_closedBall] at hy hb ⊢
      rw [dist_zero_right] at hb
      apply (dist_triangle _ y _).trans
      rw [dist_eq_norm,add_sub_cancel_left]
      linarith
    have hd (b : ℂ) (hb : b ∈ closedBall (0:ℂ) r) : DifferentiableAt ℝ f (y+b) :=
      ((costaPhysicalHoleWeightedSource_contDiffOn H ε hε α u).contDiffAt
        ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds (hsub (hmem b hb)).1)).differentiableAt (by norm_num)
    have hbound (b : ℂ) (hb : b ∈ closedBall (0:ℂ) r) : ‖fderiv ℝ f (y+b)‖ ≤ N :=
      (le_of_lt (hsub (hmem b hb)).2).trans (le_max_right _ _)
    exact ⟨costaHeightQuotient_value_bound f y r N (by dsimp [r]; positivity)
      hd hbound a h ha hh hn, (hw.1 y (hsmall hy)).trans (le_max_left _ _)⟩
  · intro y hy z hz
    exact hw.2 y (hsmall hy) z (hsmall hz)

theorem costaArticle_height_quotient_value_lipschitz (H : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (x : costaPhysicalHoleInteriorLift ε) :
    ∃ r M L : ℝ, 0 < r ∧ 0 < M ∧ 0 ≤ L ∧
      ∀ a : ℂ, ∀ h : ℝ, ‖a‖ ≤ r → ‖a‖ = |h| → h ≠ 0 →
        let w := h⁻¹ • ((fun y => costaTimeReading H ε hε α u (y+a)) -
          costaTimeReading H ε hε α u)
        (∀ y ∈ closedBall x.val r, ‖w y‖ ≤ M ∧ ‖fderiv ℝ w y‖ ≤ M) ∧
        (∀ y ∈ closedBall x.val r, ∀ z ∈ closedBall x.val r,
          dist (w y) (w z) ≤ M * dist y z) ∧
        ∀ y ∈ closedBall x.val r, ∀ z ∈ closedBall x.val r,
          dist (fderiv ℝ w y) (fderiv ℝ w z) ≤ L * dist y z ^ (α:ℝ) := by
  obtain ⟨r,M,L,hr,hM,hL,h⟩ := costaArticle_height_quotient_first_jet H ε hε α u x
  have hi := (costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds x.property
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hi
  let t := min r (R/2)
  refine ⟨t,M,L,by dsimp [t]; positivity,hM,hL,?_⟩
  intro a k ha hk hn w
  have htr : t ≤ r := min_le_left _ _
  have htR : t ≤ R/2 := min_le_right _ _
  have hball : closedBall x.val t ⊆ closedBall x.val r := closedBall_subset_closedBall htr
  have hw := h a k (ha.trans htr) hk hn
  have hdiff (y : ℂ) (hy : y ∈ closedBall x.val t) : DifferentiableAt ℝ w y := by
    have hmem : y+a ∈ closedBall x.val R := by
      rw [mem_closedBall] at hy ⊢
      apply (dist_triangle _ y _).trans
      rw [dist_eq_norm,add_sub_cancel_left]
      linarith
    have hy' : y ∈ costaPhysicalHoleInteriorLift ε :=
      hsub (mem_closedBall.mpr (le_trans (mem_closedBall.mp hy) (by linarith)))
    have ha' : y+a ∈ costaPhysicalHoleInteriorLift ε := hsub hmem
    have hf := costaPhysicalHoleWeightedSource_contDiffOn H ε hε α u
    have h1 := ((hf.contDiffAt ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hy')).differentiableAt (by norm_num))
    have h2 := ((hf.contDiffAt ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds ha')).differentiableAt (by norm_num))
    exact ((h2.comp y (differentiableAt_id.add (differentiableAt_const a))).sub h1).const_smul _
  refine ⟨fun y hy => hw.1 y (hball hy),?_,fun y hy z hz => hw.2 y (hball hy) z (hball hz)⟩
  intro y hy z hz
  have hh' := (convex_closedBall x.val t).norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun v hv => (hw.1 v (hball hv)).2) hz hy
  simpa [dist_eq_norm] using hh'

end SteklovLean.Costa
