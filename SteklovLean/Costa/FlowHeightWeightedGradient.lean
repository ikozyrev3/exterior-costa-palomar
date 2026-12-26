module

public import SteklovLean.Costa.FlowHeightGradient

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1200000

theorem costaArticle_height_quotient_gradient (H : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (x : costaPhysicalHoleInteriorLift ε) :
    ∃ r M L : ℝ, 0 < r ∧ 0 < M ∧ 0 ≤ L ∧
      ∀ a : ℂ, ∀ h : ℝ, ‖a‖ ≤ r → ‖a‖ = |h| → h ≠ 0 →
        let w := h⁻¹ • ((fun y => costaTimeReading H ε hε α u (y+a)) -
          costaTimeReading H ε hε α u)
        (∀ y ∈ closedBall x.val r, ‖fderiv ℝ w y‖ ≤ M) ∧
        ∀ y ∈ closedBall x.val r, ∀ z ∈ closedBall x.val r,
          dist (fderiv ℝ w y) (fderiv ℝ w z) ≤ L * dist y z ^ (α:ℝ) := by
  let f := costaTimeReading H ε hε α u
  let π₀ := costaPhysicalHoleInteriorReading ε
  let weight := costaPhysicalHoleWeight H ε (π₀ x)
  have hw : 0 < weight := costaPhysicalHoleWeight_pos H ε hε _
  have hi := (costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds x.property
  have hu := (costaPhysicalHoleWeightedSource_contDiffOn H ε hε α u).contDiffAt hi
  have hc := ((hu.fderiv_right (m := 1) (by norm_num)).fderiv_right
    (m := 0) (by norm_num)).continuousAt.norm
  have hb := hc.eventually (gt_mem_nhds
    (show ‖fderiv ℝ (fderiv ℝ f) x.val‖ < ‖fderiv ℝ (fderiv ℝ f) x.val‖+1 by linarith))
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hi (inter_mem hb (ball_mem_nhds x.val (show 0 < weight / (8*Real.pi) by positivity))))
  let r := R/2
  let M := ‖fderiv ℝ (fderiv ℝ f) x.val‖+1
  let L := ‖u‖ / weight ^ (1+(α:ℝ))
  have hmemb (y b : ℂ) (hy : y ∈ closedBall x.val r) (hb : b ∈ closedBall (0:ℂ) r) :
      y+b ∈ closedBall x.val R := by
    rw [mem_closedBall] at hy hb ⊢
    apply (dist_triangle _ y _).trans
    rw [dist_eq_norm,add_sub_cancel_left]
    rw [dist_zero_right] at hb
    dsimp [r] at *
    linarith
  have hdiff : ∀ y ∈ closedBall x.val r, ∀ b ∈ closedBall (0:ℂ) r,
      ContDiffAt ℝ 2 f (y+b) := by
    intro y hy b hb
    exact (costaPhysicalHoleWeightedSource_contDiffOn H ε hε α u).contDiffAt
      ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds (hsub (hmemb y b hy hb)).1)
  have hbound : ∀ y ∈ closedBall x.val r, ∀ b ∈ closedBall (0:ℂ) r,
      ‖fderiv ℝ (fderiv ℝ f) (y+b)‖ ≤ M := by
    intro y hy b hb
    exact le_of_lt (hsub (hmemb y b hy hb)).2.1
  have hdist (v b : costaPhysicalHoleInteriorLift ε) : dist (π₀ v) (π₀ b) ≤ dist v.val b.val := by
    change dist (costaTorusProjection v.val) (costaTorusProjection b.val) ≤ _
    simpa using costaTorusProjection_lipschitz.dist_le_mul v.val b.val
  have hholder : ∀ y ∈ closedBall x.val r, ∀ z ∈ closedBall x.val r,
      ∀ b ∈ closedBall (0:ℂ) r,
      ‖fderiv ℝ (fderiv ℝ f) (y+b) - fderiv ℝ (fderiv ℝ f) (z+b)‖ ≤
        L * dist y z ^ (α:ℝ) := by
    intro y hy z hz b hb
    have h1 := hsub (hmemb y b hy hb)
    have h2 := hsub (hmemb z b hz hb)
    have ht := costaTimeReading_hessian_pair H ε hε α u (π₀ x) ⟨y+b,h1.1⟩ ⟨z+b,h2.1⟩
      (mem_ball.mpr ((hdist _ x).trans_lt (mem_ball.mp h1.2.2)))
      (mem_ball.mpr ((hdist _ x).trans_lt (mem_ball.mp h2.2.2)))
    have hshift : dist (y+b) (z+b) = dist y z := dist_add_right y z b
    have hp := (Real.rpow_le_rpow dist_nonneg (hdist ⟨y+b,h1.1⟩ ⟨z+b,h2.1⟩) α.coe_nonneg)
    rw [hshift] at hp
    dsimp [L]
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    apply le_trans (show ‖fderiv ℝ (fderiv ℝ f) (y+b) - fderiv ℝ (fderiv ℝ f) (z+b)‖ * weight ^ (1+(α:ℝ)) ≤ ‖u‖ * dist (π₀ ⟨y+b,h1.1⟩) (π₀ ⟨z+b,h2.1⟩) ^ (α:ℝ) from by rw [mul_comm]; exact ht)
    exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  refine ⟨r,M,L,by dsimp [r]; positivity,by dsimp [M]; positivity,
    by dsimp [L]; positivity,?_⟩
  intro a h ha hh hn w
  constructor
  · intro y hy
    exact costaHeightQuotient_gradient_bound f y r M (by dsimp [r]; positivity)
      (hdiff y hy) (hbound y hy) a h ha hh hn
  · exact costaHeightQuotient_gradient_holder f _ r L α (by dsimp [r]; positivity)
      hdiff hholder a h ha hh hn

end SteklovLean.Costa
