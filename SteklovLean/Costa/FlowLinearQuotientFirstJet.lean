module

public import SteklovLean.Costa.FlowHeightGradient

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000
local instance localInstance_ce5555b2_1 : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_ce5555b2_2 : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance localInstance_ce5555b2_3 : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_ce5555b2_4 : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

theorem costaLinearQuotient_local_first_jet (w : ℂ → ℝ) (x : ℂ) (α L : ℝ)
    (S : Set ℂ) (hS : S ∈ 𝓝 x) (hL : 0 ≤ L)
    (hw : ∀ y ∈ S, ContDiffAt ℝ 2 w y)
    (hU : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ (fderiv ℝ w) y) (fderiv ℝ (fderiv ℝ w) z) ≤ L * dist y z ^ α) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧
      ∀ a : ℂ, ∀ h : ℝ, ‖a‖ ≤ r → ‖a‖ = |h| → h ≠ 0 →
        let d := h⁻¹ • ((fun y => w (y+a)) - w)
        (∀ y ∈ closedBall x r, ‖d y‖ ≤ M ∧ ‖fderiv ℝ d y‖ ≤ M) ∧
        (∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
          dist (d y) (d z) ≤ M * dist y z) ∧
        ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
          dist (fderiv ℝ d y) (fderiv ℝ d z) ≤ L * dist y z ^ α := by
  have hx := hw x (mem_of_mem_nhds hS)
  have hg := (hx.fderiv_right (m := 1) (by norm_num)).continuousAt.norm
  have hh := ((hx.fderiv_right (m := 1) (by norm_num)).fderiv_right
    (m := 0) (by norm_num)).continuousAt.norm
  have hgb := hg.eventually (gt_mem_nhds
    (show ‖fderiv ℝ w x‖ < ‖fderiv ℝ w x‖+1 by linarith))
  have hhb := hh.eventually (gt_mem_nhds
    (show ‖fderiv ℝ (fderiv ℝ w) x‖ < ‖fderiv ℝ (fderiv ℝ w) x‖+1 by linarith))
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hS (inter_mem hgb hhb))
  let r := R/2
  let M := max (‖fderiv ℝ w x‖+1) (‖fderiv ℝ (fderiv ℝ w) x‖+1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hm : 0 < M := lt_of_lt_of_le (by positivity : 0 < ‖fderiv ℝ w x‖+1) (le_max_left _ _)
  have hmem (y b : ℂ) (hy : y ∈ closedBall x r) (hb : b ∈ closedBall (0:ℂ) r) :
      y+b ∈ closedBall x R := by
    rw [mem_closedBall] at hy hb ⊢
    rw [dist_zero_right] at hb
    apply (dist_triangle _ y _).trans
    rw [dist_eq_norm,add_sub_cancel_left]
    dsimp [r] at *
    linarith
  have hdiff : ∀ y ∈ closedBall x r, ∀ b ∈ closedBall (0:ℂ) r,
      ContDiffAt ℝ 2 w (y+b) := fun y hy b hb => hw _ (hsub (hmem y b hy hb)).1
  have hgrad : ∀ y ∈ closedBall x r, ∀ b ∈ closedBall (0:ℂ) r,
      ‖fderiv ℝ w (y+b)‖ ≤ M := by
    intro y hy b hb
    exact (le_of_lt (hsub (hmem y b hy hb)).2.1).trans (le_max_left _ _)
  have hhess : ∀ y ∈ closedBall x r, ∀ b ∈ closedBall (0:ℂ) r,
      ‖fderiv ℝ (fderiv ℝ w) (y+b)‖ ≤ M := by
    intro y hy b hb
    exact (le_of_lt (hsub (hmem y b hy hb)).2.2).trans (le_max_right _ _)
  have hholder : ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
      ∀ b ∈ closedBall (0:ℂ) r,
      ‖fderiv ℝ (fderiv ℝ w) (y+b) - fderiv ℝ (fderiv ℝ w) (z+b)‖ ≤
        L * dist y z ^ α := by
    intro y hy z hz b hb
    have ht := hU (y+b) (hsub (hmem y b hy hb)).1 (z+b) (hsub (hmem z b hz hb)).1
    simpa [dist_eq_norm, dist_add_right] using ht
  refine ⟨r,M,hr,hm,?_⟩
  intro a h ha hah hn d
  have hd := costaHeightQuotient_gradient_holder w _ r L α hr.le hdiff hholder a h ha hah hn
  have hb (y) (hy : y ∈ closedBall x r) : ‖d y‖ ≤ M ∧ ‖fderiv ℝ d y‖ ≤ M :=
    ⟨costaHeightQuotient_value_bound w y r M hr.le
      (fun b hb => (hdiff y hy b hb).differentiableAt (by norm_num)) (hgrad y hy) a h ha hah hn,
     costaHeightQuotient_gradient_bound w y r M hr.le (hdiff y hy) (hhess y hy) a h ha hah hn⟩
  refine ⟨hb,?_,hd⟩
  intro y hy z hz
  have hdd (t : ℂ) (ht : t ∈ closedBall x r) : DifferentiableAt ℝ d t := by
    have h1 := (hdiff t ht 0 (mem_closedBall_self hr.le)).differentiableAt (by norm_num)
    have h2 := (hdiff t ht a (show a ∈ closedBall (0:ℂ) r by simpa using ha)).differentiableAt (by norm_num)
    exact ((h2.comp t (differentiableAt_id.add (differentiableAt_const a))).sub (by simpa using h1)).const_smul _
  have hh' := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le hdd
    (fun t ht => (hb t ht).2) hz hy
  simpa [dist_eq_norm] using hh'


end SteklovLean.Costa
