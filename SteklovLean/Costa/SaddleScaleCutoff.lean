module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import SteklovLean.Costa.SaddlePositionScale

@[expose] public section

/-! Smooth truncation of the actual near-saddle position scale. The cover
construction precedes quotient descent and the article symmetry proof. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set
open scoped Topology ContDiff Classical

def costaScaleProfileBump (ρ : ℝ) (hρ : 0 < ρ) : ContDiffBump (0 : ℝ) where
  rIn := 2*ρ
  rOut := 3*ρ
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

def costaScaleProfile (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) : ℝ :=
  costaScaleProfileBump ρ hρ t * t + (1-costaScaleProfileBump ρ hρ t)*(3*ρ)

lemma costaScaleProfile_contDiff (ρ : ℝ) (hρ : 0 < ρ) : ContDiff ℝ ∞ (costaScaleProfile ρ hρ) :=
  ((costaScaleProfileBump ρ hρ).contDiff.mul contDiff_id).add
    ((contDiff_const.sub (costaScaleProfileBump ρ hρ).contDiff).mul contDiff_const)

lemma costaScaleProfile_eq_self (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) (ht : 0 ≤ t) (htρ : t ≤ 2*ρ) :
    costaScaleProfile ρ hρ t = t := by
  have hb : costaScaleProfileBump ρ hρ t = 1 :=
    (costaScaleProfileBump ρ hρ).one_of_mem_closedBall (by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg ht, costaScaleProfileBump] using htρ)
  simp only [costaScaleProfile, hb, one_mul, sub_self, zero_mul, add_zero]

lemma costaScaleProfile_eq_const (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) (ht : 3*ρ ≤ t) :
    costaScaleProfile ρ hρ t = 3*ρ := by
  have hb : costaScaleProfileBump ρ hρ t = 0 :=
    (costaScaleProfileBump ρ hρ).zero_of_le_dist (by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ t by linarith), costaScaleProfileBump] using ht)
  simp only [costaScaleProfile, hb, zero_mul, sub_zero, one_mul, zero_add]

lemma costaScaleProfile_bounds (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) (_ht : 0 ≤ t) :
    min t (3*ρ) ≤ costaScaleProfile ρ hρ t ∧ costaScaleProfile ρ hρ t ≤ 3*ρ := by
  by_cases h : t ≤ 3*ρ
  · have h₀ : 0 ≤ costaScaleProfileBump ρ hρ t := (costaScaleProfileBump ρ hρ).nonneg
    have h₁ : costaScaleProfileBump ρ hρ t ≤ 1 := (costaScaleProfileBump ρ hρ).le_one
    rw [min_eq_left h]
    unfold costaScaleProfile
    constructor <;> nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h), mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h)]
  · rw [costaScaleProfile_eq_const ρ hρ t (le_of_not_ge h), min_eq_right (le_of_not_ge h)]
    exact ⟨le_rfl, le_rfl⟩

lemma costaScaleProfile_pos (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) (ht : 0 < t) :
    0 < costaScaleProfile ρ hρ t :=
  (lt_min ht (by positivity)).trans_le (costaScaleProfile_bounds ρ hρ t ht.le).1

lemma costaScaleProfile_transition_bounds (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) (ht : 2*ρ ≤ t) :
    2*ρ ≤ costaScaleProfile ρ hρ t ∧ costaScaleProfile ρ hρ t ≤ 3*ρ := by
  have h := costaScaleProfile_bounds ρ hρ t (by linarith)
  exact ⟨(le_min ht (by linarith)).trans h.1, h.2⟩

lemma costaSaddleScaleRadius_exists :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/8 ∧ ∀ z ∈ closedBall omega (2*r),
      z ∈ costaRegularParameters ∧ (Real.pi/2)*‖z-omega‖ ≤ ‖costaEuclideanCover z‖ ∧
        ‖costaEuclideanCover z‖ ≤ (3*Real.pi/2)*‖z-omega‖ ∧
        ∀ t ∈ closedBall omega (2*r),
          |‖costaEuclideanCover z‖-‖costaEuclideanCover t‖| ≤
            (4*Real.pi/3)*‖z-t‖ := by
  have hc : ContinuousAt (fun z ↦ ‖fderiv ℝ costaEuclideanCover z‖) omega :=
    ((contDiffAt_costaEuclideanCover omega_mem_costaRegularParameters).continuousAt_fderiv (by norm_num)).norm
  have hD0 : ‖fderiv ℝ costaEuclideanCover omega‖ < (4*Real.pi)/3 := by
    rw [fderiv_costaEuclideanCover omega_mem_costaRegularParameters]
    nlinarith [costaEuclideanDifferential_omega_opNorm_le, Real.pi_pos]
  have hD : ∀ᶠ z in 𝓝 omega, ‖fderiv ℝ costaEuclideanCover z‖ ≤ (4*Real.pi)/3 :=
    (hc.eventually (gt_mem_nhds hD0)).mono (fun _ h ↦ h.le)
  have hpos := costaEuclideanPositionScale_eventually_bounds
  have hreg : ∀ᶠ z in 𝓝 omega, z ∈ costaRegularParameters :=
    isOpen_costaRegularParameters.mem_nhds omega_mem_costaRegularParameters
  obtain ⟨R, hR, hb⟩ := Metric.eventually_nhds_iff.mp (hD.and (hpos.and hreg))
  refine ⟨min (R/4) (1/8), lt_min (by positivity) (by norm_num), min_le_right _ _, ?_⟩
  intro z hz
  have hn : ‖z-omega‖ ≤ 2*min (R/4) (1/8) := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  have hzR : z ∈ ball omega R := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [min_le_left (R/4) (1/8)]
  have hzdata := hb (Metric.mem_ball.mp hzR)
  refine ⟨hzdata.2.2, hzdata.2.1.1, hzdata.2.1.2, ?_⟩
  intro t ht
  have htR : t ∈ ball omega R := by
    have hnt : ‖t-omega‖ ≤ 2*min (R/4) (1/8) := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using ht
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [min_le_left (R/4) (1/8)]
  have htdata := hb (Metric.mem_ball.mp htR)
  have hdiff := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y hy ↦ (hasFDerivAt_costaEuclideanCover (hb (Metric.mem_ball.mp hy)).2.2).differentiableAt)
    (fun y hy ↦ (hb (Metric.mem_ball.mp hy)).1)
    (convex_ball omega R) htR hzR
  calc
    |‖costaEuclideanCover z‖-‖costaEuclideanCover t‖| ≤
        ‖costaEuclideanCover z-costaEuclideanCover t‖ := abs_norm_sub_norm_le _ _
    _ ≤ (4*Real.pi/3)*‖z-t‖ := by
      exact hdiff.trans_eq (by rw [norm_sub_rev])

def costaSaddleScaleRadius : ℝ := Classical.choose costaSaddleScaleRadius_exists

lemma costaSaddleScaleRadius_pos : 0 < costaSaddleScaleRadius :=
  (Classical.choose_spec costaSaddleScaleRadius_exists).1

lemma costaSaddleScaleRadius_le : costaSaddleScaleRadius ≤ 1/8 :=
  (Classical.choose_spec costaSaddleScaleRadius_exists).2.1

lemma costaSaddleScaleRadius_control (z : ℂ) (hz : z ∈ closedBall omega (2*costaSaddleScaleRadius)) :
    z ∈ costaRegularParameters ∧ (Real.pi/2)*‖z-omega‖ ≤ ‖costaEuclideanCover z‖ ∧
      ‖costaEuclideanCover z‖ ≤ (3*Real.pi/2)*‖z-omega‖ :=
  let h := (Classical.choose_spec costaSaddleScaleRadius_exists).2.2 z hz
  ⟨h.1, h.2.1, h.2.2.1⟩

lemma costaSaddleScaleRadius_position_lipschitz_tight (z : ℂ)
    (hz : z ∈ closedBall omega (2*costaSaddleScaleRadius)) (t : ℂ)
    (ht : t ∈ closedBall omega (2*costaSaddleScaleRadius)) :
    |‖costaEuclideanCover z‖-‖costaEuclideanCover t‖| ≤
      (4*Real.pi/3)*‖z-t‖ :=
  let h := (Classical.choose_spec costaSaddleScaleRadius_exists).2.2 z hz
  h.2.2.2 t ht

lemma costaSaddleScaleRadius_position_lipschitz (z : ℂ)
    (hz : z ∈ closedBall omega (2*costaSaddleScaleRadius)) (t : ℂ)
    (ht : t ∈ closedBall omega (2*costaSaddleScaleRadius)) :
    |‖costaEuclideanCover z‖-‖costaEuclideanCover t‖| ≤ 2*Real.pi*‖z-t‖ := by
  calc
    |‖costaEuclideanCover z‖-‖costaEuclideanCover t‖| ≤
        (4*Real.pi/3)*‖z-t‖ :=
          costaSaddleScaleRadius_position_lipschitz_tight z hz t ht
    _ ≤ 2*Real.pi*‖z-t‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      nlinarith [Real.pi_pos]

/-- The full Step 1 radius retains local position-scale control on the
canonical Costa saddle disk used to build the cutoff. -/
lemma costaSaddleScaleRadius_step1_ball_control (z : ℂ)
    (hz : z ∈ ball omega costaSaddleScaleRadius) (t : ℂ)
    (ht : ‖t-z‖ < ‖costaEuclideanCover z‖/(4*Real.pi)) :
    t ∈ ball omega (2*costaSaddleScaleRadius) ∧
      t ∈ costaRegularParameters ∧
      (1/2 : ℝ)*‖costaEuclideanCover z‖ < ‖costaEuclideanCover t‖ ∧
        ‖costaEuclideanCover t‖ < (3/2 : ℝ)*‖costaEuclideanCover z‖ := by
  have hzclosed : z ∈ closedBall omega (2*costaSaddleScaleRadius) :=
    Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [costaSaddleScaleRadius_pos])) hz
  have hupper := (costaSaddleScaleRadius_control z hzclosed).2.2
  have hscale : ‖costaEuclideanCover z‖/(4*Real.pi) ≤
      (3/8 : ℝ)*‖z-omega‖ := by
    calc
      _ ≤ ((3*Real.pi/2)*‖z-omega‖)/(4*Real.pi) :=
        div_le_div_of_nonneg_right hupper (by positivity)
      _ = _ := by field_simp; ring
  have hsmall : ‖t-z‖ < (3/8 : ℝ)*‖z-omega‖ := ht.trans_le hscale
  have hzr : ‖z-omega‖ < costaSaddleScaleRadius := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hz
  have htri : ‖t-omega‖ ≤ ‖t-z‖+‖z-omega‖ := by
    have he : t-omega = (t-z)+(z-omega) := by ring
    rw [he]
    exact norm_add_le _ _
  have htball : t ∈ ball omega (2*costaSaddleScaleRadius) := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [costaSaddleScaleRadius_pos]
  have htclosed : t ∈ closedBall omega (2*costaSaddleScaleRadius) :=
    Metric.ball_subset_closedBall htball
  have hdiff := costaSaddleScaleRadius_position_lipschitz t htclosed z hzclosed
  have hdist : 4*Real.pi*‖t-z‖ < ‖costaEuclideanCover z‖ := by
    nlinarith [((lt_div_iff₀ (by positivity : 0 < 4*Real.pi)).mp ht)]
  have hhalf : 2*Real.pi*‖t-z‖ < ‖costaEuclideanCover z‖/2 := by
    nlinarith [hdist, Real.pi_pos]
  have hsmallDiff :
      |‖costaEuclideanCover t‖-‖costaEuclideanCover z‖| <
        ‖costaEuclideanCover z‖/2 := hdiff.trans_lt hhalf
  have hlo := neg_abs_le (‖costaEuclideanCover t‖-‖costaEuclideanCover z‖)
  have hup := le_abs_self (‖costaEuclideanCover t‖-‖costaEuclideanCover z‖)
  refine ⟨htball, (costaSaddleScaleRadius_control t htclosed).1, ?_⟩
  constructor
  · nlinarith
  · nlinarith

def costaSaddleScaleRho : ℝ := Real.pi*costaSaddleScaleRadius/24

lemma costaSaddleScaleRho_le_one_forty_eighth :
    costaSaddleScaleRho ≤ 1 / 48 := by
  unfold costaSaddleScaleRho
  have hmul : Real.pi * costaSaddleScaleRadius ≤ 4 * (1 / 8 : ℝ) :=
    mul_le_mul Real.pi_le_four costaSaddleScaleRadius_le
      costaSaddleScaleRadius_pos.le (by norm_num)
  have hdiv := div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 24)
  norm_num at hdiv ⊢
  exact hdiv

lemma costaSaddleScaleRho_pos : 0 < costaSaddleScaleRho := by
  unfold costaSaddleScaleRho
  positivity [costaSaddleScaleRadius_pos]

def costaSaddleScaleOnCover (z : ℂ) : ℝ :=
  if z ∈ ball omega costaSaddleScaleRadius then
    costaScaleProfile costaSaddleScaleRho costaSaddleScaleRho_pos ‖costaEuclideanCover z‖
  else 3*costaSaddleScaleRho

lemma costaSaddleScaleOnCover_eq_profile (z : ℂ) (hz : z ∈ ball omega costaSaddleScaleRadius) :
    costaSaddleScaleOnCover z = costaScaleProfile costaSaddleScaleRho costaSaddleScaleRho_pos ‖costaEuclideanCover z‖ := by
  simp only [costaSaddleScaleOnCover, ite_eq_left hz]

lemma costaSaddleScaleOnCover_eq_const (z : ℂ) (hz : costaSaddleScaleRadius/4 ≤ ‖z-omega‖) :
    costaSaddleScaleOnCover z = 3*costaSaddleScaleRho := by
  by_cases hi : z ∈ ball omega costaSaddleScaleRadius
  · rw [costaSaddleScaleOnCover_eq_profile z hi]
    have hreg := costaSaddleScaleRadius_control z (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [costaSaddleScaleRadius_pos])) hi)
    apply costaScaleProfile_eq_const
    unfold costaSaddleScaleRho
    nlinarith [hreg.2.1, mul_le_mul_of_nonneg_left hz Real.pi_pos.le]
  · simp only [costaSaddleScaleOnCover, ite_eq_right hi]

lemma costaSaddleScaleOnCover_omega : costaSaddleScaleOnCover omega = 0 := by
  rw [costaSaddleScaleOnCover_eq_profile omega (Metric.mem_ball_self costaSaddleScaleRadius_pos),
    costaEuclideanCover_omega, norm_zero]
  exact costaScaleProfile_eq_self _ _ _ le_rfl (by positivity [costaSaddleScaleRho_pos])

lemma costaSaddleScaleOnCover_pos (z : ℂ) (hz : z ≠ omega) : 0 < costaSaddleScaleOnCover z := by
  by_cases hi : z ∈ ball omega costaSaddleScaleRadius
  · rw [costaSaddleScaleOnCover_eq_profile z hi]
    have hc := costaSaddleScaleRadius_control z (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [costaSaddleScaleRadius_pos])) hi)
    apply costaScaleProfile_pos
    exact (mul_pos (by positivity) (norm_pos_iff.mpr (sub_ne_zero.mpr hz))).trans_le hc.2.1
  · simp only [costaSaddleScaleOnCover, ite_eq_right hi]
    positivity [costaSaddleScaleRho_pos]

lemma costaSaddleScaleOnCover_eventually_profile (z : ℂ) (hz : z ∈ ball omega costaSaddleScaleRadius) :
    costaSaddleScaleOnCover =ᶠ[𝓝 z]
      (fun y ↦ costaScaleProfile costaSaddleScaleRho costaSaddleScaleRho_pos ‖costaEuclideanCover y‖) := by
  have hn : ∀ᶠ y in 𝓝 z, y ∈ ball omega costaSaddleScaleRadius := isOpen_ball.mem_nhds hz
  exact hn.mono (fun y hy ↦ costaSaddleScaleOnCover_eq_profile y hy)

lemma costaSaddleScaleOnCover_eventually_const (z : ℂ) (hz : costaSaddleScaleRadius/4 < ‖z-omega‖) :
    costaSaddleScaleOnCover =ᶠ[𝓝 z] (fun _ ↦ 3*costaSaddleScaleRho) := by
  have hc : ContinuousAt (fun y : ℂ ↦ ‖y-omega‖) z :=
    (continuous_id.sub continuous_const).norm.continuousAt
  have hn : ∀ᶠ y in 𝓝 z, costaSaddleScaleRadius/4 < ‖y-omega‖ := hc.eventually (lt_mem_nhds hz)
  exact hn.mono (fun y hy ↦ costaSaddleScaleOnCover_eq_const y hy.le)

lemma costaSaddleScaleOnCover_continuous : Continuous costaSaddleScaleOnCover := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ ball omega costaSaddleScaleRadius
  · have hreg := costaSaddleScaleRadius_control z (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [costaSaddleScaleRadius_pos])) hz)
    have hc := (costaScaleProfile_contDiff costaSaddleScaleRho costaSaddleScaleRho_pos).continuous.continuousAt.comp
      (contDiffAt_costaEuclideanCover hreg.1).continuousAt.norm
    exact hc.congr_of_eventuallyEq (costaSaddleScaleOnCover_eventually_profile z hz)
  · have hn : costaSaddleScaleRadius ≤ ‖z-omega‖ := by
      simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hz
    exact continuousAt_const.congr_of_eventuallyEq
      (costaSaddleScaleOnCover_eventually_const z (by linarith [costaSaddleScaleRadius_pos]))

lemma costaSaddleScaleOnCover_contDiffAt (z : ℂ) (hz : z ≠ omega) :
    ContDiffAt ℝ ∞ costaSaddleScaleOnCover z := by
  by_cases hi : z ∈ ball omega costaSaddleScaleRadius
  · have hreg := costaSaddleScaleRadius_control z (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [costaSaddleScaleRadius_pos])) hi)
    have hpos : 0 < ‖costaEuclideanCover z‖ :=
      (mul_pos (show 0 < Real.pi/2 by positivity) (norm_pos_iff.mpr (sub_ne_zero.mpr hz))).trans_le hreg.2.1
    have hc := (costaScaleProfile_contDiff costaSaddleScaleRho costaSaddleScaleRho_pos).contDiffAt.comp z
      ((contDiffAt_costaEuclideanCover hreg.1).norm ℝ (norm_pos_iff.mp hpos))
    exact hc.congr_of_eventuallyEq (costaSaddleScaleOnCover_eventually_profile z hi)
  · have hn : costaSaddleScaleRadius ≤ ‖z-omega‖ := by
      simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hi
    exact contDiffAt_const.congr_of_eventuallyEq
      (costaSaddleScaleOnCover_eventually_const z (by linarith [costaSaddleScaleRadius_pos]))

lemma costaSaddleScaleOnCover_eq_position (z : ℂ) (hz : z ∈ ball omega costaSaddleScaleRadius)
    (hs : ‖costaEuclideanCover z‖ ≤ 2*costaSaddleScaleRho) :
    costaSaddleScaleOnCover z = ‖costaEuclideanCover z‖ := by
  rw [costaSaddleScaleOnCover_eq_profile z hz]
  exact costaScaleProfile_eq_self _ _ _ (norm_nonneg _) hs


lemma costaSaddleScaleOnCover_bounds (z : ℂ) :
    0 ≤ costaSaddleScaleOnCover z ∧ costaSaddleScaleOnCover z ≤ 3*costaSaddleScaleRho := by
  by_cases hz : z = omega
  · subst z
    rw [costaSaddleScaleOnCover_omega]
    exact ⟨le_rfl, by positivity [costaSaddleScaleRho_pos]⟩
  have hp := (costaSaddleScaleOnCover_pos z hz).le
  by_cases hi : z ∈ ball omega costaSaddleScaleRadius
  · rw [costaSaddleScaleOnCover_eq_profile z hi]
    exact ⟨by simpa only [costaSaddleScaleOnCover_eq_profile z hi] using hp,
      (costaScaleProfile_bounds _ _ _ (norm_nonneg _)).2⟩
  · simp only [costaSaddleScaleOnCover, ite_eq_right hi]
    exact ⟨by positivity [costaSaddleScaleRho_pos], le_rfl⟩


lemma costaSaddleScaleOnCover_eq_position_near_saddle (z : ℂ)
    (hz : z ∈ closedBall omega (costaSaddleScaleRadius/18)) :
    costaSaddleScaleOnCover z = ‖costaEuclideanCover z‖ := by
  have hn : ‖z-omega‖ ≤ costaSaddleScaleRadius/18 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  have hi : z ∈ ball omega costaSaddleScaleRadius := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [costaSaddleScaleRadius_pos]
  have hc := costaSaddleScaleRadius_control z (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (by linarith [costaSaddleScaleRadius_pos])) hi)
  apply costaSaddleScaleOnCover_eq_position z hi
  unfold costaSaddleScaleRho
  nlinarith [hc.2.2, mul_le_mul_of_nonneg_left hn Real.pi_pos.le]

lemma costaSaddleScaleOnCover_correction_hasCompactSupport :
    HasCompactSupport (fun z ↦ costaSaddleScaleOnCover z - 3*costaSaddleScaleRho) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall omega (costaSaddleScaleRadius/4))
  intro z hz
  by_contra hn
  have hnorm : costaSaddleScaleRadius/4 ≤ ‖z-omega‖ := by
    have hh : costaSaddleScaleRadius/4 < ‖z-omega‖ := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using hn
    exact hh.le
  exact hz (sub_eq_zero.mpr (costaSaddleScaleOnCover_eq_const z hnorm))

end SteklovLean.Costa
