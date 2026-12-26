module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import SteklovLean.Costa.ArticleRobinDensities

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Metric Filter InnerProductSpace Laplacian
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000

open Complex (I)

def costaArticle_complex_layer (b : ℝ) (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t in closedBall (0 : ℝ) b, (g t : ℂ) * Complex.log (z - t)

def costaArticle_cauchy (b : ℝ) (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t in closedBall (0 : ℝ) b, (g t : ℂ) * (z - t)⁻¹

def costaArticle_cauchy_constant (b : ℝ) (z : ℂ) : ℂ :=
  Complex.log (-I * (z + b)) - Complex.log (-I * (z - b))

variable {b : ℝ} {z : ℂ} {g : ℝ → ℝ}

private lemma slit (hz : 0 < z.im) (t : ℝ) : z - t ∈ Complex.slitPlane := by
  exact Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hz.ne'))

lemma ne (hz : 0 < z.im) (t : ℝ) : z - t ≠ 0 :=
  Complex.slitPlane_ne_zero (slit hz t)

theorem costaArticle_cauchy_constant_eq (hb : 0 < b) (hz : 0 < z.im) :
    (∫ t in closedBall (0 : ℝ) b, (z - t)⁻¹) = costaArticle_cauchy_constant b z := by
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => -Complex.log (-I * (z - x))) (z-t)⁻¹ t := by
    have hs : -I * (z - t) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hz))
    have h := (((((hasDerivAt_id' (t : ℂ)).const_sub z).const_mul (-I)).clog hs).neg).comp_ofReal
    convert h using 1
    field_simp [ne hz t,Complex.I_ne_zero]
  have hc : Continuous (fun t : ℝ => (z - t)⁻¹) :=
    (continuous_const.sub Complex.continuous_ofReal).inv₀ (ne hz)
  rw [Real.closedBall_eq_Icc,zero_sub,zero_add,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -b ≤ b),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  simp [costaArticle_cauchy_constant]
  ring


theorem costaArticle_cauchy_constant_analytic (hz : |z.re| < b) :
    AnalyticAt ℂ (costaArticle_cauchy_constant b) z := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hz
  have h₁ : -I * (z + b) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
  have h₂ : -I * (z - b) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
  exact ((analyticAt_const.mul (analyticAt_id.add analyticAt_const)).clog h₁).sub
    ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).clog h₂)

private lemma layer_cont (hz : 0 < z.im) (hg : ContinuousOn g (closedBall 0 b)) :
    ContinuousOn (fun t : ℝ => (g t : ℂ) * Complex.log (z - t)) (closedBall 0 b) := by
  apply (Complex.continuous_ofReal.comp_continuousOn hg).mul
  intro t _
  exact ((Complex.hasDerivAt_log (slit hz t)).continuousAt.comp (f := fun x : ℝ => z - x)
    (continuous_const.sub Complex.continuous_ofReal).continuousAt).continuousWithinAt

theorem costaArticle_complex_layer_deriv (hz : 0 < z.im) (hg : ContinuousOn g (closedBall 0 b)) :
    HasDerivAt (costaArticle_complex_layer b g) (costaArticle_cauchy b g z) z := by
  let S := {w : ℂ | z.im/2 < w.im}
  have hs : S ∈ 𝓝 z := Complex.continuous_im.continuousAt (lt_mem_nhds (half_lt_self hz))
  have hp (w : ℂ) (hw : w ∈ S) : 0 < w.im := (half_pos hz).trans hw
  let F := fun w : ℂ => fun t : ℝ => (g t : ℂ) * Complex.log (w - t)
  let A := fun w : ℂ => fun t : ℝ => (g t : ℂ) * (w - t)⁻¹
  have ha : ContinuousOn (A z) (closedBall 0 b) :=
    (Complex.continuous_ofReal.comp_continuousOn hg).mul
      ((continuous_const.sub Complex.continuous_ofReal).inv₀ (ne hz)).continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (closedBall 0 b))
    (F := F) (F' := A) (bound := fun t => ‖g t‖ * (z.im/2)⁻¹) hs ?_
    ((layer_cont hz hg).integrableOn_compact (isCompact_closedBall _ _))
    (ha.aestronglyMeasurable isClosed_closedBall.measurableSet) ?_
    ((hg.norm.mul continuousOn_const).integrableOn_compact (isCompact_closedBall _ _)) ?_).2
  · filter_upwards [hs] with w hw
    exact (layer_cont (hp w hw) hg).aestronglyMeasurable isClosed_closedBall.measurableSet
  · filter_upwards with t
    intro w hw
    unfold A
    rw [norm_mul,norm_inv,Complex.norm_real]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply inv_anti₀ (half_pos hz)
    exact (show z.im/2 < w.im from hw).le.trans (by
      simpa [abs_of_pos (hp w hw)] using Complex.abs_im_le_norm (w - t))
  · filter_upwards with t
    intro w hw
    simpa [A,F] using (((hasDerivAt_id' w).sub_const (t : ℂ)).clog
      (slit (hp w hw) t)).const_mul (g t : ℂ)

theorem costaArticle_diameter_layer_complex (hb : b ≤ 1/16) (hz : 0 < z.im) (hz' : ‖z‖ ≤ 1/16)
    (hg : ContinuousOn g (closedBall 0 b)) :
    costaArticle_log_layer (volume.restrict (closedBall (0 : ℝ) b)) Complex.ofReal g z =
      (2 * Real.pi)⁻¹ * (costaArticle_complex_layer b g z).re := by
  have hi : IntegrableOn (fun t : ℝ => (g t : ℂ) * Complex.log (z - t)) (closedBall 0 b) :=
    (layer_cont hz hg).integrableOn_compact (isCompact_closedBall _ _)
  unfold costaArticle_log_layer costaArticle_complex_layer
  rw [← Complex.reCLM_apply,← Complex.reCLM.integral_comp_comm hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with t ht
  rw [costaArticle_log_small hz' (by simpa [mem_closedBall] using
    (closedBall_subset_closedBall hb ht : t ∈ closedBall 0 (1/16)))]
  simp [Complex.log_re]
  ring

def costaArticle_cauchy_extension (b : ℝ) (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  (g z.re : ℂ) * costaArticle_cauchy_constant b z +
    ∫ t in closedBall (0 : ℝ) b, ((g t - g z.re : ℝ) : ℂ) * (z - t)⁻¹

theorem costaArticle_cauchy_extension_eq (hb : 0 < b) (hz : 0 < z.im)
    (hg : ContinuousOn g (closedBall 0 b)) :
    costaArticle_cauchy_extension b g z = costaArticle_cauchy b g z := by
  have hc : Continuous (fun t : ℝ => (z - t)⁻¹) :=
    (continuous_const.sub Complex.continuous_ofReal).inv₀ (ne hz)
  have hi : IntegrableOn (fun t : ℝ => (z - t)⁻¹) (closedBall 0 b) :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hj : IntegrableOn (fun t : ℝ => ((g t - g z.re : ℝ) : ℂ) * (z - t)⁻¹) (closedBall 0 b) :=
    ((Complex.continuous_ofReal.comp_continuousOn (hg.sub continuousOn_const)).mul
      hc.continuousOn).integrableOn_compact (isCompact_closedBall _ _)
  unfold costaArticle_cauchy_extension costaArticle_cauchy
  rw [← costaArticle_cauchy_constant_eq hb hz,← integral_const_mul,
    ← integral_add (hi.const_mul _) hj]
  apply integral_congr_ae
  filter_upwards with t
  push_cast
  ring


def costaArticle_diameter_gradient (b : ℝ) (g : ℝ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (2 * Real.pi)⁻¹ • Complex.reCLM.comp
    ((ContinuousLinearMap.toSpanSingleton ℂ (costaArticle_cauchy_extension b g z)).restrictScalars ℝ)


theorem costaArticle_diameter_fderiv (hb : 0 < b) (hb' : b ≤ 1/16)
    (hz : 0 < z.im) (hz' : ‖z‖ < 1/16) (hg : ContinuousOn g (closedBall 0 b)) :
    HasFDerivAt (costaArticle_log_layer (volume.restrict (closedBall (0 : ℝ) b))
      Complex.ofReal g) (costaArticle_diameter_gradient b g z) z := by
  unfold costaArticle_diameter_gradient
  rw [costaArticle_cauchy_extension_eq hb hz hg]
  have h := (costaArticle_complex_layer_deriv hz hg).hasFDerivAt.restrictScalars ℝ
  apply ((Complex.reCLM.hasFDerivAt.comp z h).const_mul ((2 * Real.pi)⁻¹)).congr_of_eventuallyEq
  filter_upwards [Complex.continuous_im.continuousAt (lt_mem_nhds hz),
    continuous_norm.continuousAt (gt_mem_nhds hz')] with w hw hw'
  exact costaArticle_diameter_layer_complex hb' hw (le_of_lt hw') hg

def shifted (b : ℝ) (g : ℝ → ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  (closedBall (0 : ℝ) b).indicator
    (fun t : ℝ => ((g t - g z.re : ℝ) : ℂ) * (z - t)⁻¹) (z.re + u)

lemma shift_eq (b : ℝ) (g : ℝ → ℝ) (z : ℂ) :
    costaArticle_cauchy_extension b g z = (g z.re : ℂ) * costaArticle_cauchy_constant b z +
      ∫ u, shifted b g z u := by
  unfold shifted costaArticle_cauchy_extension
  rw [integral_add_left_eq_self,integral_indicator isClosed_closedBall.measurableSet]

lemma shift_cont (hg : ContinuousOn g (closedBall 0 b)) (hz : |z.re| < b)
    {u : ℝ} (hu : u ≠ 0) (hn : |z.re + u| ≠ b) :
    ContinuousAt (fun w => shifted b g w u) z := by
  have hc : Continuous (fun w : ℂ => w.re + u) := Complex.continuous_re.add continuous_const
  rcases lt_or_gt_of_ne hn with h|h
  · have h1 := hg.continuousAt (mem_of_superset (isOpen_ball.mem_nhds (show z.re + u ∈ ball (0 : ℝ) b
        by simpa [mem_ball] using h)) ball_subset_closedBall)
    have h2 := hg.continuousAt (mem_of_superset (isOpen_ball.mem_nhds (show z.re ∈ ball (0 : ℝ) b
        by simpa [mem_ball] using hz)) ball_subset_closedBall)
    have he : z - ((z.re + u : ℝ) : ℂ) ≠ 0 := by
      intro he
      have h' := congrArg Complex.re he
      simp at h'
      exact hu (by linarith)
    apply ((Complex.continuous_ofReal.continuousAt.comp
      ((h1.comp (f := fun w : ℂ => w.re + u) hc.continuousAt).sub (h2.comp Complex.continuous_re.continuousAt))).mul
      ((continuousAt_id.sub (Complex.continuous_ofReal.comp hc).continuousAt).inv₀ he)).congr
    filter_upwards [hc.abs.continuousAt (gt_mem_nhds h)] with w hw
    exact (indicator_of_mem (show w.re + u ∈ closedBall (0 : ℝ) b by
      simpa [mem_closedBall] using (show |w.re + u| ≤ b from le_of_lt hw)) (fun t : ℝ => ((g t - g w.re : ℝ) : ℂ) * (w - t)⁻¹)).symm
  · apply (continuousAt_const (y := (0 : ℂ))).congr
    filter_upwards [hc.abs.continuousAt (lt_mem_nhds h)] with w hw
    exact (indicator_of_notMem (show w.re + u ∉ closedBall (0 : ℝ) b by
      simpa [mem_closedBall] using (show b < |w.re + u| from hw)) (fun t : ℝ => ((g t - g w.re : ℝ) : ℂ) * (w - t)⁻¹)).symm

lemma shift_meas (hg : ContinuousOn g (closedBall 0 b)) (z : ℂ) :
    AEStronglyMeasurable (shifted b g z) volume := by
  have hm := (Complex.continuous_ofReal.comp_continuousOn
    (hg.sub (continuousOn_const (c := g z.re)))).aestronglyMeasurable
      (μ := volume) isClosed_closedBall.measurableSet
  have hi : Measurable (fun t : ℝ => (z - t)⁻¹) :=
    (measurable_const.sub Complex.measurable_ofReal).inv
  exact ((aestronglyMeasurable_indicator_iff isClosed_closedBall.measurableSet).mpr (hm.mul hi.aestronglyMeasurable)).comp_quasiMeasurePreserving
    (quasiMeasurePreserving_add_left volume z.re)

variable {C α : ℝ≥0}

lemma shift_bound (hg : HolderOnWith C α g (closedBall 0 b))
    (hz : |z.re| < b) (u : ℝ) (hu : u ≠ 0) :
    ‖shifted b g z u‖ ≤ (ball (0 : ℝ) (2*b)).indicator
      (fun y => (C : ℝ) * ‖y‖ ^ ((α : ℝ) - 1)) u := by
  unfold shifted
  by_cases h : z.re + u ∈ closedBall (0 : ℝ) b
  · have ht : |z.re + u| ≤ b := by simpa [mem_closedBall] using h
    have hm : u ∈ ball (0 : ℝ) (2*b) := by
      rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt]
      constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_lt.mp hz).1,(abs_lt.mp hz).2]
    rw [indicator_of_mem h,indicator_of_mem hm,norm_mul,Complex.norm_real,norm_inv,
      Real.rpow_sub_one (norm_ne_zero_iff.mpr hu),div_eq_mul_inv,← mul_assoc]
    have hh := hg.dist_le h (show z.re ∈ closedBall (0 : ℝ) b by simpa [mem_closedBall] using hz.le)
    rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left] at hh
    apply mul_le_mul hh _ (by positivity) (by positivity)
    apply inv_anti₀ (norm_pos_iff.mpr hu)
    simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (z - ((z.re + u : ℝ) : ℂ))
  · rw [indicator_of_notMem h,norm_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _

theorem costaArticle_cauchy_extension_continuous (hg : HolderOnWith C α g (closedBall 0 b))
    (ha : 0 < α) (hz : |z.re| < b) :
    ContinuousAt (costaArticle_cauchy_extension b g) z := by
  have hc := hg.continuousOn ha
  have hgz := hc.continuousAt (mem_of_superset (isOpen_ball.mem_nhds
    (show z.re ∈ ball (0 : ℝ) b by simpa [mem_ball] using hz)) ball_subset_closedBall)
  rw [show costaArticle_cauchy_extension b g = fun w => _ from funext (shift_eq b g)]
  unfold ContinuousAt
  refine Tendsto.add ((Complex.continuous_ofReal.continuousAt.comp
    (hgz.comp Complex.continuous_re.continuousAt)).mul
    (costaArticle_cauchy_constant_analytic hz).continuousAt) ?_
  let B := fun u : ℝ => (C : ℝ) * ‖u‖ ^ ((α : ℝ) - 1)
  have hi : IntegrableOn B (ball 0 (2*b)) := by
    apply integrableOn_ball_of_norm_le_rpow (by simp) (C := C) (α := 1 - (α : ℝ))
    · simp [show 0 < (α : ℝ) by exact_mod_cast ha]
    · filter_upwards with x
      unfold B
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),neg_sub]
    · exact (measurable_const.mul (measurable_id.norm.pow_const _)).aestronglyMeasurable
  apply tendsto_integral_filter_of_dominated_convergence (F := shifted b g) _ _
    _ (hi.integrable_indicator measurableSet_ball)
  · filter_upwards [show ∀ᵐ u : ℝ ∂volume, u ≠ 0 by simp [ae_iff],
      show ∀ᵐ u : ℝ ∂volume, u ≠ b - z.re by simp [ae_iff],
      show ∀ᵐ u : ℝ ∂volume, u ≠ -b - z.re by simp [ae_iff]] with u hu h1 h2
    apply shift_cont hc hz hu
    intro h
    rcases le_total 0 (z.re + u) with h'|h'
    · rw [abs_of_nonneg h'] at h
      exact h1 (by linarith)
    · rw [abs_of_nonpos h'] at h
      exact h2 (by linarith)
  · exact Eventually.of_forall (shift_meas hc)
  · filter_upwards [Complex.continuous_re.abs.continuousAt (gt_mem_nhds hz)] with w hw
    filter_upwards [show ∀ᵐ u : ℝ ∂volume, u ≠ 0 by simp [ae_iff]] with u hu
    exact shift_bound hg hw u hu


end SteklovLean.Costa
