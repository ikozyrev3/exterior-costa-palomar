module

public import SteklovLean.Costa.TruncatedHessianBoundary

@[expose] public section

/-! Actual annular cancellation for the shifted truncated Hessian on the far domain. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology Classical NNReal

set_option backward.isDefEq.respectTransparency false in
local instance costaShiftedCancellationHessianNormedGroup : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
local instance costaShiftedCancellationHessianNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

def costaPlaneAnnularHessianKernel (ρ R : ℝ) : ℂ → (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) :=
  (costaPlaneAnnulus ρ R).indicator costaPlaneLogHessian

lemma costaPlaneAnnularHessianKernel_norm_le (ρ R : ℝ) (hρ : 0 < ρ) (z : ℂ) :
    ‖costaPlaneAnnularHessianKernel ρ R z‖ ≤ 12 * (2*Real.pi)⁻¹ / ρ^2 := by
  by_cases hz : z ∈ costaPlaneAnnulus ρ R
  · rw [costaPlaneAnnularHessianKernel, Set.indicator_of_mem hz]
    exact costaPlaneLogHessian_norm_bound_away ρ hρ z (by linarith [hz.1])
  · simp only [costaPlaneAnnularHessianKernel, Set.indicator_of_notMem hz, norm_zero]
    positivity

lemma costaPlaneAnnularHessianKernel_shift_integrable (ρ R : ℝ) (hρ : 0 < ρ) (h : ℂ) :
    Integrable (fun z : ℂ ↦ costaPlaneAnnularHessianKernel ρ R (z-h)) := by
  exact (measurePreserving_sub_right (volume : Measure ℂ) h).integrable_comp_of_integrable
    (costaPlaneLogHessian_annulus_integrable ρ R hρ)

lemma costaPlaneAnnularHessianKernel_shift_integral_zero (ρ R : ℝ) (hρ : 0 < ρ) (h : ℂ) :
    (∫ z : ℂ, costaPlaneAnnularHessianKernel ρ R (z-h)) = 0 := by
  rw [integral_sub_right_eq_self (costaPlaneAnnularHessianKernel ρ R) h]
  exact costaPlaneLogHessian_annulus_integral_zero ρ R hρ

lemma costaPlaneTruncatedLogHessian_shift_far_ae (R : ℝ) (h : ℂ) :
    (fun z : ℂ ↦ costaPlaneTruncatedLogHessian R (z-h)) =ᵐ[volume.restrict
      (Metric.ball (0 : ℂ) (2*‖h‖))ᶜ]
      (fun z ↦ costaPlaneAnnularHessianKernel ‖h‖ R (z-h)) := by
  have hn : ∀ᵐ z : ℂ ∂volume, z ∉ Metric.sphere h R := by
    simp only [ae_iff, not_not]
    exact Measure.addHaar_sphere volume h R
  filter_upwards [ae_restrict_of_ae hn, ae_restrict_mem measurableSet_ball.compl] with z hz hzfar
  have hne : ‖z-h‖ ≠ R := by simpa only [Metric.mem_sphere, dist_eq_norm] using hz
  have hf : 2*‖h‖ ≤ ‖z‖ := by
    simpa only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hzfar
  have hw : ‖h‖ ≤ ‖z-h‖ := by linarith [norm_le_norm_sub_add z h]
  by_cases hm : z-h ∈ Metric.ball (0 : ℂ) R
  · have hb : ‖z-h‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hm
    have ha : z-h ∈ costaPlaneAnnulus ‖h‖ R := ⟨hw, hb.le⟩
    simp only [costaPlaneTruncatedLogHessian, costaPlaneAnnularHessianKernel,
      Set.indicator_of_mem hm, Set.indicator_of_mem ha]
  · have hb : R < ‖z-h‖ := by
      have hl : R ≤ ‖z-h‖ := by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hm
      exact lt_of_le_of_ne hl (Ne.symm hne)
    have ha : z-h ∉ costaPlaneAnnulus ‖h‖ R := fun ha ↦ (not_le_of_gt hb) ha.2
    simp only [costaPlaneTruncatedLogHessian, costaPlaneAnnularHessianKernel,
      Set.indicator_of_notMem hm, Set.indicator_of_notMem ha]

lemma costaPlaneTruncatedLogHessian_shift_far_integrable (R : ℝ) (h : ℂ) (hh : h ≠ 0) :
    IntegrableOn (fun z : ℂ ↦ costaPlaneTruncatedLogHessian R (z-h))
      (Metric.ball (0 : ℂ) (2*‖h‖))ᶜ := by
  exact (costaPlaneAnnularHessianKernel_shift_integrable ‖h‖ R (norm_pos_iff.mpr hh) h).integrableOn.congr
    (costaPlaneTruncatedLogHessian_shift_far_ae R h).symm

lemma costaPlaneTruncatedLogHessian_shift_far_integral (R : ℝ) (h : ℂ) (hh : h ≠ 0) :
    (∫ z in (Metric.ball (0 : ℂ) (2*‖h‖))ᶜ, costaPlaneTruncatedLogHessian R (z-h)) =
      -(∫ z in Metric.ball (0 : ℂ) (2*‖h‖), costaPlaneAnnularHessianKernel ‖h‖ R (z-h)) := by
  rw [integral_congr_ae (costaPlaneTruncatedLogHessian_shift_far_ae R h)]
  have hs := integral_add_compl (s := Metric.ball (0 : ℂ) (2*‖h‖)) measurableSet_ball
    (costaPlaneAnnularHessianKernel_shift_integrable ‖h‖ R (norm_pos_iff.mpr hh) h)
  rw [costaPlaneAnnularHessianKernel_shift_integral_zero ‖h‖ R (norm_pos_iff.mpr hh) h] at hs
  exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hs)

lemma costaPlaneTruncatedLogHessian_shift_far_norm_bound (R : ℝ) (h : ℂ) (hh : h ≠ 0) :
    ‖∫ z in (Metric.ball (0 : ℂ) (2*‖h‖))ᶜ, costaPlaneTruncatedLogHessian R (z-h)‖ ≤ 24 := by
  have hd : 0 < ‖h‖ := norm_pos_iff.mpr hh
  rw [costaPlaneTruncatedLogHessian_shift_far_integral R h hh, norm_neg]
  calc
    _ ≤ (12 * (2*Real.pi)⁻¹ / ‖h‖^2) * volume.real (Metric.ball (0 : ℂ) (2*‖h‖)) :=
      norm_setIntegral_le_of_norm_le_const (Metric.isBounded_ball.measure_lt_top)
        (fun z _ ↦ costaPlaneAnnularHessianKernel_norm_le ‖h‖ R hd (z-h))
    _ = _ := by
      simp only [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (show 0 ≤ 2*‖h‖ by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi]
      field_simp; ring

lemma costaPlaneTruncatedLogHessian_shift_far_constant_holder_bound (f : ℂ → ℝ) (α C : ℝ≥0)
    (hf : HolderWith C α f) (x h : ℂ) (hh : h ≠ 0) (R : ℝ) :
    ‖∫ z in (Metric.ball (0 : ℂ) (2*‖h‖))ᶜ,
      (f (x-h)-f x) • costaPlaneTruncatedLogHessian R (z-h)‖ ≤
        24 * (C : ℝ) * ‖h‖ ^ (α : ℝ) := by
  have hd : |f (x-h)-f x| ≤ (C : ℝ) * ‖h‖ ^ (α : ℝ) := by
    simpa only [dist_eq_norm, Real.norm_eq_abs, sub_sub_cancel_left, norm_neg] using hf.dist_le (x-h) x
  rw [integral_smul, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ ((C : ℝ) * ‖h‖ ^ (α : ℝ)) * 24 := mul_le_mul hd
      (costaPlaneTruncatedLogHessian_shift_far_norm_bound R h hh) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end SteklovLean.Costa
