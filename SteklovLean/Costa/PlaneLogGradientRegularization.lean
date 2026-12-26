module

public import SteklovLean.Costa.PlaneRadialPowerIntegral
public import SteklovLean.Costa.RegularizedLocalLogKernel

@[expose] public section

/-! Actual logarithmic gradient regularizations and local L1 convergence. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology ContDiff

lemma costaPlaneRegularizedLogGradient_continuous (t : ℝ) (ht : 0 < t) :
    Continuous (costaPlaneRegularizedLogGradient t) := by
  rw [← costaPlaneRegularizedLogPotential_fderiv t ht]
  exact (costaPlaneRegularizedLogPotential_contDiff t ht).continuous_fderiv (by simp)

lemma costaPlaneLogGradient_stronglyMeasurable : StronglyMeasurable costaPlaneLogGradient := by
  have hc : ContinuousOn costaPlaneLogGradient ({(0 : ℂ)}ᶜ : Set ℂ) := by
    intro z hz
    exact (costaPlaneLogGradient_differentiableAt (by
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hz)).continuousAt.continuousWithinAt
  exact hc.stronglyMeasurable_of_countable_compl (by simp)

lemma costaPlaneRegularizedLogGradient_radial_factor (t : ℝ) (z : ℂ) (hz : z ≠ 0) :
    costaPlaneRegularizedLogGradient t z =
      (‖z‖ ^ 2 / (t + ‖z‖ ^ 2)) • costaPlaneLogGradient z := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  ext v
  simp only [costaPlaneRegularizedLogGradient, costaPlaneLogGradient,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp

lemma costaPlaneRegularizedLogGradient_norm_le (t : ℝ) (ht : 0 < t) {z : ℂ} (hz : z ≠ 0) :
    ‖costaPlaneRegularizedLogGradient t z‖ ≤ (2 * Real.pi)⁻¹ * ‖z‖⁻¹ := by
  have hs : 0 < t + ‖z‖ ^ 2 := add_pos_of_pos_of_nonneg ht (sq_nonneg ‖z‖)
  have hf0 : 0 ≤ ‖z‖ ^ 2 / (t + ‖z‖ ^ 2) := by positivity
  have hf1 : ‖z‖ ^ 2 / (t + ‖z‖ ^ 2) ≤ 1 := (div_le_one hs).mpr (by linarith)
  rw [costaPlaneRegularizedLogGradient_radial_factor t z hz, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hf0]
  exact (mul_le_of_le_one_left (norm_nonneg _) hf1).trans (costaPlaneLogGradient_norm_le hz)

lemma costaPlaneRegularizedLogGradient_tendsto {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun t : ℝ ↦ costaPlaneRegularizedLogGradient t z)
      (𝓝[>] 0) (𝓝 (costaPlaneLogGradient z)) := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hc : ContinuousAt (fun t : ℝ ↦ ‖z‖ ^ 2 / (t + ‖z‖ ^ 2)) 0 := by
    fun_prop (disch := positivity)
  have h : Tendsto (fun t : ℝ ↦ ‖z‖ ^ 2 / (t + ‖z‖ ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa [pow_ne_zero 2 hn] using (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have hh := h.smul_const (costaPlaneLogGradient z)
  simpa only [one_smul] using hh.congr' (Eventually.of_forall
    (fun t ↦ (costaPlaneRegularizedLogGradient_radial_factor t z hz).symm))

lemma costaPlane_inverse_norm_integrableOn_ball (R : ℝ) :
    IntegrableOn (fun z : ℂ ↦ ‖z‖⁻¹) (Metric.ball 0 R) volume := by
  simpa only [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] using
    costaPlane_ball_rpow_integrable 1 R (by norm_num)

lemma costaPlaneLogGradient_integrableOn_ball (R : ℝ) :
    IntegrableOn costaPlaneLogGradient (Metric.ball 0 R) volume := by
  have hi := (costaPlane_inverse_norm_integrableOn_ball R).const_mul ((2 * Real.pi)⁻¹)
  apply hi.mono' costaPlaneLogGradient_stronglyMeasurable.aestronglyMeasurable
  have hne : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_of_ae hne] with z hz
  exact costaPlaneLogGradient_norm_le hz

lemma costaPlaneRegularizedLogGradient_norm_sub_integral_tendsto (R : ℝ) :
    Tendsto (fun t : ℝ ↦ ∫ z in Metric.ball (0 : ℂ) R,
      ‖costaPlaneRegularizedLogGradient t z - costaPlaneLogGradient z‖) (𝓝[>] 0) (𝓝 0) := by
  have hne : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by simp [ae_iff, measure_singleton]
  have hlim : Tendsto (fun t : ℝ ↦ ∫ z in Metric.ball (0 : ℂ) R,
      ‖costaPlaneRegularizedLogGradient t z - costaPlaneLogGradient z‖)
      (𝓝[>] 0) (𝓝 (∫ _ in Metric.ball (0 : ℂ) R, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z : ℂ ↦ (2 * (2 * Real.pi)⁻¹) * ‖z‖⁻¹)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ((costaPlaneRegularizedLogGradient_continuous t ht).aestronglyMeasurable.sub
        costaPlaneLogGradient_stronglyMeasurable.aestronglyMeasurable).norm
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [ae_restrict_of_ae hne] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have h := norm_sub_le (costaPlaneRegularizedLogGradient t z) (costaPlaneLogGradient z)
      have h₁ := costaPlaneRegularizedLogGradient_norm_le t ht hz
      have h₂ := costaPlaneLogGradient_norm_le hz
      linarith
    · exact (costaPlane_inverse_norm_integrableOn_ball R).const_mul _
    · filter_upwards [ae_restrict_of_ae hne] with z hz
      simpa only [sub_self, norm_zero] using
        ((costaPlaneRegularizedLogGradient_tendsto hz).sub_const (costaPlaneLogGradient z)).norm
  simpa only [integral_zero] using hlim

lemma costaPlaneRegularizedLogPotential_sub_nonneg (t : ℝ) (ht : 0 < t)
    {z : ℂ} (hz : z ≠ 0) : 0 ≤ costaPlaneRegularizedLogPotential t z - costaPlaneLogPotential z := by
  apply sub_nonneg.mpr
  unfold costaPlaneLogPotential costaPlaneRegularizedLogPotential
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.log_le_log (sq_pos_of_pos (norm_pos_iff.mpr hz)) (by linarith)

section WeightedPotential
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma costaPlaneRegularizedLogPotential_weighted_norm_sub_integral_tendsto
    (a : ℂ → F) (ha : Continuous a) (hac : HasCompactSupport a) :
    Tendsto (fun t : ℝ ↦ ∫ z : ℂ,
      ‖(costaPlaneRegularizedLogPotential t z - costaPlaneLogPotential z) • a z‖)
      (𝓝[>] 0) (𝓝 0) := by
  have h := (costaPlaneRegularizedLogPotential_integral_test_tendsto
    (fun z ↦ ‖a z‖) ha.norm hac.norm).sub_const (∫ z : ℂ, costaPlaneLogPotential z * ‖a z‖)
  simp only [sub_self] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hi := costaPlane_continuous_mul_test_integrable _ _
    (costaPlaneRegularizedLogPotential_contDiff t ht).continuous ha.norm hac.norm
  have hj := costaPlaneLogPotential_mul_test_integrable _ ha.norm hac.norm
  rw [← integral_sub hi hj]
  apply integral_congr_ae
  have hne : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with z hz
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (costaPlaneRegularizedLogPotential_sub_nonneg t ht hz)]
  ring

end WeightedPotential
def costaPlaneLocalizedLogGradient (z : ℂ) : ℂ →L[ℝ] ℝ :=
  costaPlaneLogCutoff z • costaPlaneLogGradient z +
    costaPlaneLogPotential z • fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) z

lemma costaPlaneRegularizedLocalLogPotential_fderiv (t : ℝ) (ht : 0 < t) (z : ℂ) :
    fderiv ℝ (costaPlaneRegularizedLocalLogPotential t) z =
      costaPlaneLogCutoff z • costaPlaneRegularizedLogGradient t z +
        costaPlaneRegularizedLogPotential t z • fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) z := by
  unfold costaPlaneRegularizedLocalLogPotential
  rw [fderiv_fun_mul
    ((costaPlaneLogCutoff.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) z)
    ((costaPlaneRegularizedLogPotential_contDiff t ht).differentiable (by simp) z),
    costaPlaneRegularizedLogPotential_fderiv t ht]


lemma costaPlaneRegularizedLogPotential_cutoff_derivative_norm_sub_tendsto :
    Tendsto (fun t : ℝ ↦ ∫ z : ℂ,
      ‖(costaPlaneRegularizedLogPotential t z - costaPlaneLogPotential z) •
        fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) z‖) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ)) :=
    (costaPlaneLogCutoff.contDiff (n := 2)).continuous_fderiv (by norm_num)
  exact costaPlaneRegularizedLogPotential_weighted_norm_sub_integral_tendsto
    (F := ℂ →L[ℝ] ℝ) (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ)) hc
    (costaPlaneLogCutoff.hasCompactSupport.fderiv ℝ)

end SteklovLean.Costa
