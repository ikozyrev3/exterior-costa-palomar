module

public import SteklovLean.Costa.PlaneLogGradientRegularization

@[expose] public section

/-! Global L1 convergence of actual localized logarithmic gradients. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology ContDiff

lemma costaPlaneLogCutoff_norm_le_one (z : ℂ) : ‖costaPlaneLogCutoff z‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg costaPlaneLogCutoff.nonneg]
  exact costaPlaneLogCutoff.le_one

lemma costaPlaneLogCutoff_gradient_sub_integrable (t : ℝ) (ht : 0 < t) :
    Integrable (fun z : ℂ ↦ costaPlaneLogCutoff z •
      (costaPlaneRegularizedLogGradient t z - costaPlaneLogGradient z)) volume :=
  ((costaPlaneRegularizedLogGradient_continuous t ht).locallyIntegrable.sub
    costaPlaneLogGradient_locallyIntegrable).integrable_smul_left_of_hasCompactSupport
      (costaPlaneLogCutoff.contDiff (n := 2)).continuous costaPlaneLogCutoff.hasCompactSupport

lemma costaPlaneLogCutoff_gradient_sub_norm_integral_le (t : ℝ) (ht : 0 < t) :
    (∫ z : ℂ, ‖costaPlaneLogCutoff z •
      (costaPlaneRegularizedLogGradient t z - costaPlaneLogGradient z)‖) ≤
      ∫ z in Metric.ball (0 : ℂ) 1, ‖costaPlaneRegularizedLogGradient t z - costaPlaneLogGradient z‖ := by
  have he : (∫ z in Metric.ball (0 : ℂ) 1, ‖costaPlaneLogCutoff z •
      (costaPlaneRegularizedLogGradient t z - costaPlaneLogGradient z)‖) =
      ∫ z : ℂ, ‖costaPlaneLogCutoff z •
        (costaPlaneRegularizedLogGradient t z - costaPlaneLogGradient z)‖ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hn : 1 ≤ ‖z‖ := by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hz
    have hχ : costaPlaneLogCutoff z = 0 := costaPlaneLogCutoff.zero_of_le_dist (by
      simp only [dist_zero_right]
      change 1 / 4 ≤ ‖z‖
      linarith)
    simp [hχ]
  rw [← he]
  have hr : IntegrableOn (costaPlaneRegularizedLogGradient t) (Metric.ball (0 : ℂ) 1) volume :=
    ((costaPlaneRegularizedLogGradient_continuous t ht).locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall (0 : ℂ) 1)).mono_set Metric.ball_subset_closedBall
  apply integral_mono_ae (costaPlaneLogCutoff_gradient_sub_integrable t ht).norm.integrableOn
    (hr.sub (costaPlaneLogGradient_integrableOn_ball 1)).norm
  filter_upwards [] with z
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (costaPlaneLogCutoff_norm_le_one z)

lemma costaPlaneLogCutoff_gradient_sub_norm_integral_tendsto :
    Tendsto (fun t : ℝ ↦ ∫ z : ℂ, ‖costaPlaneLogCutoff z •
      (costaPlaneRegularizedLogGradient t z - costaPlaneLogGradient z)‖) (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun t ↦ integral_nonneg (fun _ ↦ norm_nonneg _)))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact costaPlaneLogCutoff_gradient_sub_norm_integral_le t ht
  · exact costaPlaneRegularizedLogGradient_norm_sub_integral_tendsto 1

lemma costaPlaneLocalizedLogGradient_integrable : Integrable costaPlaneLocalizedLogGradient volume := by
  have hi := costaPlaneLogGradient_locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    (costaPlaneLogCutoff.contDiff (n := 2)).continuous costaPlaneLogCutoff.hasCompactSupport
  have hj := costaPlaneLogPotential_locallyIntegrable.integrable_smul_right_of_hasCompactSupport
    ((costaPlaneLogCutoff.contDiff (n := 2)).continuous_fderiv (by norm_num))
    (costaPlaneLogCutoff.hasCompactSupport.fderiv ℝ)
  exact hi.add hj

lemma costaPlaneRegularizedLocalLogPotential_fderiv_integrable (t : ℝ) (ht : 0 < t) :
    Integrable (fderiv ℝ (costaPlaneRegularizedLocalLogPotential t)) volume :=
  ((costaPlaneRegularizedLocalLogPotential_contDiff t ht).continuous_fderiv (by simp)).integrable_of_hasCompactSupport
    ((costaPlaneRegularizedLocalLogPotential_hasCompactSupport t).fderiv ℝ)

lemma costaPlaneLocalizedLogGradient_norm_sub_integral_le (t : ℝ) (ht : 0 < t) :
    (∫ z : ℂ, ‖fderiv ℝ (costaPlaneRegularizedLocalLogPotential t) z - costaPlaneLocalizedLogGradient z‖) ≤
      (∫ z : ℂ, ‖costaPlaneLogCutoff z • (costaPlaneRegularizedLogGradient t z - costaPlaneLogGradient z)‖) +
        ∫ z : ℂ, ‖(costaPlaneRegularizedLogPotential t z - costaPlaneLogPotential z) •
          fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) z‖ := by
  have hi := costaPlaneLogCutoff_gradient_sub_integrable t ht
  have hj := ((costaPlaneRegularizedLogPotential_contDiff t ht).continuous.locallyIntegrable.sub
    costaPlaneLogPotential_locallyIntegrable).integrable_smul_right_of_hasCompactSupport
      ((costaPlaneLogCutoff.contDiff (n := 2)).continuous_fderiv (by norm_num))
      (costaPlaneLogCutoff.hasCompactSupport.fderiv ℝ)
  change Integrable (fun z : ℂ ↦ (costaPlaneRegularizedLogPotential t z - costaPlaneLogPotential z) •
    fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) z) volume at hj
  rw [← integral_add hi.norm hj.norm]
  apply integral_mono_ae ((costaPlaneRegularizedLocalLogPotential_fderiv_integrable t ht).sub
    costaPlaneLocalizedLogGradient_integrable).norm (hi.norm.add hj.norm)
  filter_upwards [] with z
  have he : fderiv ℝ (costaPlaneRegularizedLocalLogPotential t) z - costaPlaneLocalizedLogGradient z =
      costaPlaneLogCutoff z • (costaPlaneRegularizedLogGradient t z - costaPlaneLogGradient z) +
        (costaPlaneRegularizedLogPotential t z - costaPlaneLogPotential z) •
          fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) z := by
    rw [costaPlaneRegularizedLocalLogPotential_fderiv t ht]
    unfold costaPlaneLocalizedLogGradient
    simp only [smul_sub, sub_smul]
    abel
  change ‖fderiv ℝ (costaPlaneRegularizedLocalLogPotential t) z - costaPlaneLocalizedLogGradient z‖ ≤
    ‖costaPlaneLogCutoff z • (costaPlaneRegularizedLogGradient t z - costaPlaneLogGradient z)‖ +
      ‖(costaPlaneRegularizedLogPotential t z - costaPlaneLogPotential z) •
        fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) z‖
  rw [he]
  exact norm_add_le _ _

lemma costaPlaneLocalizedLogGradient_norm_sub_integral_tendsto :
    Tendsto (fun t : ℝ ↦ ∫ z : ℂ,
      ‖fderiv ℝ (costaPlaneRegularizedLocalLogPotential t) z - costaPlaneLocalizedLogGradient z‖)
      (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun t ↦ integral_nonneg (fun _ ↦ norm_nonneg _)))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact costaPlaneLocalizedLogGradient_norm_sub_integral_le t ht
  · simpa only [zero_add] using costaPlaneLogCutoff_gradient_sub_norm_integral_tendsto.add
      costaPlaneRegularizedLogPotential_cutoff_derivative_norm_sub_tendsto

end SteklovLean.Costa
