module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Costa.SmoothLogCutoff

@[expose] public section

/-!
# Cutoffs of small energy at a point of the plane
-/

noncomputable section
namespace SteklovLean.Costa
open Filter Set Metric MeasureTheory Topology
open scoped ContDiff

theorem logCutoffProfile_mem (δ r : ℝ) : 0 ≤ costaIndexSmoothLogCutoffProfile δ r ∧
    costaIndexSmoothLogCutoffProfile δ r ≤ 1 := by
  unfold costaIndexSmoothLogCutoffProfile
  split
  · norm_num
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The derivative of the profile vanishes off the transition interval. -/
theorem logCutoffProfile_deriv_zero {δ r : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    (hr : ¬ (δ^2 < r ∧ r < δ)) : deriv (costaIndexSmoothLogCutoffProfile δ) r = 0 := by
  rcases not_and_or.mp hr with h | h
  · have h0 := costaIndexSmoothLogCutoffProfile_zero_of_le_inner δ hδ h1 (not_lt.mp h)
    exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => by
      rw [h0]; exact (logCutoffProfile_mem δ x).1)
  · have h0 := costaIndexSmoothLogCutoffProfile_one_of_outer_le δ hδ h1 (not_lt.mp h)
    exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun x => by
      rw [h0]; exact (logCutoffProfile_mem δ x).2)

/-- **Points have zero capacity in the plane**, with smooth cutoffs. -/
theorem exists_small_energy_cutoff {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ χ =ᶠ[𝓝 0] (fun _ => 0) ∧
      (∀ z, r ≤ ‖z‖ → χ z = 1) ∧ Integrable (fun z => ‖fderiv ℝ χ z‖^2) ∧
      ∫ z, ‖fderiv ℝ χ z‖^2 < η := by
  obtain ⟨C, hC0, hC⟩ := exists_smoothTransition_deriv_bound
  have hlim : Tendsto (fun δ : ℝ => (2 * Real.pi * C^2) * (1 / Real.log (1 / δ))) (𝓝[>] 0)
      (𝓝 0) := by
    simpa using costaIndexLogCutoff_radial_energy_tendsto_zero.const_mul (2 * Real.pi * C^2)
  obtain ⟨δ, hδ, hδr, h1, hsmall⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ δ < 1 ∧
      (2 * Real.pi * C^2) * (1 / Real.log (1 / δ)) < η := by
    have a1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    have a2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < r := nhdsWithin_le_nhds (Iio_mem_nhds hr)
    have a3 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    have h := (hlim.eventually (gt_mem_nhds hη)).and (a1.and (a2.and a3))
    obtain ⟨δ, a, b, c, d⟩ := h.exists
    exact ⟨δ, b, c, d, a⟩
  let f := costaIndexSmoothLogCutoffProfile δ
  have hf : ContDiff ℝ ∞ f := costaIndexSmoothLogCutoffProfile_contDiff δ hδ h1
  have hf0 : ∀ t, t ≤ δ^2 → f t = 0 := fun t ht =>
    costaIndexSmoothLogCutoffProfile_zero_of_le_inner δ hδ h1 ht
  have hf1 : ∀ t, δ ≤ t → f t = 1 := fun t ht =>
    costaIndexSmoothLogCutoffProfile_one_of_outer_le δ hδ h1 ht
  let χ : ℂ → ℝ := fun z => f ‖z‖
  have hz : χ =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [ball_mem_nhds (0:ℂ) (show 0 < δ^2 by positivity)] with z hz
    exact hf0 _ (mem_ball_zero_iff.mp hz).le
  have hχ : ContDiff ℝ ∞ χ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases h : z = 0
    · rw [h]; exact contDiffAt_const.congr_of_eventuallyEq hz
    · exact hf.contDiffAt.comp z (contDiffAt_norm ℝ h)
  have hbound (z : ℂ) : ‖fderiv ℝ χ z‖ ≤ |deriv f ‖z‖| := by
    by_cases h : z = 0
    · rw [h, hz.fderiv_eq]; simp
    · have h2 := (hf.differentiable (by simp) ‖z‖).hasDerivAt.comp_hasFDerivAt z
        ((contDiffAt_norm ℝ h).differentiableAt (n := 1) (by norm_num)).hasFDerivAt
      have h3 : fderiv ℝ χ z = deriv f ‖z‖ • fderiv ℝ (fun x : ℂ => ‖x‖) z := h2.fderiv
      rw [h3, norm_smul, Real.norm_eq_abs]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := z) (lipschitzWith_one_norm (E := ℂ))
  let g : ℝ → ℝ := fun t => (deriv f t)^2
  have hg : Continuous g := (hf.continuous_deriv (by simp)).pow 2
  have hg0 : ∀ t, ¬ (δ^2 < t ∧ t < δ) → g t = 0 := fun t ht => by
    simp [g, f, logCutoffProfile_deriv_zero hδ h1 ht]
  have hGi : Integrable (fun z : ℂ => g ‖z‖) := by
    refine (hg.comp continuous_norm).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0:ℂ) δ) fun z hz => ?_
    refine hg0 _ fun h => hz ?_
    exact mem_closedBall_zero_iff.mpr h.2.le
  have hle (z : ℂ) : ‖fderiv ℝ χ z‖^2 ≤ g ‖z‖ := by
    simpa [g, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hbound z) 2
  have hi : Integrable (fun z => ‖fderiv ℝ χ z‖^2) :=
    hGi.mono' ((hχ.continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (by positivity)]; exact hle z)
  refine ⟨χ, hχ, fun z => logCutoffProfile_mem δ _, hz,
    fun z h => hf1 _ (hδr.le.trans h), hi, ?_⟩
  have hpolar : ∫ z : ℂ, g ‖z‖ = 2 * Real.pi * ∫ t in Ioi (0:ℝ), t * g t := by
    have h := integral_fun_norm_addHaar (volume : Measure ℂ) g
    rw [h, Complex.finrank_real_complex, measureReal_def, Complex.volume_ball]
    simp [mul_assoc]
  have hδ2 : δ^2 < δ := by nlinarith
  have hrad : ∫ t in Ioi (0:ℝ), t * g t ≤ C^2 * (1 / Real.log (1/δ)) := by
    have e : ∫ t in Ioi (0:ℝ), t * g t = ∫ t in Ioc (δ^2) δ, t * g t := by
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun t ht => (show (0:ℝ) < δ^2 by positivity).trans ht.1) ?_)
      intro t ht
      rw [hg0 t fun h => ht.2 ⟨h.1, h.2.le⟩, mul_zero]
    rw [e, ← intervalIntegral.integral_of_le hδ2.le,
      ← costaIndexLogCutoff_radial_energy δ hδ h1, ← intervalIntegral.integral_const_mul]
    have hlog : Real.log (1/δ) ≠ 0 := (Real.log_pos ((one_lt_div hδ).mpr h1)).ne'
    refine intervalIntegral.integral_mono_on hδ2.le
      ((continuous_id.mul hg).intervalIntegrable _ _) ?_ ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hδ2.le]
      intro t ht
      have ht0 : t ≠ 0 := ((show (0:ℝ) < δ^2 by positivity).trans_le ht.1).ne'
      have : t * Real.log (1/δ) ≠ 0 := mul_ne_zero ht0 hlog
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    · intro t ht
      have ht0 : 0 < t := (show (0:ℝ) < δ^2 by positivity).trans_le ht.1
      by_cases h : δ^2 < t ∧ t < δ
      · have h2 := costaIndexSmoothLogCutoffProfile_deriv_norm_bound δ t C hδ h1 hC0 hC h.1 h.2
        have h3 : g t ≤ (C * (1 / (t * Real.log (1/δ))))^2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) h2 2
          simpa [g, f] using this
        calc t * g t ≤ t * (C * (1 / (t * Real.log (1/δ))))^2 :=
              mul_le_mul_of_nonneg_left h3 ht0.le
          _ = _ := by ring
      · rw [hg0 t h, mul_zero]; positivity
  calc ∫ z, ‖fderiv ℝ χ z‖^2 ≤ ∫ z : ℂ, g ‖z‖ := integral_mono hi hGi hle
    _ = 2 * Real.pi * ∫ t in Ioi (0:ℝ), t * g t := hpolar
    _ ≤ 2 * Real.pi * (C^2 * (1 / Real.log (1/δ))) :=
        mul_le_mul_of_nonneg_left hrad (by positivity)
    _ = (2 * Real.pi * C^2) * (1 / Real.log (1/δ)) := by ring
    _ < η := hsmall

end SteklovLean.Costa
