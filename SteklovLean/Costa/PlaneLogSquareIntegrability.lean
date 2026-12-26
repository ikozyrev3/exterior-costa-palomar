module

public import SteklovLean.Costa.TorusHaarPairings

@[expose] public section

/-! Square integrability of the genuine localized and periodic logarithmic singularity. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter

lemma costaReal_log_sq_bound (r : ℝ) (hr : 0 ≤ r) :
    (Real.log r) ^ 2 ≤ 4 * r⁻¹ + r ^ 2 := by
  by_cases hr0 : r = 0
  · subst r
    simp
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  by_cases hr1 : r ≤ 1
  · have hl : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr hr1)
    have hs := Real.neg_inv_le_log (Real.sqrt_nonneg r)
    rw [Real.log_sqrt hr] at hs
    have hb : -Real.log r ≤ 2 * (Real.sqrt r)⁻¹ := by linarith
    have hsq := pow_le_pow_left₀ hl hb 2
    have he : (Real.log r) ^ 2 ≤ 4 * r⁻¹ := by
      simpa only [neg_sq, mul_pow, inv_pow, Real.sq_sqrt hr, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq
    exact he.trans (le_add_of_nonneg_right (sq_nonneg r))
  · have hl : 0 ≤ Real.log r := Real.log_nonneg (le_of_not_ge hr1)
    have hs := pow_le_pow_left₀ hl (Real.log_le_self hr) 2
    exact hs.trans (le_add_of_nonneg_left (by positivity))

lemma costaPlane_log_norm_sq_locallyIntegrable :
    LocallyIntegrable (fun z : ℂ ↦ (Real.log ‖z‖) ^ 2) volume := by
  have h := (costaPlane_inverse_norm_locallyIntegrable.smul (4 : ℝ)).add
    ((continuous_norm.pow 2).locallyIntegrable (μ := (volume : Measure ℂ)))
  apply h.mono (((Real.measurable_log.comp measurable_norm).pow_const 2).aestronglyMeasurable)
  exact Eventually.of_forall (fun z ↦ by
    change ‖(Real.log ‖z‖) ^ 2‖ ≤ ‖4 * ‖z‖⁻¹ + ‖z‖ ^ 2‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (by positivity)]
    exact costaReal_log_sq_bound _ (norm_nonneg z))

lemma costaPlaneLogPotential_sq_locallyIntegrable :
    LocallyIntegrable (fun z : ℂ ↦ costaPlaneLogPotential z ^ 2) volume := by
  have h := costaPlane_log_norm_sq_locallyIntegrable.smul (((2 * Real.pi)⁻¹) ^ 2)
  convert! h using 1
  funext z
  simp only [Pi.smul_apply, smul_eq_mul, costaPlaneLogPotential_eq_log_norm, mul_pow]

lemma costaPlaneLocalizedLogPotential_sq_integrable :
    Integrable (fun z : ℂ ↦ costaPlaneLocalizedLogPotential z ^ 2) volume := by
  have hc : Continuous (fun z : ℂ ↦ costaPlaneLogCutoff z ^ 2) :=
    (costaPlaneLogCutoff.contDiff (n := 2)).continuous.pow 2
  have hs : HasCompactSupport (fun z : ℂ ↦ costaPlaneLogCutoff z ^ 2) :=
    costaPlaneLogCutoff.hasCompactSupport.comp_left (g := fun r : ℝ ↦ r ^ 2) (by simp)
  have h := costaPlaneLogPotential_sq_locallyIntegrable.integrable_smul_left_of_hasCompactSupport hc hs
  convert! h using 1
  funext z
  simp only [smul_eq_mul, costaPlaneLocalizedLogPotential, mul_pow]

lemma costaTorusLocalLogPotential_sq_integrable :
    Integrable (fun q ↦ costaTorusLocalLogPotential q ^ 2) costaTorusHaarProbability := by
  rw [costaTorusHaar_integrable_iff_fundamentalCell _ (-(1 / 2))]
  apply costaPlaneLocalizedLogPotential_sq_integrable.integrableOn.congr_fun _
    (costaPlaneFundamentalCell_measurable _)
  intro z hz
  dsimp only
  rw [costaTorusLocalLogPotential_coe]
  have h := costaLatticePeriodization_eq_on_centered_cell costaPlaneLocalizedLogPotential
    (fun w hw ↦ costaPlaneLocalizedLogPotential_zero_outside w hw.le) z hz
  rw [show costaPeriodicLogPotentialCover z = costaPlaneLocalizedLogPotential z from h]

lemma costaTorusLocalLogPotential_memLp_two :
    MemLp costaTorusLocalLogPotential 2 costaTorusHaarProbability :=
  (memLp_two_iff_integrable_sq costaTorusLocalLogPotential_integrable.aestronglyMeasurable).mpr
    costaTorusLocalLogPotential_sq_integrable

end SteklovLean.Costa
