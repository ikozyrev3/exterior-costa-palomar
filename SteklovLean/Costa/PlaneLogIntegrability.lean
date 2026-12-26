module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import SteklovLean.Costa.PlaneLogPotential

@[expose] public section

/-! Local Lebesgue integrability at the genuine logarithmic pole. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory InnerProductSpace Laplacian

lemma costaPlane_inverse_norm_locallyIntegrable :
    LocallyIntegrable (fun z : ℂ ↦ ‖z‖⁻¹) volume := by
  apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
    (by norm_num) (by norm_num)
  · exact Filter.Eventually.of_forall (fun z ↦ by
      simp [Real.rpow_neg_one])
  · fun_prop

lemma costaPlane_log_norm_bound (z : ℂ) :
    ‖Real.log ‖z‖‖ ≤ ‖z‖ + ‖z‖⁻¹ := by
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [Real.neg_inv_le_log (norm_nonneg z), norm_nonneg z]
  · linarith [Real.log_le_self (norm_nonneg z), inv_nonneg.mpr (norm_nonneg z)]

lemma costaPlane_log_norm_locallyIntegrable :
    LocallyIntegrable (fun z : ℂ ↦ Real.log ‖z‖) volume := by
  have h := (continuous_norm.locallyIntegrable (μ := (volume : Measure ℂ))).add
    costaPlane_inverse_norm_locallyIntegrable
  apply h.mono ((Real.measurable_log.comp measurable_norm).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun z ↦ by
    simpa only [Function.comp_apply, Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg z)
      (inv_nonneg.mpr (norm_nonneg z)))] using costaPlane_log_norm_bound z)

lemma costaPlaneLogPotential_locallyIntegrable :
    LocallyIntegrable costaPlaneLogPotential volume := by
  have h := costaPlane_log_norm_locallyIntegrable.smul ((2 * Real.pi)⁻¹)
  change LocallyIntegrable (fun z : ℂ ↦ (2 * Real.pi)⁻¹ * Real.log ‖z‖) volume at h
  have heq : costaPlaneLogPotential = (fun z : ℂ ↦ (2 * Real.pi)⁻¹ * Real.log ‖z‖) :=
    funext costaPlaneLogPotential_eq_log_norm
  rw [heq]
  exact h


lemma costaPlaneLogPotential_mul_test_integrable (f : ℂ → ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun z ↦ costaPlaneLogPotential z * f z) volume := by
  simpa only [smul_eq_mul] using
    costaPlaneLogPotential_locallyIntegrable.integrable_smul_right_of_hasCompactSupport hf hfc

lemma costaPlaneLogGradient_locallyIntegrable :
    LocallyIntegrable costaPlaneLogGradient volume := by
  have h := costaPlane_inverse_norm_locallyIntegrable.smul ((2 * Real.pi)⁻¹)
  apply h.mono
  · unfold costaPlaneLogGradient
    fun_prop
  · exact Filter.Eventually.of_forall (fun z ↦ by
      have hc : 0 ≤ (2 * Real.pi)⁻¹ := (inv_pos.mpr Real.two_pi_pos).le
      change ‖costaPlaneLogGradient z‖ ≤ ‖(2 * Real.pi)⁻¹ * ‖z‖⁻¹‖
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (inv_nonneg.mpr (norm_nonneg z)))]
      by_cases hz : z = 0
      · subst z
        simp [costaPlaneLogGradient]
      · exact costaPlaneLogGradient_norm_le hz)

lemma costaPlane_C2_laplacian_continuous (f : ℂ → ℝ) (hf : ContDiff ℝ 2 f) :
    Continuous (laplacian f) := by
  have hd := hf.continuous_iteratedFDeriv'
  have h1 : Continuous (fun z : ℂ ↦ iteratedFDeriv ℝ 2 f z ![1, 1]) :=
    (continuous_eval_const _).comp hd
  have hI : Continuous (fun z : ℂ ↦ iteratedFDeriv ℝ 2 f z ![Complex.I, Complex.I]) :=
    (continuous_eval_const _).comp hd
  simpa only [laplacian_eq_iteratedFDeriv_complexPlane, Pi.add_apply] using! h1.add hI

lemma costaPlane_laplacian_hasCompactSupport (f : ℂ → ℝ) (hf : HasCompactSupport f) :
    HasCompactSupport (laplacian f) := by
  have hd := hf.iteratedFDeriv (𝕜 := ℝ) 2
  have h1 : HasCompactSupport (fun z : ℂ ↦ iteratedFDeriv ℝ 2 f z ![1, 1]) :=
    hd.comp_left (g := fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℂ) ℝ ↦ L ![1, 1]) (by simp)
  have hI : HasCompactSupport (fun z : ℂ ↦ iteratedFDeriv ℝ 2 f z ![Complex.I, Complex.I]) :=
    hd.comp_left (g := fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℂ) ℝ ↦ L ![Complex.I, Complex.I]) (by simp)
  simpa only [laplacian_eq_iteratedFDeriv_complexPlane, Pi.add_apply] using! h1.add hI


end SteklovLean.Costa
