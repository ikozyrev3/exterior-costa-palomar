module

public import SteklovLean.Costa.HaarConstantProjection
public import SteklovLean.Costa.HaarLaplacianResolvent

@[expose] public section

/-! The actual unit-shift Laplacian resolvent is a strict contraction after
removing the constant mode. -/
noncomputable section
namespace SteklovLean.Costa
open scoped ENNReal

lemma int_cast_sq_ge_one_of_ne_zero (m : ℤ) (hm : m ≠ 0) : 1 ≤ (m : ℝ) ^ 2 := by
  have hz : m ≤ -1 ∨ 1 ≤ m := by omega
  rcases hz with hz | hz
  · have hr : (m : ℝ) ≤ -1 := by exact_mod_cast hz
    nlinarith
  · have hr : 1 ≤ (m : ℝ) := by exact_mod_cast hz
    nlinarith

lemma costaFourierLaplacianEigenvalue_gap (n : Fin 2 → ℤ) (hn : n ≠ 0) :
    1 ≤ costaFourierLaplacianEigenvalue n := by
  have hc : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  have hs : 1 ≤ (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 := by
    by_cases h0 : n 0 = 0
    · have h1 : n 1 ≠ 0 := by intro h1; apply hn; funext j; fin_cases j <;> simp [h0, h1]
      nlinarith [int_cast_sq_ge_one_of_ne_zero (n 1) h1, sq_nonneg (n 0 : ℝ)]
    · nlinarith [int_cast_sq_ge_one_of_ne_zero (n 0) h0, sq_nonneg (n 1 : ℝ)]
  apply hc.trans
  change (2 * Real.pi) ^ 2 ≤ (2 * Real.pi) ^ 2 * ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (sq_nonneg (2 * Real.pi))

abbrev costaLaplacianUnitResolvent := costaHaarLaplacianResolvent 1 zero_lt_one

lemma costaLaplacianUnitResolvent_fourier (f : CostaTorusHaarL2) (n : Fin 2 → ℤ) :
    ((1 + costaFourierLaplacianEigenvalue n : ℝ) : ℂ) *
      costaRealHaarFourierCoefficients (costaLaplacianUnitResolvent f) n =
        costaRealHaarFourierCoefficients f n := by
  obtain ⟨u, hu, hsol⟩ := costaHaarLaplacianResolvent_solves 1 zero_lt_one f
  have h := congrArg (fun g ↦ costaRealHaarFourierCoefficients g n) hsol
  simp only [one_smul, map_sub] at h
  change costaRealHaarFourierCoefficients (u : CostaTorusHaarL2) n -
    costaRealHaarFourierCoefficients (costaHaarLaplacianClosedRealization u) n = _ at h
  rw [costaHaarLaplacianClosed_fourierCoefficients u n, hu] at h
  calc
    _ = costaRealHaarFourierCoefficients (costaLaplacianUnitResolvent f) n -
        -(costaFourierLaplacianEigenvalue n : ℂ) *
          costaRealHaarFourierCoefficients (costaLaplacianUnitResolvent f) n := by
      push_cast
      ring
    _ = _ := h

lemma costaLaplacianUnitResolvent_fourier_zero (f : CostaTorusHaarL2) :
    costaRealHaarFourierCoefficients (costaLaplacianUnitResolvent f) 0 =
      costaRealHaarFourierCoefficients f 0 := by
  simpa [costaFourierLaplacianEigenvalue] using costaLaplacianUnitResolvent_fourier f 0

def costaCenteredLaplacianResolvent : CostaTorusHaarL2 →L[ℝ] CostaTorusHaarL2 :=
  costaLaplacianUnitResolvent - costaHaarConstantProjection

lemma costaCenteredLaplacianResolvent_fourier (f : CostaTorusHaarL2) (n : Fin 2 → ℤ) :
    costaRealHaarFourierCoefficients (costaCenteredLaplacianResolvent f) n =
      if n = 0 then 0 else costaRealHaarFourierCoefficients (costaLaplacianUnitResolvent f) n := by
  change costaRealHaarFourierCoefficients (costaLaplacianUnitResolvent f - costaHaarConstantProjection f) n = _
  rw [map_sub]
  change costaRealHaarFourierCoefficients (costaLaplacianUnitResolvent f) n -
    costaRealHaarFourierCoefficients (costaHaarConstantProjection f) n = _
  rw [costaHaarConstantProjection_fourier]
  split_ifs with hn
  · subst n; rw [costaLaplacianUnitResolvent_fourier_zero, sub_self]
  · simp

lemma costaCenteredLaplacianResolvent_mean_zero (f : CostaTorusHaarL2) :
    costaHaarMean (costaCenteredLaplacianResolvent f) = 0 := by
  rw [costaHaarMean_apply, costaCenteredLaplacianResolvent_fourier]
  simp

lemma costaCenteredLaplacianResolvent_coefficient_bound (f : CostaTorusHaarL2) (n : Fin 2 → ℤ) :
    ‖costaRealHaarFourierCoefficients (costaCenteredLaplacianResolvent f) n‖ ≤
      (1 / 2 : ℝ) * ‖costaRealHaarFourierCoefficients f n‖ := by
  rw [costaCenteredLaplacianResolvent_fourier]
  split_ifs with hn
  · simp
  · have h := congrArg norm (costaLaplacianUnitResolvent_fourier f n)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by have := costaFourierLaplacianEigenvalue_nonneg n; positivity)] at h
    have hp := costaFourierLaplacianEigenvalue_gap n hn
    nlinarith [norm_nonneg (costaRealHaarFourierCoefficients (costaLaplacianUnitResolvent f) n)]

lemma costaCenteredLaplacianResolvent_norm_bound (f : CostaTorusHaarL2) :
    ‖costaCenteredLaplacianResolvent f‖ ≤ (1 / 2 : ℝ) * ‖f‖ := by
  have h : ‖costaRealHaarFourierCoefficients (costaCenteredLaplacianResolvent f)‖ ≤
      ‖(1 / 2 : ℝ) • costaRealHaarFourierCoefficients f‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro n
    change ‖costaRealHaarFourierCoefficients (costaCenteredLaplacianResolvent f) n‖ ≤
      ‖(1 / 2 : ℝ) • costaRealHaarFourierCoefficients f n‖
    simpa only [norm_smul, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num] using
      costaCenteredLaplacianResolvent_coefficient_bound f n
  simpa only [norm_smul, costaRealHaarFourierCoefficients_norm,
    show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num] using h

lemma costaCenteredLaplacianResolvent_opNorm_bound : ‖costaCenteredLaplacianResolvent‖ ≤ 1 / 2 :=
  costaCenteredLaplacianResolvent.opNorm_le_bound (by norm_num) costaCenteredLaplacianResolvent_norm_bound

lemma costaCenteredLaplacianResolvent_norm_lt_one : ‖costaCenteredLaplacianResolvent‖ < 1 :=
  costaCenteredLaplacianResolvent_opNorm_bound.trans_lt (by norm_num)

end SteklovLean.Costa
