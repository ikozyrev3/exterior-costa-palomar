module

public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Costa.FourierContinuousRegularity

@[expose] public section

/-! Fractional spectral summability on the genuine two-dimensional Costa torus. -/
noncomputable section
namespace SteklovLean.Costa
open Filter
open scoped ENNReal

lemma summable_int_one_add_sq_rpow (p : ℝ) (hp : 1 < p) :
    Summable (fun m : ℤ ↦ (1 + (m : ℝ) ^ 2) ^ (-p / 2)) := by
  apply (Real.summable_abs_int_rpow hp).of_norm_bounded_eventually
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with m hm
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  calc
    _ ≤ ((m : ℝ) ^ 2) ^ (-p / 2) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_ne_zero hmR) (by linarith) (by linarith)
    _ = |(m : ℝ)| ^ (-p) := by
      rw [← sq_abs (m : ℝ), ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
      congr 1
      ring

lemma costaFourier_fractional_weight_le_product (p : ℝ) (hp : 0 ≤ p) (n : Fin 2 → ℤ) :
    (1 + costaFourierLaplacianEigenvalue n) ^ (-p) ≤
      (1 + (n 0 : ℝ) ^ 2) ^ (-p / 2) * (1 + (n 1 : ℝ) ^ 2) ^ (-p / 2) := by
  have h := Real.rpow_le_rpow (sq_nonneg _) (costaFourier_unitShift_inv_sq_le_product n)
    (show 0 ≤ p / 2 by linarith)
  have hb : 0 < 1 + costaFourierLaplacianEigenvalue n := by
    have := costaFourierLaplacianEigenvalue_nonneg n
    positivity
  have hi : 0 ≤ (1 + costaFourierLaplacianEigenvalue n)⁻¹ := by positivity
  rw [← Real.rpow_two, ← Real.rpow_mul hi, Real.inv_rpow hb.le,
    Real.mul_rpow (by positivity : 0 ≤ (1 + (n 0 : ℝ) ^ 2)⁻¹)
      (by positivity : 0 ≤ (1 + (n 1 : ℝ) ^ 2)⁻¹),
    Real.inv_rpow (by positivity : 0 ≤ 1 + (n 0 : ℝ) ^ 2),
    Real.inv_rpow (by positivity : 0 ≤ 1 + (n 1 : ℝ) ^ 2)] at h
  simpa only [show 2 * (p / 2) = p by ring, neg_div, Real.rpow_neg hb.le,
    Real.rpow_neg (by positivity : 0 ≤ 1 + (n 0 : ℝ) ^ 2),
    Real.rpow_neg (by positivity : 0 ≤ 1 + (n 1 : ℝ) ^ 2)] using h

lemma summable_costaFourier_fractional_weight (p : ℝ) (hp : 1 < p) :
    Summable (fun n : Fin 2 → ℤ ↦ (1 + costaFourierLaplacianEigenvalue n) ^ (-p)) := by
  have hs := summable_int_one_add_sq_rpow p hp
  have hprod := hs.mul_of_nonneg hs (fun _ ↦ Real.rpow_nonneg (by positivity) _)
    (fun _ ↦ Real.rpow_nonneg (by positivity) _)
  have h := (finTwoArrowEquiv ℤ).summable_iff.mpr hprod
  exact Summable.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (by
    have := costaFourierLaplacianEigenvalue_nonneg n
    positivity) _) (costaFourier_fractional_weight_le_product p (by linarith)) h

lemma memℓp_costaFourier_fractional_weight (β : ℝ) (hβ : β < 1) :
    Memℓp (fun n : Fin 2 → ℤ ↦
      (((1 + costaFourierLaplacianEigenvalue n) ^ (β / 2 - 1) : ℝ) : ℂ)) 2 := by
  apply memℓp_gen
  have hs := summable_costaFourier_fractional_weight (2 - β) (by linarith)
  apply hs.congr
  intro n
  have hb : 0 ≤ 1 + costaFourierLaplacianEigenvalue n := by
    have := costaFourierLaplacianEigenvalue_nonneg n
    positivity
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hb _),
    ← Real.rpow_mul hb]
  congr 1
  norm_num
  ring


set_option backward.isDefEq.respectTransparency false in
lemma summable_costaClosedDomain_fractional_coefficients (β : ℝ) (hβ : β < 1)
    (u : CostaTorusHaarL2) (hu : u ∈ costaHaarLaplacianClosedRealization.domain) :
    Summable (fun n : Fin 2 → ℤ ↦ ‖costaRealHaarFourierCoefficients u n‖ *
      (1 + costaFourierLaplacianEigenvalue n) ^ (β / 2)) := by
  let b : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 := ⟨_, memℓp_costaRealFourier_unitShift u hu⟩
  let w : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 := ⟨_, memℓp_costaFourier_fractional_weight β hβ⟩
  have h := lp.summable_mul (p := 2) (q := 2)
    (by simpa using Real.HolderConjugate.two_two) b w
  convert! h using 1
  funext n
  have hp : 0 < 1 + costaFourierLaplacianEigenvalue n :=
    add_pos_of_pos_of_nonneg zero_lt_one (costaFourierLaplacianEigenvalue_nonneg n)
  change ‖costaRealHaarFourierCoefficients u n‖ *
      (1 + costaFourierLaplacianEigenvalue n) ^ (β / 2) =
    ‖((1 + costaFourierLaplacianEigenvalue n : ℝ) : ℂ) * costaRealHaarFourierCoefficients u n‖ *
      ‖(((1 + costaFourierLaplacianEigenvalue n) ^ (β / 2 - 1) : ℝ) : ℂ)‖
  rw [norm_mul, Complex.norm_real, Complex.norm_real]
  simp only [Real.norm_eq_abs]
  rw [abs_of_pos hp, abs_of_pos (Real.rpow_pos_of_pos hp _)]
  have he : (1 + costaFourierLaplacianEigenvalue n) ^ (β / 2) =
      (1 + costaFourierLaplacianEigenvalue n) *
        (1 + costaFourierLaplacianEigenvalue n) ^ (β / 2 - 1) := by
    calc
      _ = (1 + costaFourierLaplacianEigenvalue n) ^ (1 + (β / 2 - 1)) := by congr 1; ring
      _ = (1 + costaFourierLaplacianEigenvalue n) ^ (1 : ℝ) *
          (1 + costaFourierLaplacianEigenvalue n) ^ (β / 2 - 1) := Real.rpow_add hp _ _
      _ = _ := by rw [Real.rpow_one]
  rw [he]
  ring


end SteklovLean.Costa
