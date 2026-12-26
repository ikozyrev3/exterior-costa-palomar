module

public import SteklovLean.Costa.FourierContinuousRegularity

@[expose] public section

/-! Uniform real Frechet derivative bounds for the actual Costa Fourier
characters, through order two. -/
noncomputable section
namespace SteklovLean.Costa
open Complex
open scoped ContDiff Topology

lemma second_fderiv_exp_realLinear (L : ℂ →L[ℝ] ℂ) (v w z : ℂ) :
    fderiv ℝ (fderiv ℝ (fun a ↦ Complex.exp (L a))) z v w =
      Complex.exp (L z) * L v * L w := by
  have he : fderiv ℝ (fun a ↦ Complex.exp (L a)) = fun a ↦ Complex.exp (L a) • L :=
    funext (fderiv_exp_realLinear L)
  have h := ((L.hasFDerivAt (x := z)).cexp.smul_const L).fderiv
  rw [← he] at h
  simpa [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, mul_assoc] using!
    congrArg (fun D : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) ↦ D v w) h

lemma norm_iteratedFDeriv_two_exp_realLinear (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    ‖iteratedFDeriv ℝ 2 (fun a ↦ Complex.exp (L a)) z‖ ≤
      ‖Complex.exp (L z)‖ * ‖L‖ ^ 2 := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  rw [iteratedFDeriv_two_apply, second_fderiv_exp_realLinear, norm_mul, norm_mul]
  calc
    _ ≤ ‖Complex.exp (L z)‖ * (‖L‖ * ‖m 0‖) * (‖L‖ * ‖m 1‖) := by
      gcongr
      · exact L.le_opNorm (m 0)
      · exact L.le_opNorm (m 1)
    _ = _ := by simp only [Fin.prod_univ_two]; ring

lemma costaFourierPhase_norm_le (n : Fin 2 → ℤ) :
    ‖costaFourierPhase n‖ ≤ 2 * Real.pi * (|(n 0 : ℝ)| + |(n 1 : ℝ)|) := by
  apply (costaFourierPhase n).opNorm_le_bound (by positivity)
  intro z
  have hr := Complex.abs_re_le_norm z
  have hi := Complex.abs_im_le_norm z
  have hb : |(n 0 : ℝ) * z.re + (n 1 : ℝ) * z.im| ≤
      (|(n 0 : ℝ)| + |(n 1 : ℝ)|) * ‖z‖ := by
    calc
      _ ≤ |(n 0 : ℝ) * z.re| + |(n 1 : ℝ) * z.im| := abs_add_le _ _
      _ = |(n 0 : ℝ)| * |z.re| + |(n 1 : ℝ)| * |z.im| := by rw [abs_mul, abs_mul]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hr (abs_nonneg (n 0 : ℝ)),
        mul_le_mul_of_nonneg_left hi (abs_nonneg (n 1 : ℝ))]
  change ‖(2 * Real.pi * I) * (((n 0 : ℝ) * z.re + (n 1 : ℝ) * z.im : ℝ) : ℂ)‖ ≤ _
  rw [norm_mul]
  have he : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_I, mul_one]
    norm_cast
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [he]
  have he2 : ‖(((n 0 : ℝ) * z.re + (n 1 : ℝ) * z.im : ℝ) : ℂ)‖ =
      |(n 0 : ℝ) * z.re + (n 1 : ℝ) * z.im| := by
    norm_cast
  rw [he2]
  nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * Real.pi)]

lemma costaFourierPhase_norm_sq_le (n : Fin 2 → ℤ) :
    ‖costaFourierPhase n‖ ^ 2 ≤ 2 * costaFourierLaplacianEigenvalue n := by
  have h := costaFourierPhase_norm_le n
  have hsq : ‖costaFourierPhase n‖ ^ 2 ≤
      (2 * Real.pi * (|(n 0 : ℝ)| + |(n 1 : ℝ)|)) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
  unfold costaFourierLaplacianEigenvalue
  have hb : (|(n 0 : ℝ)| + |(n 1 : ℝ)|) ^ 2 ≤
      2 * ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) := by
    nlinarith [sq_nonneg (|(n 0 : ℝ)| - |(n 1 : ℝ)|), sq_abs (n 0 : ℝ), sq_abs (n 1 : ℝ)]
  nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg (2 * Real.pi))]

lemma norm_costaComplexFourierCharacter_cover_le_one (n : Fin 2 → ℤ) (z : ℂ) :
    ‖costaComplexFourierCharacter n (costaTorusProjection z)‖ ≤ 1 :=
  ((costaComplexFourierCharacter n).norm_coe_le_norm _).trans
    (costaComplexFourierCharacter_norm_le_one n)

lemma norm_iteratedFDeriv_costaFourier_cover (n : Fin 2 → ℤ) (k : ℕ)
    (hk : (k : ℕ∞) ≤ 2) (z : ℂ) :
    ‖iteratedFDeriv ℝ k (costaComplexFourierCharacter n ∘ costaTorusProjection) z‖ ≤
      1 + 2 * costaFourierLaplacianEigenvalue n := by
  have hN := costaFourierLaplacianEigenvalue_nonneg n
  have hP := costaFourierPhase_norm_sq_le n
  have he : ‖Complex.exp (costaFourierPhase n z)‖ ≤ 1 := by
    have hc := congrFun (costaComplexFourierCharacter_cover_exp n) z
    change costaComplexFourierCharacter n (costaTorusProjection z) =
      Complex.exp (costaFourierPhase n z) at hc
    rw [← hc]
    exact norm_costaComplexFourierCharacter_cover_le_one n z
  have hk' : k ≤ 2 := by exact_mod_cast hk
  interval_cases k
  · rw [norm_iteratedFDeriv_zero]
    exact (norm_costaComplexFourierCharacter_cover_le_one n z).trans (by linarith)
  · rw [norm_iteratedFDeriv_one, costaComplexFourierCharacter_cover_exp,
      fderiv_exp_realLinear, norm_smul]
    have hb := mul_le_mul_of_nonneg_right he (norm_nonneg (costaFourierPhase n))
    nlinarith [sq_nonneg (‖costaFourierPhase n‖ - 1)]
  · rw [costaComplexFourierCharacter_cover_exp]
    have h := norm_iteratedFDeriv_two_exp_realLinear (costaFourierPhase n) z
    have hb := mul_le_mul_of_nonneg_right he (sq_nonneg ‖costaFourierPhase n‖)
    nlinarith

lemma norm_iteratedFDeriv_smul_costaFourier_cover (c : ℂ) (n : Fin 2 → ℤ)
    (k : ℕ) (hk : (k : ℕ∞) ≤ 2) (z : ℂ) :
    ‖iteratedFDeriv ℝ k (fun w ↦ c • costaComplexFourierCharacter n (costaTorusProjection w)) z‖ ≤
      (1 + 2 * costaFourierLaplacianEigenvalue n) * ‖c‖ := by
  have hc : ContDiffAt ℝ k (costaComplexFourierCharacter n ∘ costaTorusProjection) z :=
    ((contDiff_costaComplexFourierCharacter_cover n).of_le (by simp)).contDiffAt
  change ‖iteratedFDeriv ℝ k (c • (costaComplexFourierCharacter n ∘ costaTorusProjection)) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (a := c) hc, norm_smul]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_costaFourier_cover n k hk z) (norm_nonneg c)

end SteklovLean.Costa
