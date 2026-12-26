module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Tactic

@[expose] public section

/-! # Actual Haar Fourier coefficients under a circle symmetry -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory AddCircle
open scoped ComplexConjugate

lemma fourier_argument_add {T : ℝ} (n : ℤ) (x y : AddCircle T) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- An eigenfunction of translation has Fourier support only in matching
characters. Both sides use Mathlib's actual normalized Haar coefficient. -/
lemma fourierCoeff_translation_eigen {T : ℝ} [Fact (0 < T)]
    (f : AddCircle T → ℂ) (a : AddCircle T) (c : ℂ)
    (hf : ∀ x, f (x + a) = c * f x) (n : ℤ) :
    (fourier (-n) a * c - 1) * fourierCoeff f n = 0 := by
  have h := integral_add_right_eq_self (μ := (haarAddCircle : Measure (AddCircle T)))
    (fun x ↦ fourier (-n) x * f x) a
  have he (x : AddCircle T) : fourier (-n) (x + a) * f (x + a) =
      (fourier (-n) a * c) * (fourier (-n) x * f x) := by
    rw [fourier_argument_add, hf]
    ring
  simp_rw [he] at h
  rw [integral_const_mul] at h
  change (fourier (-n) a * c) * fourierCoeff f n = fourierCoeff f n at h
  linear_combination h

lemma fourierCoeff_eq_zero_of_translation_eigen {T : ℝ} [Fact (0 < T)]
    (f : AddCircle T → ℂ) (a : AddCircle T) (c : ℂ)
    (hf : ∀ x, f (x + a) = c * f x) (n : ℤ)
    (hn : fourier (-n) a * c ≠ 1) : fourierCoeff f n = 0 := by
  exact (mul_eq_zero.mp (fourierCoeff_translation_eigen f a c hf n)).resolve_left
    (sub_ne_zero.mpr hn)

lemma unitCircle_quarter_character_eq_neg_one (n : ℤ)
    (hn : fourier n ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) = -1) : n % 4 = 2 := by
  rw [fourier_coe_apply] at hn
  have he : Complex.exp (2 * Real.pi * Complex.I * n * (1 / 4 : ℂ) / 1) =
      Complex.exp (Real.pi * Complex.I) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.exp_pi_mul_I] using hn
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hi := congrArg Complex.im hk
  simp [Complex.mul_re, Complex.mul_im] at hi
  have hr : (n : ℝ) = 2 + 4 * (k : ℝ) := by
    nlinarith [Real.pi_pos]
  have hz : n = 2 + 4 * k := by exact_mod_cast hr
  omega

/-- Quarter-antiperiodicity eliminates every frequency outside 2 mod 4. -/
lemma fourierCoeff_quarter_antiperiodic (f : AddCircle (1 : ℝ) → ℂ)
    (hf : ∀ x, f (x + ((1 / 4 : ℝ) : AddCircle (1 : ℝ))) = -f x)
    (n : ℤ) (hn : n % 4 ≠ 2) : fourierCoeff f n = 0 := by
  apply fourierCoeff_eq_zero_of_translation_eigen f _ (-1) (by simpa using hf) n
  intro h
  have he : fourier (-n) ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) = -1 := by
    have h' : fourier (-n) ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) * (-1) = 1 := by
      simpa only [one_div] using h
    linear_combination -h'
  have hm := unitCircle_quarter_character_eq_neg_one (-n) he
  omega

lemma fourier_argument_neg {T : ℝ} (n : ℤ) (x : AddCircle T) :
    fourier (-n) (-x) = fourier n x := by
  simp only [fourier_apply, smul_neg, neg_smul, neg_neg]

lemma fourierCoeff_even {T : ℝ} [Fact (0 < T)] (f : AddCircle T → ℂ)
    (hf : ∀ x, f (-x) = f x) (n : ℤ) : fourierCoeff f (-n) = fourierCoeff f n := by
  have h := integral_neg_eq_self (μ := (haarAddCircle : Measure (AddCircle T)))
    (fun x ↦ fourier (-n) x * f x)
  simp_rw [fourier_argument_neg, hf] at h
  simpa only [fourierCoeff, neg_neg, smul_eq_mul] using h

lemma fourierCoeff_real_conj {T : ℝ} [Fact (0 < T)] (f : AddCircle T → ℝ) (n : ℤ) :
    conj (fourierCoeff (fun x ↦ (f x : ℂ)) n) =
      fourierCoeff (fun x ↦ (f x : ℂ)) (-n) := by
  rw [fourierCoeff, ← integral_conj, fourierCoeff]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, neg_neg, fourier_neg,
    RCLike.conj_conj]

lemma fourierCoeff_even_real_im_zero {T : ℝ} [Fact (0 < T)] (f : AddCircle T → ℝ)
    (hf : ∀ x, f (-x) = f x) (n : ℤ) :
    (fourierCoeff (fun x ↦ (f x : ℂ)) n).im = 0 := by
  have hc := fourierCoeff_real_conj f n
  have he := fourierCoeff_even (fun x ↦ (f x : ℂ)) (fun x ↦ by rw [hf]) n
  rw [he] at hc
  have h := congrArg Complex.im hc
  simp only [Complex.conj_im] at h
  linarith


end SteklovLean.Costa
