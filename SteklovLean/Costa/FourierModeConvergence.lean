module

public import SteklovLean.Costa.FourierSymmetry

@[expose] public section

/-! # Convergent Fourier series with the actual symmetry support -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory AddCircle ContinuousMap
open scoped ComplexConjugate


lemma unitCircle_fourier_re (n : ℤ) (x : ℝ) :
    (fourier n (x : AddCircle (1 : ℝ))).re = Real.cos (2 * Real.pi * (n : ℝ) * x) := by
  rw [fourier_coe_apply]
  simp [Complex.exp_re, Complex.mul_re, Complex.mul_im]

/-- Each pair of opposite modes of an actual real even function is exactly
its cosine contribution, with the usual factor two. -/
lemma even_real_fourier_cosine_pair (f : AddCircle (1 : ℝ) → ℝ)
    (hf : ∀ x, f (-x) = f x) (n : ℤ) (x : ℝ) :
    fourierCoeff (fun t ↦ (f t : ℂ)) n * fourier n (x : AddCircle (1 : ℝ)) +
      fourierCoeff (fun t ↦ (f t : ℂ)) (-n) * fourier (-n) (x : AddCircle (1 : ℝ)) =
      ((2 * (fourierCoeff (fun t ↦ (f t : ℂ)) n).re *
        Real.cos (2 * Real.pi * (n : ℝ) * x) : ℝ) : ℂ) := by
  have he := fourierCoeff_even (fun t ↦ (f t : ℂ)) (fun t ↦ by rw [hf]) n
  have hi := fourierCoeff_even_real_im_zero f hf n
  rw [he, fourier_neg]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      hi, Complex.ofReal_re]
    rw [unitCircle_fourier_re]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      hi, zero_mul, add_zero, Complex.ofReal_im]
    ring

end SteklovLean.Costa
