module

public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import SteklovLean.ArclengthCircleWeakH1

@[expose] public section

/-! # Fourier coefficients of actual differentiable circle readouts

Reuse the arbitrary-length periodic integration-by-parts theorem from
ArclengthCircleWeakH1.Haar. Endpoints agree because these are genuine
functions on the quotient circle, rather than cropped interval data.
-/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory AddCircle

lemma liftIoc_circle_readout (f : AddCircle (1 : ℝ) → ℂ) :
    AddCircle.liftIoc 1 0 (fun t : ℝ ↦ f (t : AddCircle (1 : ℝ))) = f := by
  funext x
  change f ((AddCircle.equivIoc 1 0 x : ℝ) : AddCircle (1 : ℝ)) = f x
  rw [AddCircle.coe_equivIoc]

lemma circle_readout_derivative_coeff (f g : C(AddCircle (1 : ℝ), ℂ))
    (hg : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ f (t : AddCircle (1 : ℝ)))
      (g (x : AddCircle (1 : ℝ))) x) (n : ℤ) :
    fourierCoeff g n = (2 * Real.pi * Complex.I * (n : ℂ)) * fourierCoeff f n := by
  have hi : IntervalIntegrable (fun x : ℝ ↦ g (x : AddCircle (1 : ℝ))) volume 0 1 :=
    (g.continuous.comp (AddCircle.continuous_mk' _)).intervalIntegrable _ _
  have hp : f ((1 : ℝ) : AddCircle (1 : ℝ)) = f ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    congr 1
    simp
  have h := SteklovLean.ArclengthCircleWeakH1.Haar.derivative_coeff (T := 1) n
    (fun x _ ↦ hg x) hi hp
  rw [liftIoc_circle_readout, liftIoc_circle_readout] at h
  simpa only [Complex.ofReal_one, div_one] using h

lemma circle_readout_second_derivative_coeff (f g h : C(AddCircle (1 : ℝ), ℂ))
    (hg : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ f (t : AddCircle (1 : ℝ)))
      (g (x : AddCircle (1 : ℝ))) x)
    (hh : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ g (t : AddCircle (1 : ℝ)))
      (h (x : AddCircle (1 : ℝ))) x) (n : ℤ) :
    fourierCoeff h n = -((2 * Real.pi * (n : ℂ)) ^ 2) * fourierCoeff f n := by
  rw [circle_readout_derivative_coeff g h hh, circle_readout_derivative_coeff f g hg]
  have he : (2 * (Real.pi : ℂ) * Complex.I * n) ^ 2 = -(2 * Real.pi * (n : ℂ)) ^ 2 := by
    calc
      _ = (2 * Real.pi * (n : ℂ)) ^ 2 * Complex.I ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  calc
    _ = (2 * (Real.pi : ℂ) * Complex.I * n) ^ 2 * fourierCoeff f n := by ring
    _ = _ := by rw [he]

lemma norm_circle_fourierCoeff_le (f : C(AddCircle (1 : ℝ), ℂ)) (n : ℤ) :
    ‖fourierCoeff f n‖ ≤ ‖f‖ := by
  have hb : ∀ᵐ x ∂(haarAddCircle : Measure (AddCircle (1 : ℝ))),
      ‖fourier (-n) x • f x‖ ≤ ‖f‖ := by
    filter_upwards [] with x
    simpa only [norm_smul, fourier_apply, Circle.norm_coe, one_mul] using f.norm_coe_le_norm x
  simpa only [fourierCoeff, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
    norm_integral_le_of_norm_le_const hb

lemma summable_fourierCoeff_of_two_circle_derivatives (f g h : C(AddCircle (1 : ℝ), ℂ))
    (hg : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ f (t : AddCircle (1 : ℝ)))
      (g (x : AddCircle (1 : ℝ))) x)
    (hh : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ g (t : AddCircle (1 : ℝ)))
      (h (x : AddCircle (1 : ℝ))) x) : Summable (fourierCoeff f) := by
  have hs : Summable (fun n : ℤ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  apply (hs.mul_left (‖h‖ / (4 * Real.pi ^ 2))).of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have he := congrArg norm (circle_readout_second_derivative_coeff f g h hg hh n)
  simp [norm_pow, Complex.norm_intCast, Complex.norm_real, abs_of_pos Real.pi_pos,
    mul_pow, sq_abs] at he
  have hb := norm_circle_fourierCoeff_le h n
  have hd : 0 < 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 := by positivity
  have hl : ‖fourierCoeff f n‖ ≤ ‖h‖ / (4 * Real.pi ^ 2 * (n : ℝ) ^ 2) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith [he]
  convert hl using 1
  field_simp


end SteklovLean.Costa
