module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Tactic

@[expose] public section

/-! # The explicit reciprocal integral on a lower square side

A real log/arctangent primitive avoids a branch-cut argument for complex log.
This is the elementary boundary contribution in the period computation.
-/
noncomputable section
namespace SteklovLean.Costa
open Complex MeasureTheory Set
open scoped Interval

def lowerReciprocalPrimitive (t : ℝ) : ℂ :=
  ((Real.log (1 + t ^ 2) / 2 : ℝ) : ℂ) + I * (Real.arctan t : ℂ)

lemma hasDerivAt_lowerReciprocalPrimitive (t : ℝ) :
    HasDerivAt lowerReciprocalPrimitive (1 / ((t : ℂ) - I)) t := by
  have hn : (1 + t ^ 2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hl : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x ^ 2) / 2) (t / (1 + t ^ 2)) t := by
    have h := ((((hasDerivAt_id t).pow 2).const_add 1).log hn).div_const 2
    convert! h using 1
    simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    ring
  have h := hl.ofReal_comp.add ((Real.hasDerivAt_arctan t).ofReal_comp.const_mul I)
  convert! h using 1
  apply Complex.ext <;>
    simp only [Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      zero_sub, sub_zero, one_mul, zero_mul, mul_zero, add_zero, zero_add] <;> ring

lemma integral_lower_reciprocal_side :
    (∫ t : ℝ in (-1 : ℝ)..1, 1 / ((t : ℂ) - I)) = (Real.pi / 2 : ℝ) * I := by
  have hc : Continuous (fun t : ℝ ↦ 1 / ((t : ℂ) - I)) := by
    apply continuous_const.div
    · fun_prop
    · intro t ht
      have hh := congrArg Complex.im ht
      simp at hh
  have hi : IntervalIntegrable (fun t : ℝ ↦ 1 / ((t : ℂ) - I)) volume (-1) 1 :=
    hc.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_lowerReciprocalPrimitive t) hi]
  simp [lowerReciprocalPrimitive, Real.arctan_one, Real.arctan_neg]
  ring

lemma integral_upper_reciprocal_side :
    (∫ t : ℝ in (-1 : ℝ)..1, 1 / ((t : ℂ) + I)) = -(Real.pi / 2 : ℝ) * I := by
  have he : (fun t : ℝ ↦ 1 / ((t : ℂ) + I)) =
      fun t : ℝ ↦ star (1 / ((t : ℂ) - I)) := by
    funext t
    simp
  rw [he]
  have hi := intervalIntegral.intervalIntegral_conj (f := fun t : ℝ ↦ 1 / ((t : ℂ) - I))
    (a := (-1 : ℝ)) (b := (1 : ℝ)) (μ := volume)
  have hi' : (∫ t : ℝ in (-1 : ℝ)..1, star (1 / ((t : ℂ) - I))) =
      star (∫ t : ℝ in (-1 : ℝ)..1, 1 / ((t : ℂ) - I)) := hi
  rw [hi', integral_lower_reciprocal_side]
  simp

lemma reciprocal_square_boundary_integral :
    (∫ t : ℝ in (-1 : ℝ)..1, 1 / ((t : ℂ) - I)) -
      (∫ t : ℝ in (-1 : ℝ)..1, 1 / ((t : ℂ) + I)) +
      I * (∫ t : ℝ in (-1 : ℝ)..1, 1 / (1 + (t : ℂ) * I)) -
      I * (∫ t : ℝ in (-1 : ℝ)..1, 1 / (-1 + (t : ℂ) * I)) =
      2 * Real.pi * I := by
  have hr (t : ℝ) : 1 / (1 + (t : ℂ) * I) = -I * (1 / ((t : ℂ) - I)) := by
    have he : 1 + (t : ℂ) * I = I * ((t : ℂ) - I) := by ring_nf; simp [I_sq]; ring
    rw [he]
    simp [div_eq_mul_inv]
    ring
  have hl (t : ℝ) : 1 / (-1 + (t : ℂ) * I) = -I * (1 / ((t : ℂ) + I)) := by
    have he : -1 + (t : ℂ) * I = I * ((t : ℂ) + I) := by ring_nf; simp [I_sq]; ring
    rw [he]
    simp [div_eq_mul_inv]
    ring
  simp_rw [hr, hl]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_lower_reciprocal_side, integral_upper_reciprocal_side]
  push_cast
  ring_nf
  simp
  ring

end SteklovLean.Costa
