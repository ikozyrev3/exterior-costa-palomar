module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.LinearAlgebra.CrossProduct
public import SteklovLean.Costa.FourierSymmetry

@[expose] public section

/-! # Actual circular profiles of the local Costa graph -/
noncomputable section
namespace SteklovLean.Costa
open Complex AddCircle
open scoped ComplexConjugate

def planeCirclePoint (r : ℝ) (x : AddCircle (1 : ℝ)) : ℂ := (r : ℂ) * fourier 1 x

lemma norm_planeCirclePoint (r : ℝ) (x : AddCircle (1 : ℝ)) : ‖planeCirclePoint r x‖ = |r| := by
  simp [planeCirclePoint, fourier_apply, Circle.norm_coe]

lemma unitCircle_quarter_character : fourier 1 ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) = I := by
  rw [fourier_coe_apply]
  push_cast
  have he : (2 * (Real.pi : ℂ) * I * 1 * (1 / 4 : ℂ) / 1) = Real.pi / 2 * I := by ring
  rw [he, Complex.exp_pi_div_two_mul_I]

lemma planeCirclePoint_neg (r : ℝ) (x : AddCircle (1 : ℝ)) :
    planeCirclePoint r (-x) = conj (planeCirclePoint r x) := by
  have h : fourier 1 (-x) = conj (fourier 1 x) := by
    have h := fourier_argument_neg (-1) x
    simpa only [neg_neg, fourier_neg] using h
  simp only [planeCirclePoint, h, map_mul, Complex.conj_ofReal]

lemma planeCirclePoint_quarter (r : ℝ) (x : AddCircle (1 : ℝ)) :
    planeCirclePoint r (x + ((1 / 4 : ℝ) : AddCircle (1 : ℝ))) = I * planeCirclePoint r x := by
  rw [planeCirclePoint, fourier_argument_add, unitCircle_quarter_character]
  unfold planeCirclePoint
  ring


lemma continuous_planeCirclePoint (r : ℝ) : Continuous (planeCirclePoint r) :=
  continuous_const.mul (fourier 1).continuous


end SteklovLean.Costa
