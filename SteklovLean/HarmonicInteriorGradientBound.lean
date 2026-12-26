module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Harmonic.Analytic

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! # The mean value formula on circles for holomorphic functions

`circleIntegral_eq_two_pi_mul_center`: the average of a function which is complex differentiable on an open
disc and continuous on its closure, over an interior circle, is its value at the center. It follows from the Cauchy integral formula. -/

noncomputable section

open Complex InnerProductSpace Metric MeasureTheory
open scoped Real

namespace SteklovLean.HarmonicInteriorGradientBound

/-! ## The Cauchy mean-value formula on a disc -/

/-- **Cauchy's mean-value formula.** If `f : ℂ → ℂ` is complex-differentiable on the open disc
`ball c R` and continuous on its closure, then the average of `f` over the boundary circle equals
the value of `f` at the center: `∫ θ in 0..2π, f (circleMap c R θ) = 2π * f c`.

Proved directly from the built Cauchy integral formula
`DiffContOnCl.circleIntegral_sub_inv_smul : ∮ z in C(c,R), (z - w)⁻¹ • f z = 2πI • f w` (specialised
to `w = c`) by unfolding the definition of `circleIntegral` and cancelling the resulting factor
`circleMap 0 R θ * I * (circleMap 0 R θ)⁻¹ = I` (valid since `R ≠ 0` keeps `circleMap 0 R θ`
nonzero), then cancelling the common factor `I` on both sides. No Poisson kernel is used. -/
theorem circleIntegral_eq_two_pi_mul_center {R : ℝ} {c : ℂ} {f : ℂ → ℂ}
    (hR : 0 < R) (hf : DiffContOnCl ℂ f (ball c R)) :
    ∫ θ in (0 : ℝ)..2 * π, f (circleMap c R θ) = (2 * π : ℂ) * f c := by
  have hc : c ∈ ball c R := mem_ball_self hR
  have hcauchy := hf.circleIntegral_sub_inv_smul hc
  rw [circleIntegral] at hcauchy
  have hne : ∀ θ : ℝ, circleMap 0 R θ ≠ 0 := fun _ => circleMap_ne_center hR.ne'
  have hcollapse : ∀ θ : ℝ,
      deriv (circleMap c R) θ • (circleMap c R θ - c)⁻¹ • f (circleMap c R θ)
        = I * f (circleMap c R θ) := by
    intro θ
    rw [deriv_circleMap, circleMap_sub_center, smul_eq_mul, smul_eq_mul]
    field_simp [hne θ]
  simp_rw [hcollapse] at hcauchy
  rw [intervalIntegral.integral_const_mul] at hcauchy
  have hcauchy' : I * (∫ θ in (0 : ℝ)..2 * π, f (circleMap c R θ)) = I * ((2 * π : ℂ) * f c) := by
    rw [hcauchy]; ring
  exact mul_left_cancel₀ Complex.I_ne_zero hcauchy'

/-- The circle of radius `r` around `a` lies in the open ball of radius `R` whenever `0 < r < R`. -/
theorem circleMap_mem_ball_of_lt {a : ℂ} {r R : ℝ} (hr0 : 0 < r) (hrR : r < R) (θ : ℝ) :
    circleMap a r θ ∈ ball a R := by
  rw [mem_ball, Complex.dist_eq, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr0]
  exact hrR

/-! ## Circle mean value for harmonic functions and their partial derivatives -/


/-! ## Guarded axiom checks -/


end SteklovLean.HarmonicInteriorGradientBound
