module

public import SteklovLean.Costa.ReciprocalSquareSide
public import SteklovLean.Costa.WeierstrassSquareRegularization

@[expose] public section

/-! The actual weighted Weierstrass contour integral on the unit square. -/
noncomputable section
namespace SteklovLean.Costa
open Complex MeasureTheory Set
open scoped Interval

lemma integral_weightedSquare_side (γ : ℝ → ℂ) (hc : Continuous γ)
    (hs : ∀ t ∈ Icc (-1 : ℝ) 1, γ t ∈ unitComplexSquare)
    (hn : ∀ t ∈ Icc (-1 : ℝ) 1, γ t ≠ 0) :
    (∫ t : ℝ in (-1 : ℝ)..1, weightedSquareWeierstrass (γ t)) =
      (∫ t : ℝ in (-1 : ℝ)..1, 1 / γ t) +
      (∫ t : ℝ in (-1 : ℝ)..1, weightedSquareRegularPart (γ t)) := by
  have hg : ContinuousOn (fun t ↦ weightedSquareRegularPart (γ t)) (Icc (-1 : ℝ) 1) := by
    intro t ht
    exact ((analyticAt_weightedSquareRegularPart (hs t ht)).continuousAt.comp
      (hc.continuousAt)).continuousWithinAt
  have hi : ContinuousOn (fun t ↦ 1 / γ t) (Icc (-1 : ℝ) 1) :=
    continuousOn_const.div hc.continuousOn hn
  have hg' : IntervalIntegrable (fun t ↦ weightedSquareRegularPart (γ t)) volume (-1) 1 :=
    by
      apply ContinuousOn.intervalIntegrable
      simpa only [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hg
  have hi' : IntervalIntegrable (fun t ↦ 1 / γ t) volume (-1) 1 :=
    by
      apply ContinuousOn.intervalIntegrable
      simpa only [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hi
  calc
    _ = ∫ t : ℝ in (-1 : ℝ)..1, (1 / γ t + weightedSquareRegularPart (γ t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact weightedSquareWeierstrass_decomposition (hn t (by simpa using ht))
    _ = _ := intervalIntegral.integral_add hi' hg'

lemma weightedSquareWeierstrass_boundary_integral :
    unitSquareBoundaryIntegral weightedSquareWeierstrass = 2 * Real.pi * I := by
  have hb := integral_weightedSquare_side (fun t : ℝ ↦ (t : ℂ) - I) (by fun_prop)
    (by intro t ht; simpa [unitComplexSquare] using ht)
    (by intro t ht he; have h := congrArg Complex.im he; simp at h)
  have ht := integral_weightedSquare_side (fun t : ℝ ↦ (t : ℂ) + I) (by fun_prop)
    (by intro t ht; simpa [unitComplexSquare] using ht)
    (by intro t ht he; have h := congrArg Complex.im he; simp at h)
  have hr := integral_weightedSquare_side (fun t : ℝ ↦ 1 + (t : ℂ) * I) (by fun_prop)
    (by intro t ht; simpa [unitComplexSquare] using ht)
    (by intro t ht he; have h := congrArg Complex.re he; simp at h)
  have hl := integral_weightedSquare_side (fun t : ℝ ↦ -1 + (t : ℂ) * I) (by fun_prop)
    (by intro t ht; simpa [unitComplexSquare] using ht)
    (by intro t ht he; have h := congrArg Complex.re he; simp at h)
  have hg := weightedSquareRegularPart_boundary_zero
  have hp := reciprocal_square_boundary_integral
  unfold unitSquareBoundaryIntegral at hg ⊢
  rw [hb, ht, hr, hl]
  linear_combination hg + hp

end SteklovLean.Costa
