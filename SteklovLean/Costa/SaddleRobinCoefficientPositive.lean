module

public import SteklovLean.Costa.SaddleRobinBoundaryParameterHolder

@[expose] public section

/-! A strict positive lower bound for the exact article Robin coefficient on
the actual moving Costa boundary, obtained from its proved quadratic error. -/

noncomputable section
namespace SteklovLean.Costa

open Set
open scoped ContDiff

/-- The article coefficient `pi e^{-phi}` is uniformly greater than `1/2`
on the actual article boundary after shrinking the common scale. This is the
smallness consequence needed when the oblique Schauder estimate requires a
strictly positive lower bound for the boundary direction. -/
theorem saddleRescaledSphereLevel_global_article_boundary_robin_coefficient_positive
    (α : NNReal) (hα : 0 < α) (hα1 : α < 1) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          (∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                saddleGraphHeight
                  (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2) ∧
          ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
          (∀ t : ℝ,
            saddleRescaledBoundaryArticleCoordinate ε radius y (t + 2 * Real.pi) =
              saddleRescaledBoundaryArticleCoordinate ε radius y t) ∧
          (∀ t : ℝ,
            (1 / 2 : ℝ) < costaSaddleNormalizedRobinCoefficientRescaled ε
              (saddleRescaledBoundaryArticleCoordinate ε radius y t)) := by
  obtain ⟨C, hC, εbase, hεbase, hboundary⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_robin_error_holder α hα hα1
  let δ : ℝ := 1 / (2 * (C + 1))
  let ε₀ : ℝ := min εbase δ
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδlt1 : δ < 1 := by
    dsimp [δ]
    rw [div_lt_one (by positivity)]
    linarith
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεbase' : ε < εbase :=
    lt_of_lt_of_le hεsmall (by dsimp [ε₀]; exact min_le_left _ _)
  have hεδ : ε < δ :=
    lt_of_lt_of_le hεsmall (by dsimp [ε₀]; exact min_le_right _ _)
  have hεlt1 : ε < 1 := hεδ.trans hδlt1
  have hεsq : ε ^ 2 < δ := by
    have hprod : 0 < ε * (1 - ε) := mul_pos hε (by linarith)
    nlinarith [hprod]
  have hCδ : C * δ < 1 / 2 := by
    dsimp [δ]
    have hden : 2 * (C + 1) ≠ 0 := by positivity
    field_simp [hden]
    nlinarith
  have hCεsq : C * ε ^ 2 < 1 / 2 := by
    calc
      C * ε ^ 2 < C * δ := mul_lt_mul_of_pos_left hεsq hC
      _ < 1 / 2 := hCδ
  obtain ⟨radius, hradius, hperiod, hboundarySpec, hcurve, hcurvePeriod,
      _herrorHolder, herror⟩ := hboundary ε hε hεbase' y hy
  refine ⟨radius, hradius, hperiod, hboundarySpec, hcurve, hcurvePeriod, ?_⟩
  intro t
  have habs := abs_le.mp (herror t)
  have hpositive :
      (1 / 2 : ℝ) < costaSaddleNormalizedRobinCoefficientRescaled ε
        (saddleRescaledBoundaryArticleCoordinate ε radius y t) := by
    linarith [hCεsq]
  exact hpositive

end SteklovLean.Costa


