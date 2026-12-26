module

public import SteklovLean.Costa.SaddleRescaledBoundaryUniformFlatteningChart
public import SteklovLean.Costa.SaddleRobinCoefficientPositive

@[expose] public section

/-! Assemble the small-scale Robin coefficient estimate with the genuine
uniform flattening charts, identifying their radial parameters by uniqueness
of the article's graph-sphere root. -/

noncomputable section
namespace SteklovLean.Costa

open Metric Set
open scoped ContDiff

/-- The actual Costa article boundary admits the proved uniform flattening
charts and, on that very same radial-root parametrization, the exact Robin
coefficient is strictly positive and bounded below by `1/2`. The radii from
the two constituent constructions are identified pointwise using the unique
radial intersection of the actual graph-sphere level. -/
theorem saddleRescaledSphereLevel_global_article_boundary_positive_robin_charts :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
      ∃ radius : ℝ → ℝ,
        ContDiff ℝ ∞ radius ∧
        (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
        ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
        (∀ t : ℝ,
          saddleRescaledBoundaryArticleCoordinate ε radius y (t + 2 * Real.pi) =
            saddleRescaledBoundaryArticleCoordinate ε radius y t) ∧
        (∀ t : ℝ,
          radius t ∈ Ioo (1 / 2) (3 / 2) ∧
            ε • (radius t • saddleUnitCircleDirection y t) ∈
              saddleHorizontalChart.target ∧
            ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
              saddleGraphHeight
                (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
            (1 / 2 : ℝ) ≤
              ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ∧
            ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2) ∧
        (∀ t₀ : ℝ, Nonempty (CostaBoundaryProjectionFlatteningChart
          (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀)) ∧
        (∀ t : ℝ, (1 / 2 : ℝ) <
          costaSaddleNormalizedRobinCoefficientRescaled ε
            (saddleRescaledBoundaryArticleCoordinate ε radius y t)) ∧
        (∀ t₀ : ℝ,
          ∀ c : CostaBoundaryProjectionFlatteningChart
            (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀,
          ∀ x ∈ closedBall 0 (1 / 32 : ℝ),
            (1 / 8 : ℝ) ≤ costaSaddleNormalizedRobinCoefficientRescaled ε
                  (saddleRescaledBoundaryArticleCoordinate ε radius y
                    (c.parameterChart.symm x)) *
                (‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)
                  (c.parameterChart.symm x)‖⁻¹ *
                  deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x))) := by
  obtain ⟨εchart, hεchart, hcharts⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_uniform_flattening_charts
  obtain ⟨εcoef, hεcoef, hcoef⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_robin_coefficient_positive
      (1 / 2 : NNReal) (by norm_num) (by norm_num)
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  obtain ⟨εspeed, hεspeed, hspeedFamily⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_speed_upper_bound
  let ε₀ : ℝ := min εchart (min εcoef (min εroot εspeed))
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεchart' : ε < εchart :=
    lt_of_lt_of_le hεsmall (by dsimp [ε₀]; exact min_le_left _ _)
  have hεcoef' : ε < εcoef :=
    lt_of_lt_of_le hεsmall (by dsimp [ε₀]; exact le_trans (min_le_right _ _) (min_le_left _ _))
  have hεroot' : ε < εroot :=
    lt_of_lt_of_le hεsmall (by dsimp [ε₀]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεspeed' : ε < εspeed :=
    lt_of_lt_of_le hεsmall (by dsimp [ε₀]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  obtain ⟨radiusChart, hradius, hperiod, hcurve, hcurvePeriod, hspec, hchart⟩ :=
    hcharts ε hε hεchart' y hy
  obtain ⟨radiusSpeed, hradiusSpeed, hcurveSpeed, hspecSpeed, hspeedUpper⟩ :=
    hspeedFamily ε hε hεspeed' y hy
  obtain ⟨radiusCoef, _hradiusCoef, _hperiodCoef, hspecCoef, _hcurveCoef,
      _hcurvePeriodCoef, hcoefBound⟩ :=
    hcoef ε hε hεcoef' y hy
  have hradiusEq : radiusChart = radiusCoef := by
    funext t
    have hdirectionNorm : ‖saddleUnitCircleDirection y t‖ = 1 :=
      saddleUnitCircleDirection_norm hy t
    obtain ⟨_r, _hr, hunique⟩ :=
      hroot ε hε hεroot' (saddleUnitCircleDirection y t) hdirectionNorm
    rcases hspec t with ⟨hintervalChart, htargetChart, hsphereChart, _hspeed, _hsecond⟩
    rcases hspecCoef t with ⟨hintervalCoef, htargetCoef, hsphereCoef⟩
    have hrootChart : radiusChart t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusChart t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (radiusChart t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusChart t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 :=
      ⟨hintervalChart, htargetChart, hsphereChart⟩
    have hrootCoef : radiusCoef t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusCoef t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (radiusCoef t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusCoef t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 :=
      ⟨hintervalCoef, htargetCoef, hsphereCoef⟩
    exact (hunique (radiusChart t) hrootChart).trans
      (hunique (radiusCoef t) hrootCoef).symm
  have hradiusEqSpeed : radiusChart = radiusSpeed := by
    funext t
    have hdirectionNorm : ‖saddleUnitCircleDirection y t‖ = 1 :=
      saddleUnitCircleDirection_norm hy t
    obtain ⟨_r, _hr, hunique⟩ :=
      hroot ε hε hεroot' (saddleUnitCircleDirection y t) hdirectionNorm
    rcases hspec t with ⟨hintervalChart, htargetChart, hsphereChart, _hspeed, _hsecond⟩
    rcases hspecSpeed t with ⟨hintervalSpeed, htargetSpeed, hsphereSpeed⟩
    have hrootChart : radiusChart t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusChart t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (radiusChart t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusChart t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 :=
      ⟨hintervalChart, htargetChart, hsphereChart⟩
    have hrootSpeed : radiusSpeed t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusSpeed t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (radiusSpeed t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusSpeed t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 :=
      ⟨hintervalSpeed, htargetSpeed, hsphereSpeed⟩
    exact (hunique (radiusChart t) hrootChart).trans
      (hunique (radiusSpeed t) hrootSpeed).symm
  have hcurveEq :
      saddleRescaledBoundaryArticleCoordinate ε radiusSpeed y =
        saddleRescaledBoundaryArticleCoordinate ε radiusChart y := by
    rw [hradiusEqSpeed]
  have hcurveDerivEq := congrArg deriv hcurveEq
  have hspeedChart (t : ℝ) :
      ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusChart y) t‖ ≤ 2 := by
    rw [← congrFun hcurveDerivEq t]
    exact hspeedUpper t
  have hcoefBound' : ∀ t : ℝ,
      (1 / 2 : ℝ) < costaSaddleNormalizedRobinCoefficientRescaled ε
        (saddleRescaledBoundaryArticleCoordinate ε radiusChart y t) := by
    intro t
    simpa only [hradiusEq] using hcoefBound t
  have hscaleLower : ∀ t₀ : ℝ,
      ∀ c : CostaBoundaryProjectionFlatteningChart
        (saddleRescaledBoundaryArticleCoordinate ε radiusChart y) t₀,
      ∀ x ∈ closedBall 0 (1 / 32 : ℝ),
        (1 / 8 : ℝ) ≤ costaSaddleNormalizedRobinCoefficientRescaled ε
              (saddleRescaledBoundaryArticleCoordinate ε radiusChart y
                (c.parameterChart.symm x)) *
            (‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusChart y)
              (c.parameterChart.symm x)‖⁻¹ *
              deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x)) := by
    intro t₀ c x hx
    have hsecond : ∀ t : ℝ,
        ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radiusChart y)) t‖ ≤ 2 :=
      fun t ↦ (hspec t).2.2.2.2
    have hspeed₀ : (1 / 2 : ℝ) ≤
        ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusChart y) t₀‖ :=
      (hspec t₀).2.2.2.1
    have hparameter := c.parameter_deriv_pos
      (saddleRescaledBoundaryArticleCoordinate ε radiusChart y) hcurve hsecond
      t₀ hspeed₀ x hx
    have hspeed : 0 <
        ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusChart y)
          (c.parameterChart.symm x)‖ := by
      have h := (hspec (c.parameterChart.symm x)).2.2.2.1
      linarith
    have hrobin : 0 < costaSaddleNormalizedRobinCoefficientRescaled ε
        (saddleRescaledBoundaryArticleCoordinate ε radiusChart y
          (c.parameterChart.symm x)) := by
      have h := hcoefBound' (c.parameterChart.symm x)
      linarith
    have hspeedAt : (1 / 2 : ℝ) ≤
        ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusChart y)
          (c.parameterChart.symm x)‖ :=
      (hspec (c.parameterChart.symm x)).2.2.2.1
    have hspeedAtUpper :
        ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusChart y)
          (c.parameterChart.symm x)‖ ≤ 2 :=
      hspeedChart (c.parameterChart.symm x)
    have hspeedAtPos : 0 <
        ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusChart y)
          (c.parameterChart.symm x)‖ := by
      linarith
    have hinverseLower : (1 / 2 : ℝ) ≤
        ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusChart y)
          (c.parameterChart.symm x)‖⁻¹ := by
      have h := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) hspeedAtPos).2 hspeedAtUpper
      simpa [one_div] using h
    have hparameterLower : (1 / 2 : ℝ) ≤
        deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x) :=
      c.parameter_deriv_ge_half
        (saddleRescaledBoundaryArticleCoordinate ε radiusChart y) hcurve hsecond
        t₀ hspeed₀ x hx
    have hprod : (1 / 8 : ℝ) ≤
        costaSaddleNormalizedRobinCoefficientRescaled ε
          (saddleRescaledBoundaryArticleCoordinate ε radiusChart y
            (c.parameterChart.symm x)) *
          (‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusChart y)
              (c.parameterChart.symm x)‖⁻¹ *
            deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x)) := by
      have hfirst : (1 / 4 : ℝ) ≤
          costaSaddleNormalizedRobinCoefficientRescaled ε
            (saddleRescaledBoundaryArticleCoordinate ε radiusChart y
              (c.parameterChart.symm x)) *
            ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusChart y)
                (c.parameterChart.symm x)‖⁻¹ := by
        have hrobinHalf : (1 / 2 : ℝ) <
            costaSaddleNormalizedRobinCoefficientRescaled ε
              (saddleRescaledBoundaryArticleCoordinate ε radiusChart y
                (c.parameterChart.symm x)) :=
          hcoefBound' (c.parameterChart.symm x)
        nlinarith [mul_nonneg
          (sub_nonneg.mpr (le_of_lt hrobinHalf))
          (sub_nonneg.mpr hinverseLower)]
      let A := costaSaddleNormalizedRobinCoefficientRescaled ε
        (saddleRescaledBoundaryArticleCoordinate ε radiusChart y
          (c.parameterChart.symm x)) *
        ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusChart y)
          (c.parameterChart.symm x)‖⁻¹
      have hA : (1 / 4 : ℝ) ≤ A := by simpa [A] using hfirst
      have hAparameter : (1 / 8 : ℝ) ≤
          A * deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hA)
          (sub_nonneg.mpr hparameterLower)]
      calc
        (1 / 8 : ℝ) ≤
            A * deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x) :=
          hAparameter
        _ = costaSaddleNormalizedRobinCoefficientRescaled ε
              (saddleRescaledBoundaryArticleCoordinate ε radiusChart y
                (c.parameterChart.symm x)) *
            (‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusChart y)
                (c.parameterChart.symm x)‖⁻¹ *
              deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x)) := by
          dsimp [A]
          ring
    exact hprod
  exact ⟨radiusChart, hradius, hperiod, hcurve, hcurvePeriod, hspec, hchart,
    hcoefBound', hscaleLower⟩

end SteklovLean.Costa


