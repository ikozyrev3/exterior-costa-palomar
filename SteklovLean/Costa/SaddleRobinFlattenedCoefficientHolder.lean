module

public import SteklovLean.Costa.SaddleRescaledBoundaryUniformFlatteningChart
public import SteklovLean.Costa.SaddleRobinBoundaryParameterHolder

@[expose] public section

/-! Transfer of the actual article Robin coefficient's Holder estimate from
the article parameter to the fixed central interval of the genuine
tangent-normal flattening chart. -/

noncomputable section
namespace SteklovLean.Costa

open Metric Set
open scoped NNReal Topology ContDiff

/-- Pull a Holder estimate on the actual curve parameter back through the
inverse tangent-projection coordinate. The factor is the exact Holder
composition factor for the proved `2`-Lipschitz inverse chart. -/
theorem holderWith_comp_parameterChart_symm
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (t₀ : ℝ) (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (f : ℝ → ℝ) (α C : NNReal)
    (hholder : HolderWith C α f) :
    HolderOnWith (C * (2 : NNReal) ^ (α : ℝ)) α
      (f ∘ c.parameterChart.symm) (closedBall 0 (1 / 32 : ℝ)) := by
  have hinverseLip : LipschitzOnWith 2 c.parameterChart.symm
      (closedBall 0 (1 / 32 : ℝ)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact c.parameter_inverse_dist_le_two γ hγ hsecond t₀ hspeed hx hy
  have hinverseHolder : HolderOnWith 2 1 c.parameterChart.symm
      (closedBall 0 (1 / 32 : ℝ)) := by
    exact holderOnWith_one.mpr hinverseLip
  have hcomp := (hholder.holderOnWith Set.univ).comp hinverseHolder
    (fun _ _ ↦ Set.mem_univ _)
  simpa only [Function.comp_def, mul_one] using hcomp

/-- On the actual article boundary, the Robin coefficient error is Holder in
the flattening coordinate on the fixed central interval. The coefficient is
the exact `pi * exp(-phi)` from the article, evaluated on the actual Costa
curve; all chart hypotheses are those of the genuine tangent-normal chart. -/
theorem saddleRescaledBoundaryArticleRobin_error_holderOn_chart
    (ε : ℝ) (radius : ℝ → ℝ) (y : ℂ) (t₀ : ℝ)
    (hcurve : ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y))
    (hsecond : ∀ t : ℝ,
      ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2)
    (hspeed : (1 / 2 : ℝ) ≤
      ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart
      (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀)
    (α C : NNReal)
    (hholder : HolderWith C α
      (fun t : ℝ => costaSaddleNormalizedRobinCoefficientRescaled ε
        (saddleRescaledBoundaryArticleCoordinate ε radius y t) - 1)) :
    HolderOnWith (C * (2 : NNReal) ^ (α : ℝ)) α
      (fun x : ℝ => costaSaddleNormalizedRobinCoefficientRescaled ε
        (saddleRescaledBoundaryArticleCoordinate ε radius y (c.parameterChart.symm x)) - 1)
      (closedBall 0 (1 / 32 : ℝ)) := by
  simpa only [Function.comp_def] using
    holderWith_comp_parameterChart_symm
      (saddleRescaledBoundaryArticleCoordinate ε radius y) hcurve hsecond t₀ hspeed c
      (fun t : ℝ => costaSaddleNormalizedRobinCoefficientRescaled ε
        (saddleRescaledBoundaryArticleCoordinate ε radius y t) - 1)
      α C hholder

/-- The exact article Robin coefficient error has a Holder bound in every
actual tangent-normal boundary chart, uniformly for all sufficiently small
scales and all unit directions. The radial roots supplied by the independent
coefficient and chart constructions are identified by uniqueness before the
estimate is transferred. -/
theorem saddleRescaledSphereLevel_global_article_boundary_flattened_robin_error_holder
    (α : NNReal) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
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
          ∀ t₀ : ℝ, ∃ c : CostaBoundaryProjectionFlatteningChart
              (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀,
            HolderOnWith
              (Real.toNNReal (2 * C * ε ^ 2) *
                (2 : NNReal) ^ (α : ℝ)) α
              (fun x : ℝ => costaSaddleNormalizedRobinCoefficientRescaled ε
                (saddleRescaledBoundaryArticleCoordinate ε radius y
                  (c.parameterChart.symm x)) - 1)
              (closedBall 0 (1 / 32 : ℝ)) ∧
            ∀ x ∈ closedBall 0 (1 / 32 : ℝ),
              |costaSaddleNormalizedRobinCoefficientRescaled ε
                  (saddleRescaledBoundaryArticleCoordinate ε radius y
                    (c.parameterChart.symm x)) - 1| ≤ C * ε ^ 2 := by
  obtain ⟨C, hC, εholder, hεholder, hholder⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_robin_error_holder α hα hα1
  obtain ⟨εchart, hεchart, hcharts⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_uniform_flattening_charts
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  let ε₀ : ℝ := min εholder (min εchart εroot)
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεholder (lt_min hεchart hεroot)
  refine ⟨C, hC, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεholder' : ε < εholder :=
    lt_of_lt_of_le hεsmall (by dsimp [ε₀]; exact min_le_left _ _)
  have hεchart' : ε < εchart :=
    lt_of_lt_of_le hεsmall (by dsimp [ε₀]; exact le_trans (min_le_right _ _) (min_le_left _ _))
  have hεroot' : ε < εroot :=
    lt_of_lt_of_le hεsmall (by dsimp [ε₀]; exact le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨radiusHolder, hradiusHolder, hperiodHolder, hholderSpec,
      hcurveHolder, hcurvePeriodHolder, hparamHolder, hparamBound⟩ :=
    hholder ε hε hεholder' y hy
  obtain ⟨radiusChart, hradiusChart, hperiodChart, hcurveChart,
      hcurvePeriodChart, hchartSpec, hchartsAt⟩ :=
    hcharts ε hε hεchart' y hy
  have hrootRadius : radiusHolder = radiusChart := by
    funext t
    have hdirectionNorm : ‖saddleUnitCircleDirection y t‖ = 1 :=
      saddleUnitCircleDirection_norm hy t
    obtain ⟨_r₀, _hr₀, hunique⟩ :=
      hroot ε hε hεroot' (saddleUnitCircleDirection y t) hdirectionNorm
    have hrootHolder : radiusHolder t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusHolder t • saddleUnitCircleDirection y t) ∈
          saddleHorizontalChart.target ∧
        ‖ε • (radiusHolder t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusHolder t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 :=
      ⟨(hholderSpec t).1, (hholderSpec t).2.1, (hholderSpec t).2.2⟩
    have hrootChart : radiusChart t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusChart t • saddleUnitCircleDirection y t) ∈
          saddleHorizontalChart.target ∧
        ‖ε • (radiusChart t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusChart t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 :=
      ⟨(hchartSpec t).1, (hchartSpec t).2.1, (hchartSpec t).2.2.1⟩
    exact (hunique (radiusHolder t) hrootHolder).trans
      (hunique (radiusChart t) hrootChart).symm
  have hparamHolderChart : HolderWith (Real.toNNReal (2 * C * ε ^ 2)) α
      (fun t : ℝ => costaSaddleNormalizedRobinCoefficientRescaled ε
        (saddleRescaledBoundaryArticleCoordinate ε radiusChart y t) - 1) := by
    simpa [hrootRadius] using hparamHolder
  refine ⟨radiusChart, hradiusChart, hperiodChart, hcurveChart, ?_, ?_⟩
  · intro t
    exact hchartSpec t
  · intro t₀
    have hspeed : (1 / 2 : ℝ) ≤
        ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusChart y) t₀‖ :=
      (hchartSpec t₀).2.2.2.1
    have hsecond : ∀ t : ℝ,
        ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radiusChart y)) t‖ ≤ 2 :=
      fun t ↦ (hchartSpec t).2.2.2.2
    rcases hchartsAt t₀ with ⟨c⟩
    refine ⟨c, saddleRescaledBoundaryArticleRobin_error_holderOn_chart
      ε radiusChart y t₀ hcurveChart hsecond hspeed c α
      (Real.toNNReal (2 * C * ε ^ 2)) hparamHolderChart, ?_⟩
    intro x hx
    simpa [hrootRadius] using hparamBound (c.parameterChart.symm x)

end SteklovLean.Costa


