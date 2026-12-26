module

public import SteklovLean.Costa.SaddleRescaledBoundaryConformalParam
public import SteklovLean.Costa.SaddleRobinCoefficientHolder

@[expose] public section

/-! Holder control of the actual rescaled Robin coefficient along the actual
article-coordinate boundary of the Costa hole. -/

noncomputable section
namespace SteklovLean.Costa

open Filter Set
open scoped NNReal Topology ContDiff

set_option maxHeartbeats 3000000

/-- The actual rescaled Robin coefficient, restricted to the article
parametrization of the Costa boundary, has uniform Holder error of order
`epsilon^2`. The parametrization is the unique radial graph-sphere root, so
the fixed-disk coefficient estimate applies to these boundary points. -/
theorem saddleRescaledSphereLevel_global_article_boundary_robin_error_holder
    (α : NNReal) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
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
            saddleRescaledBoundaryArticleCoordinate ε radius y
                (t + 2 * Real.pi) =
              saddleRescaledBoundaryArticleCoordinate ε radius y t) ∧
          HolderWith (Real.toNNReal (2 * C * ε ^ 2)) α
            (fun t : ℝ => costaSaddleNormalizedRobinCoefficientRescaled ε
              (saddleRescaledBoundaryArticleCoordinate ε radius y t) - 1) ∧
          (∀ t : ℝ,
            |costaSaddleNormalizedRobinCoefficientRescaled ε
                (saddleRescaledBoundaryArticleCoordinate ε radius y t) - 1| ≤
              C * ε ^ 2) := by
  obtain ⟨Kvalue, hKvalue, εvalue, hεvalue, hvalue⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_value_estimate
  obtain ⟨Kfirst, hKfirst, εfirst, hεfirst, hfirst⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_first_derivative_estimate
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  obtain ⟨C, hC, εcoef, hεcoef, hcoef⟩ :=
    costaSaddleNormalizedRobinCoefficient_rescaled_error_holder
      2 (by norm_num) α hα hα1
  let ε₀ : ℝ := min εvalue (min εfirst (min εroot
    (min εcoef (min (1 / (Kvalue + 1)) (1 / (Kfirst + 1))))))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    positivity
  have hCpos : 0 < C := hC
  refine ⟨C, hCpos, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεvalue' : ε < εvalue := lt_of_lt_of_le hεsmall (by dsimp [ε₀]; exact min_le_left _ _)
  have hεfirst' : ε < εfirst := lt_of_lt_of_le hεsmall (by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _) (min_le_left _ _))
  have hεroot' : ε < εroot := lt_of_lt_of_le hεsmall (by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεcoef' : ε < εcoef := lt_of_lt_of_le hεsmall (by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hεvalueK : ε < 1 / (Kvalue + 1) := lt_of_lt_of_le hεsmall (by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
  have hεfirstK : ε < 1 / (Kfirst + 1) := lt_of_lt_of_le hεsmall (by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))))
  have hcoefε := hcoef ε hε hεcoef'
  obtain ⟨radiusValue, hradiusValue, hperiodValue, hvalueSpec⟩ :=
    hvalue ε hε hεvalue' y hy
  obtain ⟨radiusFirst, hradiusFirst, hperiodFirst, hcurveFirst,
      hcurvePeriodFirst, hfirstSpec⟩ := hfirst ε hε hεfirst' y hy
  have hrootRadius : radiusValue = radiusFirst := by
    funext t
    have hdirectionNorm : ‖saddleUnitCircleDirection y t‖ = 1 :=
      saddleUnitCircleDirection_norm hy t
    obtain ⟨_r₀, _hr₀, hunique⟩ :=
      hroot ε hε hεroot' (saddleUnitCircleDirection y t) hdirectionNorm
    have hrootValue : radiusValue t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusValue t • saddleUnitCircleDirection y t) ∈
          saddleHorizontalChart.target ∧
        ‖ε • (radiusValue t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusValue t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 := by
      exact ⟨(hvalueSpec t).1, (hvalueSpec t).2.1, (hvalueSpec t).2.2.1⟩
    have hrootFirst : radiusFirst t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusFirst t • saddleUnitCircleDirection y t) ∈
          saddleHorizontalChart.target ∧
        ‖ε • (radiusFirst t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusFirst t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 := by
      exact ⟨(hfirstSpec t).1, (hfirstSpec t).2.1, (hfirstSpec t).2.2.1⟩
    exact (hunique (radiusValue t) hrootValue).trans
      (hunique (radiusFirst t) hrootFirst).symm
  let γ : ℝ → ℂ := saddleRescaledBoundaryArticleCoordinate ε radiusFirst y
  have hγvalue (t : ℝ) : ‖γ t‖ ≤ 2 := by
    have herror : ‖γ t - saddleUnitCircleDirection y t‖ ≤ Kvalue * ε ^ 2 := by
      simpa [γ, hrootRadius] using (hvalueSpec t).2.2.2
    have hdirectionNorm : ‖saddleUnitCircleDirection y t‖ = 1 :=
      saddleUnitCircleDirection_norm hy t
    have hKεsq : Kvalue * ε ^ 2 ≤ 1 := by
      have hεone : ε < 1 := by
        have hden : 1 < Kvalue + 1 := by linarith [hKvalue]
        have hfrac : 1 / (Kvalue + 1) < 1 :=
          (div_lt_one (by positivity)).2 hden
        exact lt_trans hεvalueK hfrac
      have hεsq : ε ^ 2 ≤ ε := by nlinarith [hε, hεone]
      have hKε : Kvalue * ε < 1 := by
        have hmul := mul_lt_mul_of_pos_left hεvalueK hKvalue
        have hratio : Kvalue * (1 / (Kvalue + 1)) < 1 := by
          have hdiv : Kvalue / (Kvalue + 1) < 1 :=
            (div_lt_one (by positivity)).2 (by linarith)
          calc
            Kvalue * (1 / (Kvalue + 1)) = Kvalue / (Kvalue + 1) := by ring
            _ < 1 := hdiv
        exact lt_trans hmul hratio
      calc
        Kvalue * ε ^ 2 ≤ Kvalue * ε := mul_le_mul_of_nonneg_left hεsq hKvalue.le
        _ ≤ 1 := hKε.le
    calc
      ‖γ t‖ ≤ ‖γ t - saddleUnitCircleDirection y t‖ +
          ‖saddleUnitCircleDirection y t‖ := by
        calc
          _ = ‖(γ t - saddleUnitCircleDirection y t) +
              saddleUnitCircleDirection y t‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      _ ≤ Kvalue * ε ^ 2 + 1 := by nlinarith [herror, hdirectionNorm]
      _ ≤ 2 := by linarith
  have hεfirstsq : Kfirst * ε ^ 2 ≤ 1 := by
    have hεone : ε < 1 := by
      have hden : 1 < Kfirst + 1 := by linarith [hKfirst]
      have hfrac : 1 / (Kfirst + 1) < 1 :=
        (div_lt_one (by positivity)).2 hden
      exact lt_trans hεfirstK hfrac
    have hεsq : ε ^ 2 ≤ ε := by nlinarith [hε, hεone]
    have hmul := mul_lt_mul_of_pos_left hεfirstK hKfirst
    have hratio : Kfirst * (1 / (Kfirst + 1)) < 1 := by
      have hdiv : Kfirst / (Kfirst + 1) < 1 :=
        (div_lt_one (by positivity)).2 (by linarith)
      calc
        Kfirst * (1 / (Kfirst + 1)) = Kfirst / (Kfirst + 1) := by ring
        _ < 1 := hdiv
    have hKε : Kfirst * ε < 1 := lt_trans hmul hratio
    calc
      Kfirst * ε ^ 2 ≤ Kfirst * ε := mul_le_mul_of_nonneg_left hεsq hKfirst.le
      _ ≤ 1 := hKε.le
  have hγderiv (t : ℝ) : ‖deriv γ t‖ ≤ 2 := by
    have herr :
        ‖deriv γ t - deriv (saddleUnitCircleDirection y) t‖ ≤ Kfirst * ε ^ 2 := by
      simpa [γ] using (hfirstSpec t).2.2.2
    have hcircle : ‖deriv (saddleUnitCircleDirection y) t‖ = 1 :=
      saddleUnitCircleDirection_fderiv_one_norm hy t
    calc
      ‖deriv γ t‖ ≤
          ‖deriv γ t - deriv (saddleUnitCircleDirection y) t‖ +
            ‖deriv (saddleUnitCircleDirection y) t‖ := by
        calc
          _ = ‖(deriv γ t - deriv (saddleUnitCircleDirection y) t) +
              deriv (saddleUnitCircleDirection y) t‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      _ ≤ 2 := by nlinarith [herr, hcircle, hεfirstsq]
  have hγdiff : Differentiable ℝ γ :=
    hcurveFirst.differentiable (by norm_num)
  have hγlip : LipschitzWith 2 γ := by
    apply lipschitzWith_of_nnnorm_deriv_le hγdiff
    intro t
    exact_mod_cast hγderiv t
  let qcurve : ℝ → Metric.closedBall (0 : ℂ) 2 := fun t =>
    ⟨γ t, by
      change dist (γ t) 0 ≤ 2
      simpa only [dist_zero_right] using hγvalue t⟩
  have hqcurveLipschitz : LipschitzWith 2 qcurve :=
    LipschitzWith.of_dist_le_mul (fun t s => by
      change dist (γ t) (γ s) ≤ (2 : ℝ) * dist t s
      exact hγlip.dist_le_mul t s)
  let f : Metric.closedBall (0 : ℂ) 2 → ℝ := fun z ↦
    costaSaddleNormalizedRobinCoefficientRescaled ε z - 1
  let boundaryError : ℝ → ℝ := fun t ↦ f (qcurve t)
  have hCcast : (Real.toNNReal (C * ε ^ 2) : ℝ) = C * ε ^ 2 :=
    Real.coe_toNNReal _ (by positivity)
  have hboundaryBound (t s : ℝ) :
      dist (boundaryError t) (boundaryError s) ≤
        (2 * C * ε ^ 2) * dist t s ^ (α : ℝ) := by
    have hαle : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
    have hpow2 : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
      calc
        (2 : ℝ) ^ (α : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hαle
        _ = 2 := by norm_num
    have hcurveDist : dist (qcurve t) (qcurve s) ≤ 2 * dist t s := by
      exact hqcurveLipschitz.dist_le_mul t s
    have hcurveDistPow :
        dist (qcurve t) (qcurve s) ^ (α : ℝ) ≤
          (2 * dist t s) ^ (α : ℝ) :=
      Real.rpow_le_rpow (dist_nonneg) hcurveDist (by exact_mod_cast hα.le)
    have hfactor : (2 * dist t s) ^ (α : ℝ) ≤
        2 * dist t s ^ (α : ℝ) := by
      rw [Real.mul_rpow (by norm_num) dist_nonneg]
      calc
        2 ^ (α : ℝ) * dist t s ^ (α : ℝ) ≤
            2 * dist t s ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right hpow2
            (Real.rpow_nonneg (dist_nonneg) _)
        _ = _ := rfl
    have hholder := hcoefε.1.dist_le (qcurve t) (qcurve s)
    have herrorDist : dist (boundaryError t) (boundaryError s) =
        dist (f (qcurve t)) (f (qcurve s)) := rfl
    rw [herrorDist]
    calc
      dist (f (qcurve t)) (f (qcurve s)) ≤
          (C * ε ^ 2) * dist (qcurve t) (qcurve s) ^ (α : ℝ) := by
            simpa only [f, hCcast] using hholder
      _ ≤ (C * ε ^ 2) * (2 * dist t s) ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_left hcurveDistPow (by positivity)
      _ ≤ (2 * C * ε ^ 2) * dist t s ^ (α : ℝ) := by
        calc
          _ ≤ (C * ε ^ 2) * (2 * dist t s ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left hfactor (by positivity)
          _ = _ := by ring
  have hcastBoundary :
      (Real.toNNReal (2 * C * ε ^ 2) : ℝ) = 2 * C * ε ^ 2 :=
    Real.coe_toNNReal _ (by positivity)
  have hboundaryHolder : HolderWith (Real.toNNReal (2 * C * ε ^ 2)) α boundaryError := by
    apply compactHolderWith_of_dist_bound α _ boundaryError
    intro t s
    change dist (boundaryError t) (boundaryError s) ≤
      (Real.toNNReal (2 * C * ε ^ 2) : ℝ) * dist t s ^ (α : ℝ)
    rw [hcastBoundary]
    exact hboundaryBound t s
  refine ⟨radiusFirst, hradiusFirst, hperiodFirst, ?_, hcurveFirst,
    hcurvePeriodFirst, ?_, ?_⟩
  · intro t
    exact ⟨(hfirstSpec t).1, (hfirstSpec t).2.1, (hfirstSpec t).2.2.1⟩
  · simpa only [boundaryError, f, qcurve, γ] using hboundaryHolder
  · intro t
    have hvalueBound := hcoefε.2 (qcurve t)
    simpa only [f, qcurve, γ] using hvalueBound

end SteklovLean.Costa
