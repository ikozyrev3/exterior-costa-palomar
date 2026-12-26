module

public import SteklovLean.Costa.ArticleRobinBoundaryCoverage
public import SteklovLean.Costa.SaddleRobinBoundaryParameterHolder

@[expose] public section

/-! Uniform geometric lower bound for the actual article conformal factor on
the shrinking Costa boundary, and its consequence for the Robin trace form. -/

noncomputable section
namespace SteklovLean.Costa

open Set
open scoped ContDiff NNReal

/-- The actual article conformal factor has uniform upper and lower bounds on every
sufficiently small physical Costa frontier. The proof covers the whole
frontier by the article's true saddle graph-sphere curve, synchronizes its
radial root with the coefficient-error family, and converts the coefficient
bound `pi*exp(-phi) <= 3/2` using the actual saddle metric density. -/
theorem costaPhysicalHoleBoundary_conformalFactor_uniform_bounds
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, ∃ (_ : 0 < ε₀), ∃ (hε₀atlas : ε₀ ≤ costaBoundaryAtlasRadius hHM),
        ∀ ε : ℝ, ∀ _hε : 0 < ε, ∀ hεsmall : ε < ε₀,
        ∀ q : CostaPhysicalHoleBoundary ε,
          let d := Real.exp (costaConformalLogFactor
            (costaPhysicalBoundaryToRegular hHM ε
              (hεsmall.trans_le hε₀atlas) q))
          2 * Real.pi / 3 ≤ d ∧ d ≤ 2 * Real.pi := by
  obtain ⟨εcurve, hεcurve, hglobal⟩ :=
    costaPhysicalHoleBoundary_global_article_curve_eq_implies_period hHM
  obtain ⟨C, hC, εerror, hεerror, herror⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_robin_error_holder
      (1 / 2 : ℝ≥0) (by norm_num) (by norm_num)
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  let δ : ℝ := 1 / (2 * (C + 1))
  let ε₀ : ℝ := min (min (costaBoundaryAtlasRadius hHM) εcurve)
    (min εerror (min εroot δ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδlt1 : δ < 1 := by
    dsimp [δ]
    rw [div_lt_one (by positivity)]
    linarith [hC]
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min (lt_min (costaBoundaryAtlasRadius_pos hHM) hεcurve)
      (lt_min hεerror (lt_min hεroot hδ))
  have hε₀atlas : ε₀ ≤ costaBoundaryAtlasRadius hHM := by
    dsimp [ε₀]
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  refine ⟨ε₀, hε₀, hε₀atlas, ?_⟩
  intro ε hε hεsmall q
  have hεcurve' : ε < εcurve :=
    lt_of_lt_of_le hεsmall (by
      dsimp [ε₀]
      exact le_trans (min_le_left _ _) (min_le_right _ _))
  have hεerror' : ε < εerror :=
    lt_of_lt_of_le hεsmall (by
      dsimp [ε₀]
      exact le_trans (min_le_right _ _) (min_le_left _ _))
  have hεroot' : ε < εroot :=
    lt_of_lt_of_le hεsmall (by
      dsimp [ε₀]
      exact le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεδ : ε < δ :=
    lt_of_lt_of_le hεsmall (by
      dsimp [ε₀]
      exact le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hεatlas : ε < costaBoundaryAtlasRadius hHM :=
    lt_of_lt_of_le hεsmall hε₀atlas
  have hεlt1 : ε < 1 := lt_trans hεδ hδlt1
  have hεsq : ε ^ 2 < δ := by
    have hprod : 0 < ε * (1 - ε) := mul_pos hε (by linarith)
    nlinarith [hprod]
  have hCδ : C * δ < 1 / 2 := by
    dsimp [δ]
    have hden : 0 < 2 * (C + 1) := by positivity
    field_simp [ne_of_gt hden]
    nlinarith [hC]
  have hCεsq : C * ε ^ 2 < 1 / 2 := by
    calc
      C * ε ^ 2 < C * δ := mul_lt_mul_of_pos_left hεsq hC
      _ < 1 / 2 := hCδ
  obtain ⟨radius, _hradius, _hperiod, hlevel, _hcoordinate, _hcoordinatePeriod,
      _hlift, _hfront, hcoverage, _hzball, _hunique⟩ :=
    hglobal ε hε hεcurve'
  obtain ⟨radiusError, _hradiusError, _hperiodError, hlevelError,
      _hcurveError, _hcurveErrorPeriod, _herrorHolder, herrorBound⟩ :=
    herror ε hε hεerror' (1 : ℂ) (by norm_num)
  have hradiusEq : radius = radiusError := by
    funext t
    have hdirectionNorm : ‖saddleUnitCircleDirection (1 : ℂ) t‖ = 1 :=
      saddleUnitCircleDirection_norm (by norm_num) t
    obtain ⟨_r₀, _hr₀, hunique⟩ :=
      hroot ε hε hεroot'
        (saddleUnitCircleDirection (1 : ℂ) t) hdirectionNorm
    have hrootG : radius t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radius t • saddleUnitCircleDirection (1 : ℂ) t) ∈
          saddleHorizontalChart.target ∧
        ‖ε • (radius t • saddleUnitCircleDirection (1 : ℂ) t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radius t • saddleUnitCircleDirection (1 : ℂ) t)) ^ 2 = ε ^ 2 :=
      hlevel t
    have hrootE : radiusError t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusError t • saddleUnitCircleDirection (1 : ℂ) t) ∈
          saddleHorizontalChart.target ∧
        ‖ε • (radiusError t • saddleUnitCircleDirection (1 : ℂ) t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusError t • saddleUnitCircleDirection (1 : ℂ) t)) ^ 2 = ε ^ 2 :=
      hlevelError t
    exact (hunique (radius t) hrootG).trans
      (hunique (radiusError t) hrootE).symm
  let γ : ℝ → ℂ := saddleRescaledBoundaryArticleCoordinate ε radius 1
  have hcoefficientUpper (t : ℝ) :
      1 / 2 ≤ costaSaddleNormalizedRobinCoefficientRescaled ε (γ t) ∧
      costaSaddleNormalizedRobinCoefficientRescaled ε (γ t) ≤ 3 / 2 := by
    have herr : |costaSaddleNormalizedRobinCoefficientRescaled ε
        (saddleRescaledBoundaryArticleCoordinate ε radius 1 t) - 1| ≤
          C * ε ^ 2 := by
      simpa [γ, hradiusEq] using herrorBound t
    have habs := abs_le.mp herr
    dsimp [γ]
    constructor <;> linarith
  have hqcoverage := hcoverage q.val q.property
  obtain ⟨t, ht, hq⟩ := hqcoverage
  let z : ℂ := omega + ((ε / Real.pi : ℝ) : ℂ) * γ t
  have hqprojection : q.val = costaTorusProjection z := by
    simpa [z, γ] using hq
  have hqregular : q.val ∈ costaRegularTorusDomain :=
    costaPhysicalBoundary_mem_regular hHM ε hεatlas q
  have hzregular : z ∈ costaRegularParameters := by
    apply (mem_costaRegularTorusDomain z).mp
    change costaTorusProjection z ∈ costaRegularTorusDomain
    rw [← hqprojection]
    exact hqregular
  let p : costaRegularTorusOpen := ⟨q.val, hqregular⟩
  have hp : p = costaPhysicalBoundaryToRegular hHM ε hεatlas q := rfl
  have hdensity : costaSaddleMetricDensity z = costaConformalMetricFactor p := by
    rw [costaSaddleMetricDensity_eq_conformalMetricFactor z hzregular]
    congr 1
    apply Subtype.ext
    exact hqprojection.symm
  have hzsmul : omega + (ε / Real.pi) • γ t = z := by
    dsimp [z]
  have hcoefficient :
      costaSaddleNormalizedRobinCoefficientRescaled ε (γ t) =
        Real.pi / Real.exp (costaConformalLogFactor p) := by
    calc
      costaSaddleNormalizedRobinCoefficientRescaled ε (γ t) =
          Real.pi / Real.sqrt (costaSaddleMetricDensity z) := by
        simp only [costaSaddleNormalizedRobinCoefficientRescaled,
          costaSaddleNormalizedRobinCoefficient, costaSaddleMetricRoot]
        rw [hzsmul]
      _ = Real.pi / Real.sqrt (costaConformalMetricFactor p) := by
        rw [hdensity]
      _ = Real.pi / Real.exp (costaConformalLogFactor p) := by
        rw [← exp_costaConformalLogFactor]
  have hdiv : Real.pi / Real.exp (costaConformalLogFactor p) ≤ 3 / 2 := by
    rw [← hcoefficient]
    exact (hcoefficientUpper t).2
  have hmul := (div_le_iff₀ (Real.exp_pos _)).mp hdiv
  have hl := (hcoefficientUpper t).1
  rw [hcoefficient, le_div_iff₀ (Real.exp_pos _)] at hl
  rw [hp] at hmul hl
  constructor <;> linarith

/-- The actual article conformal factor stays uniformly positive on every
sufficiently small physical Costa frontier. The proof covers the whole
frontier by the article's true saddle graph-sphere curve, synchronizes its
radial root with the coefficient-error family, and converts the coefficient
bound `pi*exp(-phi) <= 3/2` using the actual saddle metric density. -/
theorem costaPhysicalHoleBoundary_conformalFactor_uniform_lower_bound
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, ∃ (_ : 0 < ε₀), ∃ (hε₀atlas : ε₀ ≤ costaBoundaryAtlasRadius hHM),
        ∀ ε : ℝ, ∀ _hε : 0 < ε, ∀ hεsmall : ε < ε₀,
        ∀ q : CostaPhysicalHoleBoundary ε,
          2 * Real.pi / 3 ≤ Real.exp (costaConformalLogFactor
            (costaPhysicalBoundaryToRegular hHM ε
              (hεsmall.trans_le hε₀atlas) q)) := by
  obtain ⟨δ, hd, ha, h⟩ := costaPhysicalHoleBoundary_conformalFactor_uniform_bounds hHM
  exact ⟨δ, hd, ha, fun ε hε hs q => (h ε hε hs q).1⟩


end SteklovLean.Costa
