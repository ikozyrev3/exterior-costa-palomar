module

public import SteklovLean.Costa.ActualGTChartCompatibility
public import SteklovLean.Costa.ActualGTProblemAssembly
public import SteklovLean.Costa.ActualGTRobinArticleZControl
public import SteklovLean.Costa.SaddleArticlePhysicalLevelStrip

@[expose] public section

/-! Instantiate the actual Costa GT oblique problem from the global families
at one physical boundary point. Every independently selected family is
identified by the exact graph-sphere root condition before its controls are
transferred to the Robin-data chart. -/

noncomputable section
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 200000
namespace SteklovLean.Costa

open Set Metric Manifold Bundle
open scoped NNReal ContDiff Manifold Bundle

/-- The coefficient-control tuple shared by the global article families. Its
spatial dilation is fixed by the global level-collar constant, so none of its
entries depend on the hole scale, source, boundary direction, or chart center. -/
noncomputable def costaActualGTFlatObliqueUniformControls
    (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (C : ℝ≥0) (L : ℝ) (hL : 0 < L) :
    CostaGTFlatObliqueControls := by
  let δ : ℝ := min (1 / 128 : ℝ) (1 / (16 * L))
  let ρ : ℝ := 16 * δ
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (by norm_num) (by positivity)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hμ : 0 < 1 / (8 * ρ) := by positivity
  let r : ℝ≥0 := Real.toNNReal ρ
  let Mpot : ℝ≥0 := costaGTScaledPotentialUniformConstant α hα1.le
  let C₁ : ℝ≥0 := 32 * r ^ (α : ℝ)
  let C₂ : ℝ≥0 := 64 * r ^ (α : ℝ)
  let C₃ : ℝ≥0 := r * (32 * C + 4608) * r ^ (α : ℝ)
  let Hβ₁ : ℝ≥0 := Real.toNNReal ((8 * ρ)⁻¹) *
    ((Real.toNNReal (8 : ℝ) *
      ((128 : ℝ≥0) + (68 : ℝ≥0) * (2 : ℝ≥0) ^ (α : ℝ)) *
      (Real.toNNReal (1 / 8 : ℝ)) ^ (α : ℝ)) *
      (Real.toNNReal (8 * ρ)) ^ (α : ℝ))
  let Hβ₂ : ℝ≥0 := Real.toNNReal ((8 * ρ)⁻¹) *
    ((Real.toNNReal (8 : ℝ) *
      ((256 : ℝ≥0) + (136 : ℝ≥0) * (2 : ℝ≥0) ^ (α : ℝ)) *
      (Real.toNNReal (1 / 8 : ℝ)) ^ (α : ℝ)) *
      (Real.toNNReal (8 * ρ)) ^ (α : ℝ))
  let Bβ₁ : ℝ≥0 := Real.toNNReal (32 / (8 * ρ))
  let Bβ₂ : ℝ≥0 := Real.toNNReal (64 / (8 * ρ))
  exact {
    alpha := α
    alpha_pos := hα
    alpha_lt_one := hα1
    ellipticityLower := 1 / 3
    ellipticityLower_pos := by norm_num
    ellipticityUpper := 3
    ellipticityUpper_pos := by norm_num
    coefficientBound := max 4 Mpot
    coefficientHolder := max (max C₁ C₂) (max C₃ Mpot)
    obliqueLower := 1 / (8 * ρ)
    obliqueLower_pos := hμ
    boundaryVectorBound := max Bβ₁ Bβ₂
    boundaryVectorHolder := max Hβ₁ Hβ₂
  }

/-- The intrinsic article-scaled Robin datum used as the boundary-data slot
in every actual tangent-chart GT problem.  Its definition is independent of
the selected boundary center and chart. -/
noncomputable def costaActualGTArticleRobinZData
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεop : ε < costaWeightedRobinOperatorRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) : ℝ := by
  let hεnormal := hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  let f := costaWeightedSourceBoundaryRobinContinuousOperator
    hHM ε hε hεnormal α u
  let hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f :=
    (costaWeightedRobinOperator_function_class
      hHM ε hε hεop α hα u).1
  exact ‖f‖ + ε * ‖costaBoundaryArclengthDerivativeCMap
      hHM ε hε hεnormal f hf‖ +
    ε ^ (1 + (α : ℝ)) * (nnHolderNorm α
      (costaBoundaryArclengthDerivative hHM ε hε hεnormal f) : ℝ)

/-- A global chart-family witness now keeps the analytic GT problem tied to
the exact Costa chart that produced it. The field identities are recorded
separately from the Schauder conclusion, so later geometric transfers can
inspect the actual solution and one-sided Hessian. -/
structure CostaActualGTChartAssembly
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (t₀ : ℝ) (K : CostaGTFlatObliqueControls) where
  alpha_eq : K.alpha = α
  scale_lt : ε < costaArticleScaleRadius hHM
  epsilon_target : ε < costaWeightedSourceValueHolderRadius hHM
  epsilon_robin : ε < costaWeightedRobinOperatorRadius hHM
  gamma : ℝ → ℂ
  gamma_smooth : ContDiff ℝ ∞ gamma
  rho : ℝ
  delta : ℝ
  chart : CostaBoundaryProjectionFlatteningChart gamma t₀
  rho_pos : 0 < rho
  rho_le : rho ≤ 1 / 8
  delta_pos : 0 < delta
  rho_eq : rho = 16 * delta
  delta_small : delta ≤ 1 / 128
  level_closed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
    |r - chart.graphFunction x| ≤ delta →
      (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
        (costaArticleGraphAffineMap gamma t₀ (ε / Real.pi) omega (x, r)) ↔
        r ≤ chart.graphFunction x)
  level_interior : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
    |r - chart.graphFunction x| ≤ delta →
      (ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
        (costaArticleGraphAffineMap gamma t₀ (ε / Real.pi) omega (x, r)) ↔
        r < chart.graphFunction x)
  speed_lower : (1 / 2 : ℝ) ≤ ‖deriv gamma t₀‖
  speed_upper : ‖deriv gamma t₀‖ ≤ 2
  acceleration_bound : ∀ t : ℝ, ‖deriv (deriv gamma) t‖ ≤ 2
  curve_third_derivative_bound_constant : ℝ≥0
  curve_third_derivative_bound : ∀ t : ℝ,
    ‖iteratedDeriv 3 gamma t‖ ≤ (curve_third_derivative_bound_constant : ℝ)
  direction : ℂ
  direction_norm : ‖direction‖ = 1
  boundaryRadius : ℝ → ℝ
  boundaryRadius_smooth : ContDiff ℝ ∞ boundaryRadius
  boundaryRadius_spec : ∀ t : ℝ,
    boundaryRadius t ∈ Ioo (1 / 2) (3 / 2) ∧
      ε • (boundaryRadius t • saddleUnitCircleDirection direction t) ∈
        saddleHorizontalChart.target ∧
      ‖ε • (boundaryRadius t • saddleUnitCircleDirection direction t)‖ ^ 2 +
        saddleGraphHeight
          (ε • (boundaryRadius t • saddleUnitCircleDirection direction t)) ^ 2 = ε ^ 2
  gamma_eq : gamma = saddleRescaledBoundaryArticleCoordinate ε boundaryRadius direction
  problem : CostaGTFlatObliqueProblem K
  problem_boundary_sup_eq_robin_data :
    (problem.boundarySup : ℝ) =
      costaActualGTArticleRobinZData hHM ε hε epsilon_robin α
        (alpha_eq ▸ K.alpha_lt_one).le u
  problem_data_sum_bound :
    (costaActualGTFlatObliqueDataSize problem : ℝ) ≤
      ((1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
        (3 / (32 * Real.pi))) * ‖u.val.1‖ +
      (1 / (4 * Real.pi ^ 2)) *
        ‖costaWeightedHoleJacobi hHM ε hε epsilon_target α
          (alpha_eq ▸ K.alpha_lt_one).le u‖ +
      22 * (problem.boundarySup : ℝ))
  problem_solution_eq : problem.solution =
    costaActualGTWeightedSourceLocalSolution hHM ε hε α u gamma t₀ rho chart
  problem_gradient_eq : problem.solutionGradient =
    costaGTClosedSquareGradient
      (costaActualGTWeightedSourceLocalSolution hHM ε hε α u gamma t₀ rho chart)
  problem_hessian_eq : problem.solutionHessian =
    costaGTClosedSquareHessian problem.solution

/-- For every sufficiently small physical hole, source, and actual boundary
center, the global geometric, coefficient, source, Robin-vector, and Robin-data
families assemble into a genuine actual Costa flat-oblique problem with one
control tuple independent of the scale, direction, source, and chart center.
The global Step 1 of the article is a separate theorem. -/
theorem costaActualGTFlatObliqueProblem_global_chart
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∃ K : CostaGTFlatObliqueControls,
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∃ Ccurve : ℝ≥0, 0 < Ccurve ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 →
        ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
          ∀ t₀ : ℝ,
              ∃ W : CostaActualGTChartAssembly hHM ε hε α u t₀ K,
                W.direction = y ∧ W.rho = ρ₀ ∧
                  W.curve_third_derivative_bound_constant = Ccurve := by
  obtain ⟨C, hC, εpot, hεpot, hpot⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_GT_scaled_operator_and_potential_controls
      α hα1.le
  obtain ⟨εvec, hεvec, hvec⟩ :=
    saddleRescaledSphereLevel_global_article_GT_robin_vector_controls_at_radius
      α hα hα1
  obtain ⟨εdata, hεdata, hdata⟩ :=
    costaActualRobinBoundaryData_article_tangent_chart_Z_estimate hHM α hα hα1
  obtain ⟨L, hL, εcollar, hεcollar, hcollar⟩ :=
    costaActualArticleGraph_fixed_superlevel_collar hHM
  let K₀ := costaActualGTFlatObliqueUniformControls α hα hα1 C L hL
  let δ : ℝ := min (1 / 128 : ℝ) (1 / (16 * L))
  let ρ : ℝ := 16 * δ
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (by norm_num) (by positivity)
  have hδsmall : δ ≤ 1 / 128 := by
    dsimp [δ]
    exact min_le_left _ _
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρeq : ρ = 16 * δ := rfl
  have hρle : ρ ≤ 1 / 8 := by
    dsimp [ρ]
    calc
      16 * δ ≤ 16 * (1 / 128) := mul_le_mul_of_nonneg_left hδsmall (by norm_num)
      _ = 1 / 8 := by norm_num
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  obtain ⟨_, _, _, εnormal, hεnormal, hnormal⟩ :=
    costaPhysicalHoleBoundary_article_unit_normal_eq_flat_outward hHM
  have hεscalePos : 0 < costaArticleScaleRadius hHM := costaArticleScaleRadius_pos hHM
  have hεtargetPos : 0 < costaWeightedSourceValueHolderRadius hHM :=
    costaWeightedSourceValueHolderRadius_pos hHM
  have hεopPos : 0 < costaWeightedRobinOperatorRadius hHM :=
    costaWeightedRobinOperatorRadius_pos hHM
  let ε₈ := min (costaWeightedRobinOperatorRadius hHM) (1 / 2 : ℝ)
  let ε₇ := min (costaWeightedSourceValueHolderRadius hHM) ε₈
  let ε₆ := min (costaArticleScaleRadius hHM) ε₇
  let ε₅ := min εroot ε₆
  let ε₄ := min εnormal ε₅
  let ε₃ := min εcollar ε₄
  let ε₂ := min εdata ε₃
  let ε₁ := min εvec ε₂
  let ε₀ := min εpot ε₁
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀, ε₁, ε₂, ε₃, ε₄, ε₅, ε₆, ε₇, ε₈]
    exact lt_min hεpot (lt_min hεvec (lt_min hεdata
      (lt_min hεcollar (lt_min hεnormal (lt_min hεroot
        (lt_min hεscalePos (lt_min hεtargetPos
          (lt_min hεopPos (by norm_num)))))))))
  refine ⟨ε₀, hε₀, K₀, ρ, hρ, C, hC, ?_⟩
  intro ε hε hεsmall y hy u t₀
  have hεsmall₁ : ε < ε₁ := (lt_min_iff.mp (by simpa [ε₀] using hεsmall)).2
  rcases lt_min_iff.mp hεsmall₁ with ⟨hεvec', hεsmall₂⟩
  rcases lt_min_iff.mp hεsmall₂ with ⟨hεdata', hεsmall₃⟩
  rcases lt_min_iff.mp hεsmall₃ with ⟨hεcollar', hεsmall₄⟩
  rcases lt_min_iff.mp hεsmall₄ with ⟨hεnormal', hεsmall₅⟩
  rcases lt_min_iff.mp hεsmall₅ with ⟨hεroot', hεsmall₆⟩
  rcases lt_min_iff.mp hεsmall₆ with ⟨hεscale, hεsmall₇⟩
  rcases lt_min_iff.mp hεsmall₇ with ⟨hεtarget, hεsmall₈⟩
  rcases lt_min_iff.mp hεsmall₈ with ⟨hεop, hεhalf⟩
  have hεpot' : ε < εpot := (lt_min_iff.mp (by simpa [ε₀] using hεsmall)).1
  have hεle : ε ≤ 1 := by linarith
  obtain ⟨radiusPot, hcontPot, _hperiodPot, hcurvePot, _hcurvePeriodPot,
      hspecPot, hchartsPot⟩ := hpot ε hε hεpot' y hy
  obtain ⟨radiusVec, _hcontVec, _hcurveVec, hspeedVec, hspecVec,
      hchartsVec⟩ := hvec ε hε hεvec' y hy
  obtain ⟨radiusData, hcontData, hspecData, hcurveData, hfront,
      hdataReading, hchartsData⟩ :=
    hdata ε hε hεdata' hεop y hy u
  obtain ⟨radiusCollar, _hcontCollar, _hcurveCollar, hspeedCollar,
      hchartsCollar⟩ := hcollar ε hε hεcollar' y hy
  obtain ⟨radiusNormal, _hcontNormal, _hperiodNormal, hspecNormal,
      _hcurveNormal, _hspeedNormal, _hpositionNormal, hnormalFamily⟩ :=
    hnormal ε hε hεnormal' y hy
  have huniqueAt : ∀ t : ℝ, ∀ r₁ r₂ : ℝ,
      (r₁ ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (r₁ • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (r₁ • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight (ε • (r₁ • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2) →
      (r₂ ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (r₂ • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (r₂ • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight (ε • (r₂ • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2) →
      r₁ = r₂ := by
    intro t r₁ r₂ h₁ h₂
    obtain ⟨r, hr, huniq⟩ :=
      hroot ε hε hεroot' (saddleUnitCircleDirection y t)
        (saddleUnitCircleDirection_norm hy t)
    exact (huniq r₁ h₁).trans (huniq r₂ h₂).symm
  have hrootPot : ∀ t : ℝ,
      radiusPot t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusPot t • saddleUnitCircleDirection y t) ∈
          saddleHorizontalChart.target ∧
        ‖ε • (radiusPot t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight (ε • (radiusPot t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 :=
    fun t => ⟨(hspecPot t).1, (hspecPot t).2.1, (hspecPot t).2.2.1⟩
  have hrootCollar : ∀ t : ℝ,
      radiusCollar t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusCollar t • saddleUnitCircleDirection y t) ∈
          saddleHorizontalChart.target ∧
        ‖ε • (radiusCollar t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusCollar t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 :=
    fun t => (hspeedCollar t).2.2
  have hradPotData : radiusPot = radiusData :=
    costaRescaledBoundaryRadius_eq_of_rootSpec ε y radiusPot radiusData huniqueAt
      hrootPot hspecData
  have hradVecData : radiusVec = radiusData :=
    costaRescaledBoundaryRadius_eq_of_rootSpec ε y radiusVec radiusData huniqueAt
      hspecVec hspecData
  have hradCollarData : radiusCollar = radiusData :=
    costaRescaledBoundaryRadius_eq_of_rootSpec ε y radiusCollar radiusData huniqueAt
      hrootCollar hspecData
  have hradNormalData : radiusNormal = radiusData :=
    costaRescaledBoundaryRadius_eq_of_rootSpec ε y radiusNormal radiusData huniqueAt
      hspecNormal hspecData
  subst radiusPot
  subst radiusVec
  subst radiusCollar
  subst radiusNormal
  let γ := saddleRescaledBoundaryArticleCoordinate ε radiusData y
  have hcurve : ContDiff ℝ ∞ γ := by simpa [γ] using hcurveData
  have hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2 := by
    intro t
    simpa [γ] using (hspeedVec t).2
  have hthird : ∀ t : ℝ, ‖iteratedDeriv 3 γ t‖ ≤ (C : ℝ) := by
    intro t
    simpa [γ] using (hspecPot t).2.2.2.2.2
  have hspeedLower : ∀ t : ℝ, (1 / 2 : ℝ) ≤ ‖deriv γ t‖ := by
    intro t
    simpa [γ] using (hspeedVec t).1
  have hspeedUpper : ∀ t : ℝ, ‖deriv γ t‖ ≤ 2 := by
    intro t
    have hEq :
        saddleRescaledBoundaryArticleCoordinate ε radiusData y = γ := rfl
    rw [← congrFun (congrArg deriv hEq) t]
    exact (hspeedCollar t).2.1
  obtain ⟨cPot, hcoeffPotFamily, hpotentialPotFamily⟩ := hchartsPot t₀
  obtain ⟨cCollar, _hgraphSlopeCollar, hcollarBand⟩ := hchartsCollar t₀
  obtain ⟨cData, hbChart, _hbInterior, _hbContinuous, hbValue,
      hbDerivative, hbDerivativeHolder, _hbDerivativeContinuous⟩ := hchartsData t₀
  have hclosedCollar : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - cCollar.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ cCollar.graphFunction x) := by
    intro x hx r hr
    exact (hcollarBand x hx r (by simpa [δ] using hr)).1
  have hinteriorCollar : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - cCollar.graphFunction x| ≤ δ →
        (ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r < cCollar.graphFunction x) := by
    intro x hx r hr
    exact (hcollarBand x hx r (by simpa [δ] using hr)).2
  let Flevel : ℝ × ℝ → ℝ := fun p =>
    (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
      (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega p)
  have hcollarData := costaGTPhysicalLevelCollars_chart_transfer
    cCollar cData Flevel hclosedCollar hinteriorCollar
  have hclosed := hcollarData.1
  have hinterior := hcollarData.2
  have hgraphSlope : ∀ x ∈ Metric.closedBall 0 (1 / 32 : ℝ),
      ‖deriv cData.graphFunction x‖ ≤ 1 := by
    intro x hx
    exact cData.graph_deriv_norm_le_one γ hcurve hsecond t₀
      (hspeedLower t₀) x hx
  have hcoeffPot := hcoeffPotFamily ρ hρ hρle
  have hρcoe : (Real.toNNReal ρ : ℝ) = ρ := Real.coe_toNNReal _ hρ.le
  have hρcoePos : 0 < (Real.toNNReal ρ : ℝ) := by rw [hρcoe]; exact hρ
  have hρcoeLe : (Real.toNNReal ρ : ℝ) ≤ 1 / 8 := by rw [hρcoe]; exact hρle
  have hcoeff := costaGTScaledFlattenedLaplacianControls_chart_transfer
    (γ := γ) (t₀ := t₀) (ρ := Real.toNNReal ρ) (α := α)
    (H := 32 * C + 4608)
    hρcoePos hρcoeLe cPot cData hcoeffPot
  have hpotentialPot := hpotentialPotFamily ρ hρ hρle
  have hpotential := costaGTScaledJacobiPotential_controls_chart_transfer
    (ε := ε) (ρ := ρ) hρ hρle cPot cData hpotentialPot
  have hvector := hchartsVec t₀ cData ρ hρ hρle
  let Hβ₁ : ℝ≥0 := Real.toNNReal ((8 * ρ)⁻¹) *
    ((Real.toNNReal (8 : ℝ) *
      ((128 : ℝ≥0) + (68 : ℝ≥0) * (2 : ℝ≥0) ^ (α : ℝ)) *
      (Real.toNNReal (1 / 8 : ℝ)) ^ (α : ℝ)) *
      (Real.toNNReal (8 * ρ)) ^ (α : ℝ))
  let Hβ₂ : ℝ≥0 := Real.toNNReal ((8 * ρ)⁻¹) *
    ((Real.toNNReal (8 : ℝ) *
      ((256 : ℝ≥0) + (136 : ℝ≥0) * (2 : ℝ≥0) ^ (α : ℝ)) *
      (Real.toNNReal (1 / 8 : ℝ)) ^ (α : ℝ)) *
      (Real.toNNReal (8 * ρ)) ^ (α : ℝ))
  have hβ₁ : HolderOnWith Hβ₁ α
      (costaGTScaledBeta1 ρ
        (costaGTActualFlattenedRobinBeta1 cData.graphFunction
          (costaArticleRobinScaleOnTangentChart ε t₀ γ cData)))
      costaGTBoundaryInterval := by
    simpa [Hβ₁] using hvector.1
  have hβ₂ : HolderOnWith Hβ₂ α
      (costaGTScaledBeta2 ρ
        (costaGTActualFlattenedRobinBeta2 cData.graphFunction
          (costaArticleRobinScaleOnTangentChart ε t₀ γ cData)))
      costaGTBoundaryInterval := by
    simpa [Hβ₂] using hvector.2.1
  let Bβ₁ : ℝ≥0 := Real.toNNReal (32 / (8 * ρ))
  let Bβ₂ : ℝ≥0 := Real.toNNReal (64 / (8 * ρ))
  have hBβ₁ : (Bβ₁ : ℝ) = 32 / (8 * ρ) := by
    change (Real.toNNReal (32 / (8 * ρ)) : ℝ) = 32 / (8 * ρ)
    exact Real.coe_toNNReal (32 / (8 * ρ)) (by positivity)
  have hBβ₂ : (Bβ₂ : ℝ) = 64 / (8 * ρ) := by
    change (Real.toNNReal (64 / (8 * ρ)) : ℝ) = 64 / (8 * ρ)
    exact Real.coe_toNNReal (64 / (8 * ρ)) (by positivity)
  have hβbounds : ∀ x ∈ costaGTBoundaryInterval,
      |costaGTScaledBeta1 ρ
          (costaGTActualFlattenedRobinBeta1 cData.graphFunction
            (costaArticleRobinScaleOnTangentChart ε t₀ γ cData)) x| ≤ (Bβ₁ : ℝ) ∧
      |costaGTScaledBeta2 ρ
          (costaGTActualFlattenedRobinBeta2 cData.graphFunction
            (costaArticleRobinScaleOnTangentChart ε t₀ γ cData)) x| ≤ (Bβ₂ : ℝ) ∧
      1 / (8 * ρ) ≤ costaGTScaledBeta2 ρ
          (costaGTActualFlattenedRobinBeta2 cData.graphFunction
            (costaArticleRobinScaleOnTangentChart ε t₀ γ cData)) x := by
    intro x hx
    rcases hvector.2.2 x hx with ⟨h₁, h₂, h₃⟩
    exact ⟨by simpa [hBβ₁] using h₁,
      by simpa [hBβ₂] using h₂, h₃⟩
  have hμ : 0 < 1 / (8 * ρ) := by positivity
  let hεnormalData := hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)
  let hεatlasData := hεnormalData.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hεatlasData
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hεatlasData
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlasData
  let z : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) * γ t
  let q : ℝ → CostaPhysicalHoleBoundary ε :=
    costaPhysicalHoleFrontierCurve ε z hfront
  let f : C(CostaPhysicalHoleBoundary ε, ℝ) :=
    costaWeightedSourceBoundaryRobinContinuousOperator
      hHM ε hε hεnormalData α u
  let hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f :=
    (costaWeightedRobinOperator_function_class
      hHM ε hε hεop α hα1.le u).1
  let b : ℝ → ℝ := fun t => f (q t)
  let Z : ℝ :=
    ‖f‖ + ε * ‖costaBoundaryArclengthDerivativeCMap
      hHM ε hε hεnormalData f hf‖ +
    ε ^ (1 + (α : ℝ)) *
      (nnHolderNorm α
        (costaBoundaryArclengthDerivative hHM ε hε hεnormalData f) : ℝ)
  have hZ : 0 ≤ Z := by
    dsimp [Z]
    positivity
  have hregularChart : ContDiffOn ℝ 1
      (fun x => b (cData.parameterChart.symm x)) cData.parameterChart.target := hbChart
  have hvalueData : ∀ x ∈ costaGTBoundaryInterval,
      |b (cData.parameterChart.symm x)| ≤ Z := hbValue
  have hderivativeData : ∀ x ∈ costaGTBoundaryInterval,
      |deriv (fun x => b (cData.parameterChart.symm x)) x| ≤ 4 * Z := hbDerivative
  have hderivativeHolder : HolderOnWith (Real.toNNReal (152 * Z)) α
      (deriv (fun x => b (cData.parameterChart.symm x))) costaGTBoundaryInterval :=
    hbDerivativeHolder
  have hnormalData : ∀ s : ℝ,
      saddleRescaledBoundaryArticleUnitNormal ε radiusData y s =
        costaBoundaryFlatOutwardNormal ε
          (costaPhysicalHoleFrontierCurve ε z hfront s) := by
    intro s
    obtain ⟨qNormal, hqNormal, hunitNormal, _hlevelDerivative⟩ := hnormalFamily s
    let qData : CostaPhysicalHoleBoundary ε := costaPhysicalHoleFrontierCurve ε z hfront s
    have hq : qNormal = qData := by
      apply Subtype.ext
      change (qNormal : CostaParameterTorus) = costaTorusProjection (z s)
      simpa [z, γ] using hqNormal
    calc
      saddleRescaledBoundaryArticleUnitNormal ε radiusData y s =
          costaBoundaryFlatOutwardNormal ε qNormal := hunitNormal
      _ = costaBoundaryFlatOutwardNormal ε qData := by rw [hq]
      _ = costaBoundaryFlatOutwardNormal ε
          (costaPhysicalHoleFrontierCurve ε z hfront s) := rfl
  let assembled := costaActualGTFlatObliqueProblem_of_chart_estimates
    hHM ε hε hεle hεscale hεtarget α hα hα1 u radiusData y hcurve hsecond
    hspeedLower hspeedUpper t₀ ρ δ cData hρ hρle hδ hρeq hδsmall
    hclosed hinterior (32 * C + 4608) hcoeff
    Hβ₁ Hβ₂ Bβ₁ Bβ₂ (1 / (8 * ρ)) hμ hβ₁ hβ₂ hβbounds
    b Z hZ hregularChart hvalueData hderivativeData hderivativeHolder
    hεop hfront hnormalData hdataReading
  have hK : assembled.1 = K₀ := by
    dsimp [assembled, costaActualGTFlatObliqueProblem_of_chart_estimates]
    rfl
  let hP : CostaGTFlatObliqueProblem K₀ := hK ▸ assembled.2.1
  have hPData :
      (costaActualGTFlatObliqueDataSize hP : ℝ) ≤
        (1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
          (3 / (32 * Real.pi))) * ‖u.val.1‖ +
        (1 / (4 * Real.pi ^ 2)) *
          ‖costaWeightedHoleJacobi hHM ε hε hεtarget α hα1.le u‖ +
        22 * (hP.boundarySup : ℝ) := by
    cases hK
    exact assembled.2.2
  have hPsolution : hP.solution =
      costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ cData := by
    cases hK
    dsimp [hP, assembled, costaActualGTFlatObliqueProblem_of_chart_estimates]
  have hPgradient : hP.solutionGradient = costaGTClosedSquareGradient
      (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ cData) := by
    cases hK
    dsimp [hP, assembled, costaActualGTFlatObliqueProblem_of_chart_estimates,
      costaGTClosedOneSidedJets_of_contDiffOn, costaGTClosedSquareGradient]
  have hPhessian : hP.solutionHessian = costaGTClosedSquareHessian hP.solution := by
    cases hK
    dsimp [hP, assembled, costaActualGTFlatObliqueProblem_of_chart_estimates,
      costaGTClosedOneSidedJets_of_contDiffOn]
  let witness : CostaActualGTChartAssembly hHM ε hε α u t₀ K₀ := {
    alpha_eq := by dsimp [K₀, costaActualGTFlatObliqueUniformControls]
    scale_lt := hεscale
    gamma := γ
    gamma_smooth := hcurve
    rho := ρ
    delta := δ
    chart := cData
    rho_pos := hρ
    rho_le := hρle
    delta_pos := hδ
    rho_eq := hρeq
    delta_small := hδsmall
    level_closed := hclosed
    level_interior := hinterior
    speed_lower := hspeedLower t₀
    speed_upper := hspeedUpper t₀
    acceleration_bound := hsecond
    curve_third_derivative_bound_constant := C
    curve_third_derivative_bound := hthird
    epsilon_target := hεtarget
    epsilon_robin := hεop
    direction := y
    direction_norm := hy
    boundaryRadius := radiusData
    boundaryRadius_smooth := hcontData
    boundaryRadius_spec := hspecData
    gamma_eq := rfl
    problem := hP
    problem_boundary_sup_eq_robin_data := by
      have hPboundary : hP.boundarySup = Real.toNNReal Z := by
        cases hK
        dsimp [hP, assembled, costaActualGTFlatObliqueProblem_of_chart_estimates]
      rw [hPboundary]
      rw [Real.coe_toNNReal _ hZ]
      dsimp [costaActualGTArticleRobinZData, hεnormalData, hεatlasData,
        f, hf]
    problem_data_sum_bound := by
      simpa [K₀, costaActualGTFlatObliqueUniformControls] using hPData
    problem_solution_eq := hPsolution
    problem_gradient_eq := by simpa [hPsolution] using hPgradient
    problem_hessian_eq := hPhessian
  }
  exact ⟨witness, rfl, rfl, rfl⟩


/-- The local GT Hessian estimate can be read directly in the article's
weighted-source, Jacobi-target, and Robin-data scales. Its constant and
coefficient tuple are inherited from the global chart family. -/
theorem costaActualGTFlatObliqueConclusion_hessian_bound_by_article_data
    {hHM : HoffmanMeeks1985CostaEmbeddedness}
    {ε : ℝ} {hε : 0 < ε} {α : ℝ≥0}
    {u : CostaPhysicalHoleWeightedSource hHM ε hε α}
    {t₀ : ℝ} {K : CostaGTFlatObliqueControls}
    (W : CostaActualGTChartAssembly hHM ε hε α u t₀ K)
    (C : ℝ≥0)
    (hW : costaGTFlatObliqueConclusion K W.problem C) :
    ∀ z ∈ costaGTInnerHalfSquare,
      ‖W.problem.solutionHessian z‖ ≤
        (C : ℝ) *
          (((1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
              (3 / (32 * Real.pi))) * ‖u.val.1‖) +
            (1 / (4 * Real.pi ^ 2)) *
              ‖costaWeightedHoleJacobi hHM ε hε W.epsilon_target α
                (W.alpha_eq ▸ K.alpha_lt_one).le u‖ +
            22 * (W.problem.boundarySup : ℝ)) := by
  have hData := W.problem_data_sum_bound
  dsimp [costaGTFlatObliqueConclusion] at hW
  intro z hz
  have hpoint := (hW.1 z hz).2.2
  have hpoint' : ‖W.problem.solutionHessian z‖ ≤
      ((C * costaActualGTFlatObliqueDataSize W.problem : ℝ≥0) : ℝ) := by
    simpa [costaActualGTFlatObliqueDataSize] using hpoint
  calc
    ‖W.problem.solutionHessian z‖ ≤
        ((C * costaActualGTFlatObliqueDataSize W.problem : ℝ≥0) : ℝ) := hpoint'
    _ = (C : ℝ) * (costaActualGTFlatObliqueDataSize W.problem : ℝ) := by simp
    _ ≤ (C : ℝ) *
        (((1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
            (3 / (32 * Real.pi))) * ‖u.val.1‖) +
          (1 / (4 * Real.pi ^ 2)) *
            ‖costaWeightedHoleJacobi hHM ε hε W.epsilon_target α
              (W.alpha_eq ▸ K.alpha_lt_one).le u‖ +
          22 * (W.problem.boundarySup : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hData (NNReal.coe_nonneg _)

end SteklovLean.Costa
