module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.ActualGTUniformProblemFamily

@[expose] public section

noncomputable section
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 500000
namespace SteklovLean.Costa
open Set Metric Manifold Bundle
open scoped NNReal ContDiff Manifold Bundle

theorem costaActualGTFlatObliqueProblem_global_chart_with_vectors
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
                  W.curve_third_derivative_bound_constant = Ccurve ∧
                  W.problem.beta1 = costaGTScaledBeta1 W.rho
                    (costaGTActualFlattenedRobinBeta1 W.chart.graphFunction
                      (costaArticleRobinScaleOnTangentChart ε t₀ W.gamma W.chart)) ∧
                  W.problem.beta2 = costaGTScaledBeta2 W.rho
                    (costaGTActualFlattenedRobinBeta2 W.chart.graphFunction
                      (costaArticleRobinScaleOnTangentChart ε t₀ W.gamma W.chart)) := by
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
  refine ⟨witness, rfl, rfl, rfl, ?_, ?_⟩
  · change hP.beta1 = _
    cases hK
    dsimp [hP, assembled, costaActualGTFlatObliqueProblem_of_chart_estimates]
  · change hP.beta2 = _
    cases hK
    dsimp [hP, assembled, costaActualGTFlatObliqueProblem_of_chart_estimates]


end SteklovLean.Costa
