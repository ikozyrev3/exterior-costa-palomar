module

public import SteklovLean.Costa.RescaledBoundaryTrace
public import SteklovLean.Costa.SaddleArticleGraphSide
public import SteklovLean.Costa.SaddleRobinBoundaryNormal
public import SteklovLean.Costa.SaddleRobinCoefficientC2

@[expose] public section

/-! Exact transfer of the article's Robin direction to the flattened graph
coordinates used for the local elliptic boundary estimate. -/

noncomputable section
namespace SteklovLean.Costa

open Metric Set
open scoped ContDiff NNReal

/-- Article coordinate `y` lifted to the actual covering plane of the Costa
torus. -/
def costaArticlePhysicalHoleLift (ε : ℝ) (y : ℂ) : ℂ :=
  omega + (ε / Real.pi) • y


/-- In an actual article-boundary chart, the normalized Robin conormal
`(pi e^{-phi}) nu` has the graph-conormal coordinates with the exact scalar
from the Robin coefficient, curve speed, and parameter chart. After the shear,
its normal projection is uniformly nondegenerate. The estimate is homogeneous
in the scalar, so the orientation and coefficient are retained without a normalization convention. -/
theorem saddleRescaledBoundaryArticleRobin_flattened_direction
    (ε : ℝ) (radius : ℝ → ℝ) (y : ℂ) (t₀ : ℝ)
    (hcurve : ContDiff ℝ ∞
      (saddleRescaledBoundaryArticleCoordinate ε radius y))
    (hspeed₀ : 0 < ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart
      (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀)
    (x : ℝ) (hx : x ∈ c.parameterChart.target)
    (hspeed : 0 < ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)
      (c.parameterChart.symm x)‖) :
    let γ := saddleRescaledBoundaryArticleCoordinate ε radius y
    let t := c.parameterChart.symm x
    let z := (x, c.graphFunction x)
    let robinCoef := costaSaddleNormalizedRobinCoefficientRescaled ε (γ t)
    let q := robinCoef * (‖deriv γ t‖⁻¹ * deriv (c.parameterChart : ℝ → ℝ) t)
    let β := fderiv ℝ (costaBoundaryProjectionFlattening c.graphFunction) z
      (q • (-deriv c.graphFunction x, 1))
    β = fderiv ℝ (costaBoundaryProjectionFlattening c.graphFunction) z
        (robinCoef • costaBoundaryProjectionVectorCoordinates γ t₀
          (saddleRescaledBoundaryArticleUnitNormal ε radius y t)) ∧
      (4 / 5 : ℝ) * (β.1 ^ 2 + β.2 ^ 2) ≤ β.2 ^ 2 ∧
      ‖saddleRescaledBoundaryArticleUnitNormal ε radius y t‖ = 1 := by
  dsimp only
  let γ : ℝ → ℂ := saddleRescaledBoundaryArticleCoordinate ε radius y
  let t : ℝ := c.parameterChart.symm x
  let z : ℝ × ℝ := (x, c.graphFunction x)
  let robinCoef : ℝ := costaSaddleNormalizedRobinCoefficientRescaled ε (γ t)
  let q : ℝ := robinCoef * (‖deriv γ t‖⁻¹ * deriv (c.parameterChart : ℝ → ℝ) t)
  let β : ℝ × ℝ := fderiv ℝ (costaBoundaryProjectionFlattening c.graphFunction) z
    (q • (-deriv c.graphFunction x, 1))
  have hnormalCoordinates :
      costaBoundaryProjectionVectorCoordinates γ t₀
        (saddleRescaledBoundaryArticleUnitNormal ε radius y t) =
        (‖deriv γ t‖⁻¹ * deriv (c.parameterChart : ℝ → ℝ) t) •
          (-deriv c.graphFunction x, 1) := by
    change costaBoundaryProjectionVectorCoordinates γ t₀
        ((‖deriv γ t‖⁻¹ : ℝ) • (Complex.I * deriv γ t)) = _
    exact c.graph_unit_rotated_tangent_coordinates γ hcurve t₀ hspeed₀ x hx
  have hdirection : q • (-deriv c.graphFunction x, 1) =
      robinCoef • costaBoundaryProjectionVectorCoordinates γ t₀
        (saddleRescaledBoundaryArticleUnitNormal ε radius y t) := by
    rw [hnormalCoordinates, smul_smul]
  have hbeta : β =
      fderiv ℝ (costaBoundaryProjectionFlattening c.graphFunction) z
        (robinCoef • costaBoundaryProjectionVectorCoordinates γ t₀
          (saddleRescaledBoundaryArticleUnitNormal ε radius y t)) := by
    dsimp [β]
    exact congrArg (fderiv ℝ (costaBoundaryProjectionFlattening c.graphFunction) z)
      hdirection
  have hgraphAt : ContDiffAt ℝ ∞ c.graphFunction x :=
    c.graph_smooth.contDiffAt (c.parameterChart.open_target.mem_nhds hx)
  have hgraphDiff : DifferentiableAt ℝ c.graphFunction x :=
    hgraphAt.differentiableAt (by simp)
  have hoblique :
      (4 / 5 : ℝ) * (β.1 ^ 2 + β.2 ^ 2) ≤ β.2 ^ 2 := by
    dsimp [β]
    exact costaBoundaryProjectionFlattening_graphConormal_uniform_obliqueness
      c.graphFunction z hgraphDiff q
  have hnormalUnit : ‖saddleRescaledBoundaryArticleUnitNormal ε radius y t‖ = 1 := by
    change ‖(‖deriv γ t‖⁻¹ : ℝ) • (Complex.I * deriv γ t)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hspeed)]
    have hrotate : ‖Complex.I * deriv γ t‖ = ‖deriv γ t‖ := by simp
    rw [hrotate]
    exact inv_mul_cancel₀ (ne_of_gt hspeed)
  exact ⟨hbeta, hoblique, hnormalUnit⟩

/-- Combining the actual article-normal direction with the generic trace
identity gives the exact flat-coordinate Robin expression for the conormal
`(pi*exp(-phi))*nu` on each genuine Costa graph chart. The solution gradient
is an arbitrary continuous boundary covector; identifying it with the
pullback of a particular Costa source jet is a separate step. -/
theorem saddleRescaledBoundaryArticleRobin_flattened_trace_expression
    (ε : ℝ) (radius : ℝ → ℝ) (y : ℂ) (t₀ : ℝ)
    (hcurve : ContDiff ℝ ∞
      (saddleRescaledBoundaryArticleCoordinate ε radius y))
    (hspeed₀ : 0 < ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart
      (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀)
    (x : ℝ) (hx : x ∈ c.parameterChart.target)
    (hspeed : 0 < ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)
      (c.parameterChart.symm x)‖)
    (gradient : CostaGTPlane →L[ℝ] ℝ) (value : ℝ) :
    let γ := saddleRescaledBoundaryArticleCoordinate ε radius y
    let t := c.parameterChart.symm x
    let z := (x, c.graphFunction x)
    let normal := saddleRescaledBoundaryArticleUnitNormal ε radius y t
    let robinCoef := costaSaddleNormalizedRobinCoefficientRescaled ε (γ t)
    let q := robinCoef * (‖deriv γ t‖⁻¹ * deriv (c.parameterChart : ℝ → ℝ) t)
    let qfun : ℝ → ℝ := fun _ => q
    (costaGTActualFlattenedRobinBeta1 c.graphFunction qfun x) * gradient (1, 0) +
        (costaGTActualFlattenedRobinBeta2 c.graphFunction qfun x) * gradient (0, 1) +
        value =
      (gradient.comp (fderiv ℝ (costaBoundaryProjectionFlattening c.graphFunction) z))
          (robinCoef • costaBoundaryProjectionVectorCoordinates γ t₀ normal) + value := by
  dsimp only
  let γ : ℝ → ℂ := saddleRescaledBoundaryArticleCoordinate ε radius y
  let t : ℝ := c.parameterChart.symm x
  let z : CostaGTPlane := (x, c.graphFunction x)
  let normal : ℂ := saddleRescaledBoundaryArticleUnitNormal ε radius y t
  let robinCoef : ℝ := costaSaddleNormalizedRobinCoefficientRescaled ε (γ t)
  let q : ℝ := robinCoef *
    (‖deriv γ t‖⁻¹ * deriv (c.parameterChart : ℝ → ℝ) t)
  let qfun : ℝ → ℝ := fun _ => q
  have hdirection := saddleRescaledBoundaryArticleRobin_flattened_direction
    ε radius y t₀ hcurve hspeed₀ c x hx hspeed
  dsimp only at hdirection
  rcases hdirection with ⟨hβ, _, _⟩
  have hgraphAt : ContDiffAt ℝ ∞ c.graphFunction x :=
    c.graph_smooth.contDiffAt (c.parameterChart.open_target.mem_nhds hx)
  have hgraphDiff : DifferentiableAt ℝ c.graphFunction x :=
    hgraphAt.differentiableAt (by simp)
  have htrace := costaGTActualFlattenedRobinTraceExpression_eq_pullback
    c.graphFunction qfun gradient value x hgraphDiff
  calc
    _ = gradient
        ((fderiv ℝ (costaBoundaryProjectionFlattening c.graphFunction) z)
          (q • (-deriv c.graphFunction x, 1))) + value := by
      simpa only [ContinuousLinearMap.comp_apply] using htrace
    _ = gradient
        ((fderiv ℝ (costaBoundaryProjectionFlattening c.graphFunction) z)
          (robinCoef • costaBoundaryProjectionVectorCoordinates γ t₀ normal)) + value := by
      rw [hβ]
    _ = (gradient.comp
          (fderiv ℝ (costaBoundaryProjectionFlattening c.graphFunction) z))
          (robinCoef • costaBoundaryProjectionVectorCoordinates γ t₀ normal) + value := by
      rfl

/-- Pull an article-coordinate covector through the actual frame and inverse
shear to obtain the flat gradient trace used by the oblique operator. After
the actual conormal identity, its boundary expression is exactly the article
Robin covector on the article unit normal. This is the chain-rule adapter
needed before substituting a particular weighted-source boundary jet. -/
theorem saddleRescaledBoundaryArticleRobin_flattened_frame_trace
    (ε : ℝ) (radius : ℝ → ℝ) (y : ℂ) (t₀ : ℝ)
    (hcurve : ContDiff ℝ ∞
      (saddleRescaledBoundaryArticleCoordinate ε radius y))
    (hspeed₀ : 0 < ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart
      (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀)
    (x : ℝ) (hx : x ∈ c.parameterChart.target)
    (hspeed : 0 < ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)
      (c.parameterChart.symm x)‖)
    (articleGradient : ℂ →L[ℝ] ℝ) (value : ℝ) :
    let γ := saddleRescaledBoundaryArticleCoordinate ε radius y
    let t := c.parameterChart.symm x
    let normal := saddleRescaledBoundaryArticleUnitNormal ε radius y t
    let robinCoef := costaSaddleNormalizedRobinCoefficientRescaled ε (γ t)
    let speed₀ := ‖deriv γ t₀‖
    let tangentUnit := speed₀⁻¹ • deriv γ t₀
    let normalUnit := Complex.I * tangentUnit
    let frame := costaArticleGraphFrameLinearMap speed₀ tangentUnit normalUnit
    let unflatten := costaBoundaryProjectionUnflattening c.graphFunction
    let flatGradient := (articleGradient.comp frame).comp (fderiv ℝ unflatten (x, 0))
    let q := robinCoef * (‖deriv γ t‖⁻¹ * deriv (c.parameterChart : ℝ → ℝ) t)
    let qfun : ℝ → ℝ := fun _ => q
    (costaGTActualFlattenedRobinBeta1 c.graphFunction qfun x) * flatGradient (1, 0) +
        (costaGTActualFlattenedRobinBeta2 c.graphFunction qfun x) * flatGradient (0, 1) +
        value = robinCoef * articleGradient normal + value := by
  dsimp only
  let γ : ℝ → ℂ := saddleRescaledBoundaryArticleCoordinate ε radius y
  let t : ℝ := c.parameterChart.symm x
  let z : CostaGTPlane := (x, c.graphFunction x)
  let normal : ℂ := saddleRescaledBoundaryArticleUnitNormal ε radius y t
  let robinCoef : ℝ := costaSaddleNormalizedRobinCoefficientRescaled ε (γ t)
  let speed₀ : ℝ := ‖deriv γ t₀‖
  let tangentUnit : ℂ := speed₀⁻¹ • deriv γ t₀
  let normalUnit : ℂ := Complex.I * tangentUnit
  let frame : (ℝ × ℝ) →L[ℝ] ℂ :=
    costaArticleGraphFrameLinearMap speed₀ tangentUnit normalUnit
  let unflatten : (ℝ × ℝ) → ℝ × ℝ := costaBoundaryProjectionUnflattening c.graphFunction
  let flatGradient : (ℝ × ℝ) →L[ℝ] ℝ :=
    (articleGradient.comp frame).comp (fderiv ℝ unflatten (x, 0))
  let q : ℝ := robinCoef *
    (‖deriv γ t‖⁻¹ * deriv (c.parameterChart : ℝ → ℝ) t)
  let qfun : ℝ → ℝ := fun _ => q
  have hgraphAt : ContDiffAt ℝ ∞ c.graphFunction x :=
    c.graph_smooth.contDiffAt (c.parameterChart.open_target.mem_nhds hx)
  have hgraphDiff : DifferentiableAt ℝ c.graphFunction x :=
    hgraphAt.differentiableAt (by simp)
  have hTdiff : DifferentiableAt ℝ
      (costaBoundaryProjectionFlattening c.graphFunction) z := by
    change DifferentiableAt ℝ (fun p : ℝ × ℝ => (p.1, p.2 - c.graphFunction p.1)) z
    exact differentiableAt_fst.prodMk
      (differentiableAt_snd.sub (hgraphDiff.comp z differentiableAt_fst))
  have hSdiff : DifferentiableAt ℝ unflatten (x, 0) := by
    change DifferentiableAt ℝ (fun p : ℝ × ℝ => (p.1, p.2 + c.graphFunction p.1)) (x, 0)
    exact differentiableAt_fst.prodMk
      (differentiableAt_snd.add (hgraphDiff.comp (x, 0) differentiableAt_fst))
  have hTz : costaBoundaryProjectionFlattening c.graphFunction z = (x, 0) := by
    simp [z, costaBoundaryProjectionFlattening]
  have hST : unflatten ∘ costaBoundaryProjectionFlattening c.graphFunction = id := by
    funext p
    ext <;> simp [unflatten, costaBoundaryProjectionUnflattening,
      costaBoundaryProjectionFlattening]
  have hcancel :
      (fderiv ℝ unflatten (x, 0)).comp
        (fderiv ℝ (costaBoundaryProjectionFlattening c.graphFunction) z) =
        ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have hSdiffAtT : DifferentiableAt ℝ unflatten
        (costaBoundaryProjectionFlattening c.graphFunction z) := by
      rw [hTz]
      exact hSdiff
    have hchain := fderiv_comp z hSdiffAtT hTdiff
    rw [hST, hTz] at hchain
    simpa using hchain.symm
  have hflatCancel : flatGradient.comp
      (fderiv ℝ (costaBoundaryProjectionFlattening c.graphFunction) z) =
      articleGradient.comp frame := by
    change ((articleGradient.comp frame).comp (fderiv ℝ unflatten (x, 0))).comp
      (fderiv ℝ (costaBoundaryProjectionFlattening c.graphFunction) z) = _
    rw [ContinuousLinearMap.comp_assoc, hcancel]
    simp
  have hrec := costaBoundaryProjectionVectorCoordinates_reconstruct
    γ t₀ hspeed₀ normal
  dsimp only at hrec
  have hframeNormal :
      frame (costaBoundaryProjectionVectorCoordinates γ t₀ normal) = normal := by
    rw [costaArticleGraphFrameLinearMap_apply]
    dsimp [frame, speed₀, tangentUnit, normalUnit]
    exact hrec.symm
  have htrace := saddleRescaledBoundaryArticleRobin_flattened_trace_expression
    ε radius y t₀ hcurve hspeed₀ c x hx hspeed flatGradient value
  dsimp only at htrace
  calc
    _ = (flatGradient.comp
        (fderiv ℝ (costaBoundaryProjectionFlattening c.graphFunction) z))
        (robinCoef • costaBoundaryProjectionVectorCoordinates γ t₀ normal) + value := htrace
    _ = robinCoef * articleGradient normal + value := by
      rw [hflatCancel, ContinuousLinearMap.comp_apply]
      calc
        articleGradient (frame (robinCoef •
            costaBoundaryProjectionVectorCoordinates γ t₀ normal)) + value
            = articleGradient (robinCoef •
                frame (costaBoundaryProjectionVectorCoordinates γ t₀ normal)) + value := by
              rw [map_smul]
        _ = articleGradient (robinCoef • normal) + value := by rw [hframeNormal]
        _ = robinCoef * articleGradient normal + value := by
              rw [map_smul, smul_eq_mul]

/-- For a genuine Costa boundary point supplied by the article's level-set
adapter, the frame-and-shear trace is the actual weighted-source Robin
reading. The covector is the source gradient after the article rescaling;
the coefficient and normal are identified with the induced conormal on that
same physical boundary point. -/
theorem costaWeightedSource_saddleRescaledBoundaryArticleRobin_flattened_trace
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (radius : ℝ → ℝ) (y : ℂ) (t₀ : ℝ)
    (hcurve : ContDiff ℝ ∞
      (saddleRescaledBoundaryArticleCoordinate ε radius y))
    (hspeed₀ : 0 < ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart
      (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀)
    (x : ℝ) (hx : x ∈ c.parameterChart.target)
    (hspeed : 0 < ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)
      (c.parameterChart.symm x)‖)
    (q : CostaPhysicalHoleBoundary ε)
    (hq : q.val = costaTorusProjection
      (omega + ((ε / Real.pi : ℝ) : ℂ) *
        saddleRescaledBoundaryArticleCoordinate ε radius y (c.parameterChart.symm x)))
    (hnormal : saddleRescaledBoundaryArticleUnitNormal ε radius y
        (c.parameterChart.symm x) = costaBoundaryFlatOutwardNormal ε q) :
    let γ := saddleRescaledBoundaryArticleCoordinate ε radius y
    let t := c.parameterChart.symm x
    let robinCoef := costaSaddleNormalizedRobinCoefficientRescaled ε (γ t)
    let speed₀ := ‖deriv γ t₀‖
    let tangentUnit := speed₀⁻¹ • deriv γ t₀
    let normalUnit := Complex.I * tangentUnit
    let frame := costaArticleGraphFrameLinearMap speed₀ tangentUnit normalUnit
    let unflatten := costaBoundaryProjectionUnflattening c.graphFunction
    let articleGradient := costaPhysicalHoleRescaledBoundaryGradient hHM ε hε α u q
    let flatGradient := (articleGradient.comp frame).comp (fderiv ℝ unflatten (x, 0))
    let qfun : ℝ → ℝ := fun _ => robinCoef *
      (‖deriv γ t‖⁻¹ * deriv (c.parameterChart : ℝ → ℝ) t)
    (costaGTActualFlattenedRobinBeta1 c.graphFunction qfun x) * flatGradient (1, 0) +
        (costaGTActualFlattenedRobinBeta2 c.graphFunction qfun x) * flatGradient (0, 1) +
        costaPhysicalHoleRescaledBoundaryValue hHM ε hε α u q =
      costaWeightedSourceBoundaryRobinReading hHM ε hε
        (hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)) α u q := by
  dsimp only
  let γ : ℝ → ℂ := saddleRescaledBoundaryArticleCoordinate ε radius y
  let t : ℝ := c.parameterChart.symm x
  let normal : ℂ := saddleRescaledBoundaryArticleUnitNormal ε radius y t
  let robinCoef : ℝ := costaSaddleNormalizedRobinCoefficientRescaled ε (γ t)
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let z : ℂ := omega + ((ε / Real.pi : ℝ) : ℂ) * γ t
  have hqregular : costaTorusProjection z ∈ costaRegularTorusDomain := by
    change costaTorusProjection
      (omega + ((ε / Real.pi : ℝ) : ℂ) * γ t) ∈ costaRegularTorusDomain
    rw [← hq]
    exact costaPhysicalBoundary_mem_regular hHM ε hεatlas q
  have hzregular : z ∈ costaRegularParameters :=
    (mem_costaRegularTorusDomain z).mp hqregular
  have hregularPoint :
      (⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hzregular⟩ :
          costaRegularTorusOpen) = costaPhysicalBoundaryToRegular hHM ε hεatlas q := by
    apply Subtype.ext
    change costaTorusProjection
      (omega + ((ε / Real.pi : ℝ) : ℂ) * γ t) = q.val
    exact hq.symm
  have hdensity : costaSaddleMetricDensity z =
      costaConformalMetricFactor (costaPhysicalBoundaryToRegular hHM ε hεatlas q) := by
    calc
      costaSaddleMetricDensity z =
          costaConformalMetricFactor
            ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hzregular⟩ :=
        costaSaddleMetricDensity_eq_conformalMetricFactor z hzregular
      _ = costaConformalMetricFactor (costaPhysicalBoundaryToRegular hHM ε hεatlas q) :=
        congrArg costaConformalMetricFactor hregularPoint
  have hconormal : costaBoundaryConormalScale hHM ε hεatlas q =
      (Real.sqrt (costaConformalMetricFactor
        (costaPhysicalBoundaryToRegular hHM ε hεatlas q)))⁻¹ := by
    rw [costaBoundaryConormalScale_eq_exp_neg, Real.exp_neg,
      exp_costaConformalLogFactor]
  have harg : omega + ((ε / Real.pi : ℝ) : ℂ) * γ t =
      omega + (ε / Real.pi) • γ t := by
    simp [Complex.real_smul]
  have hcoefficient : robinCoef =
      Real.pi * costaBoundaryConormalScale hHM ε hεatlas q := by
    change costaSaddleNormalizedRobinCoefficient ((ε / Real.pi) • γ t) = _
    rw [costaSaddleNormalizedRobinCoefficient, costaSaddleMetricRoot,
      ← harg, hdensity]
    rw [hconormal]
    ring
  have htrace := saddleRescaledBoundaryArticleRobin_flattened_frame_trace
    ε radius y t₀ hcurve hspeed₀ c x hx hspeed
    (costaPhysicalHoleRescaledBoundaryGradient hHM ε hε α u q)
    (costaPhysicalHoleRescaledBoundaryValue hHM ε hε α u q)
  dsimp only at htrace
  calc
    _ = robinCoef *
        costaPhysicalHoleRescaledBoundaryGradient hHM ε hε α u q normal +
          costaPhysicalHoleRescaledBoundaryValue hHM ε hε α u q := htrace
    _ = Real.pi * costaBoundaryConormalScale hHM ε hεatlas q *
        costaPhysicalHoleRescaledBoundaryGradient hHM ε hε α u q
          (costaBoundaryFlatOutwardNormal ε q) +
          costaPhysicalHoleRescaledBoundaryValue hHM ε hε α u q := by
      rw [hcoefficient]
      change Real.pi * costaBoundaryConormalScale hHM ε hεatlas q *
          costaPhysicalHoleRescaledBoundaryGradient hHM ε hε α u q
            (saddleRescaledBoundaryArticleUnitNormal ε radius y t) + _ = _
      rw [hnormal]
    _ = costaWeightedSourceBoundaryRobinReading hHM ε hε hεatlas α u q := by
      simpa [hεatlas] using
        (costaWeightedSourceBoundaryRobinReading_rescaled_formula
          hHM ε hε hεnormal α u q).symm


end SteklovLean.Costa


