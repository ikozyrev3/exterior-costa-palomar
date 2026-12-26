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
public import SteklovLean.Costa.PlanarChartRegularity

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set
open scoped NNReal
set_option maxHeartbeats 4000000

/-- The actual assembled solution Hessian is controlled on the closed chart
by the weighted source norm, with its exact quadratic chart-scale factor. -/
theorem costaActualGTChart_source_hessian_norm_le
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (s : ℝ) (hs : 0 < s) (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare) :
    ‖W.problem.solutionHessian a‖ ≤
      ((144 / Real.pi^2) + (128 / Real.pi)) * W.rho^2 * ‖u‖ := by
  have hb := costaActualGTWeightedSource_closed_hessian_norm_le H s hs W.scale_lt α u
    W.gamma W.gamma_smooth t₀ W.rho W.delta W.chart W.rho_pos W.delta_pos W.rho_eq W.delta_small
    W.level_closed W.level_interior W.speed_lower W.speed_upper W.acceleration_bound a ha
  rw [W.problem_hessian_eq,W.problem_solution_eq]
  exact hb


/-- The one-sided GT gradient has the exact first-power chart-scale
bound inherited from the physical source gradient. -/
theorem costaActualGTChart_source_gradient_norm_le
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (s : ℝ) (hs : 0 < s) (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare) :
    ‖W.problem.solutionGradient a‖ ≤ (12 / Real.pi) * W.rho * ‖u‖ := by
  let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
  let hz := costaGTPhysicalArticleMap_mem_closedLift s W.rho W.delta W.rho_pos W.delta_pos
    W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed a ha
  let p := costaPhysicalHoleClosedReading s ⟨ψ a,hz⟩
  let D := openLiftReading (costaPhysicalHoleClosedLift s) (costaPhysicalHoleClosedReading s) u.val.2.1
  have hD : D (ψ a) = u.val.2.1 p :=
    openLiftReading_mem (costaPhysicalHoleClosedLift s) (costaPhysicalHoleClosedReading s)
      u.val.2.1 ⟨ψ a,hz⟩
  have hDn : ‖D (ψ a)‖ ≤ ‖u‖ := by
    rw [hD]
    exact costaPhysicalHoleWeightedSource_gradient_norm_le H s hs α u p
  have hchart := costaGTPhysicalArticleMap_fderiv_norm_le s hs W.rho W.rho_pos W.rho_le
    W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.speed_upper W.acceleration_bound a ha
  have hgrad := costaActualGTWeightedSourceLocalSolution_fderivWithin_eq_pullback H s hs α u
    W.gamma t₀ W.rho W.delta W.chart W.rho_pos W.delta_pos W.rho_eq W.delta_small
    W.level_closed W.level_interior a ha
  rw [W.problem_gradient_eq]
  change ‖fderivWithin ℝ (costaActualGTWeightedSourceLocalSolution H s hs α u W.gamma t₀ W.rho W.chart)
    costaGTOuterHalfSquare a‖ ≤ _
  rw [hgrad]
  change ‖(s⁻¹ • D (ψ a)).comp (fderiv ℝ ψ a)‖ ≤ _
  calc
    _ ≤ ‖s⁻¹ • D (ψ a)‖ * ‖fderiv ℝ ψ a‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = (s⁻¹ * ‖D (ψ a)‖) * ‖fderiv ℝ ψ a‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
    _ ≤ (s⁻¹ * ‖u‖) * (12 * s * W.rho / Real.pi) := by
      gcongr
    _ = (12 / Real.pi) * W.rho * ‖u‖ := by field_simp [ne_of_gt hs]

end SteklovLean.Costa
