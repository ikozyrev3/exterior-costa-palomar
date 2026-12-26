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

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Metric Complex CostaChallenge
open scoped NNReal Topology ContDiff
set_option maxHeartbeats 8000000

/-- On the whole closed physical chart, including its boundary, the scaled
assembled solution is the actual closed-carrier source value. -/
theorem costaActualGTChartAssembly_scaled_solution_eq_closed_source
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α) (t₀ : ℝ)
    (K : CostaGTFlatObliqueControls) (W : CostaActualGTChartAssembly H ε hε α u t₀ K)
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
    let z := costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart p
    let hz := costaGTPhysicalArticleMap_mem_closedLift ε W.rho W.delta W.rho_pos W.delta_pos
      W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed p hp
    ε * W.problem.solution p =
      costaPhysicalHoleWeightedSourceValue H ε hε α u (costaPhysicalHoleClosedReading ε ⟨z,hz⟩) := by
  dsimp only
  rw [W.problem_solution_eq]
  change ε * (ε⁻¹ * openLiftReading (costaPhysicalHoleClosedLift ε) (costaPhysicalHoleClosedReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H ε) u.val.1)
    (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart p)) = _
  rw [openLiftReading_mem _ _ _ ⟨_,costaGTPhysicalArticleMap_mem_closedLift ε W.rho W.delta W.rho_pos W.delta_pos
    W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed p hp⟩]
  simp [costaPhysicalHoleWeightedSourceValue,ne_of_gt hε]


end SteklovLean.Costa
