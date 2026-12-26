module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Extend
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
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.BoundaryDifferenceQuarterRescale

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter
open scoped NNReal Topology ContDiff

/-- Genuine C³ regularity of the solution in the interior supplies the
previously explicit differentiability hypothesis for its one-sided Hessian. -/
theorem costaGTQuarter_hessian_differentiable_of_C3
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hu : ∀ z ∈ interior costaGTQuarterHalfSquare,
      ContDiffAt ℝ 3 P.solution (costaGTSpatialDilation (1/4) z)) :
    ∀ z ∈ interior costaGTQuarterHalfSquare,
      DifferentiableAt ℝ P.solutionHessian (costaGTSpatialDilation (1/4) z) := by
  intro z hz
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hz' : z ∈ costaGTOuterHalfSquareInterior := interior_mono hsub hz
  have hy : costaGTSpatialDilation (1/4) z ∈ interior costaGTInnerHalfSquare :=
    costaGTQuarterDilation_outerInterior_to_innerInterior hz'
  have hy' : costaGTSpatialDilation (1/4) z ∈ costaGTOuterHalfSquareInterior :=
    (costaGTInnerHalfSquareInterior_tangential_overlap 0 (by norm_num) hy).1
  have he : P.solutionHessian =ᶠ[𝓝 (costaGTSpatialDilation (1/4) z)] iteratedFDeriv ℝ 2 P.solution := by
    filter_upwards [isOpen_interior.mem_nhds hy'] with y hy
    exact P.solution_hessian_eq_iteratedFDeriv y hy
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 P.solution) (costaGTSpatialDilation (1/4) z) :=
    ((hu z hz).iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)).differentiableAt (by norm_num)
  exact hd.congr_of_eventuallyEq he


end SteklovLean.Costa
