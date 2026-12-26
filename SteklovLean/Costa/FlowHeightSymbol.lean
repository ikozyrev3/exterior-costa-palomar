module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.FlowChartJet

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex
open scoped RealInnerProductSpace
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1600000

def costaHeightCovector (A : (ℂ × ℝ) ≃L[ℝ] Space) (l : ℂ →L[ℝ] ℝ) : Space →L[ℝ] ℝ :=
  ((ContinuousLinearMap.snd ℝ ℂ ℝ) - l.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).comp
    A.symm.toContinuousLinearMap

theorem costaHeightCovector_apply (A : (ℂ × ℝ) ≃L[ℝ] Space) (l : ℂ →L[ℝ] ℝ) (p : ℂ × ℝ) :
    costaHeightCovector A l (A p) = p.2 - l p.1 := by
  change (A.symm (A p)).2 - l (A.symm (A p)).1 = _
  rw [A.symm_apply_apply]

theorem costaHeight_symbol (A : (ℂ × ℝ) ≃L[ℝ] Space)
    (H : ℂ × ℝ →L[ℝ] ℂ × ℝ →L[ℝ] Space) (l : ℂ →L[ℝ] ℝ)
    (U : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (ξ : ℂ →L[ℝ] ℝ) :
    costaHeightCovector A l (flowCurvatureJet 1 I A.toContinuousLinearMap H l
      (U + ξ.smulRight ξ)) -
    costaHeightCovector A l (flowCurvatureJet 1 I A.toContinuousLinearMap H l U) =
      ‖ξ 1 • A (flowJetTangent l I) - ξ I • A (flowJetTangent l 1)‖ ^ 2 := by
  simp only [flowCurvatureJet,flowJetHessian,map_sub,map_add,map_smul,add_apply,
    ContinuousLinearMap.smulRight_apply,smul_apply,smul_eq_mul,
    ContinuousLinearEquiv.coe_coe,costaHeightCovector_apply,map_zero,sub_zero]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (A (flowJetTangent l I)) (A (flowJetTangent l 1))]
  ring


end SteklovLean.Costa
