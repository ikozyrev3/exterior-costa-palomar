module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

open Filter
open Asymptotics
open scoped ContDiff Topology
namespace SteklovLean.Costa

/-! Along a moving source curve, the kernel Hessian has a differentiable
time jet at C² speed regularity. The only term involving the second spatial
derivative of the speed is multiplied by `t`, so continuity suffices there. -/

theorem hasDerivAt_id_smul_continuousAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : ℝ → F) (hC : ContinuousAt C 0) :
    HasDerivAt (fun t : ℝ ↦ t • C t) (C 0) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, zero_smul]
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have hdiff : Tendsto (fun t : ℝ ↦ C t - C 0) (𝓝 0) (𝓝 0) := by
    simpa using hC.tendsto.sub (tendsto_const_nhds (x := C 0))
  have hnorm : Tendsto (fun t : ℝ ↦ ‖C t - C 0‖) (𝓝 0) (𝓝 0) := by
    convert continuous_norm.continuousAt.tendsto.comp hdiff using 1 <;>
      simp [Function.comp_def]
  filter_upwards [hnorm.eventually (Metric.ball_mem_nhds 0 hc)] with t ht
  have ht' : ‖C t - C 0‖ ≤ c := by
    have hdist : dist ‖C t - C 0‖ 0 < c := Metric.mem_ball.mp ht
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hdist.le
  calc
    ‖t • C t - 0 - t • C 0‖ = ‖t • (C t - C 0)‖ := by
      congr 1
      simp [smul_sub]
    _ = ‖t‖ * ‖C t - C 0‖ := norm_smul _ _
    _ ≤ ‖t‖ * c := mul_le_mul_of_nonneg_left ht' (norm_nonneg t)
    _ = c * ‖t‖ := mul_comm _ _


end SteklovLean.Costa
