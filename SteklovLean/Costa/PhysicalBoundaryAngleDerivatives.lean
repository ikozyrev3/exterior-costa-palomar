module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Costa.SaddleGraphSupportBoundaryDerivative

@[expose] public section

/-! The article's angular jet on the implicit saddle graph, transferred to
the actual Costa torus and its physical hole frontier. -/

noncomputable section
namespace SteklovLean.Costa

open Filter Metric Set
open scoped Topology RealInnerProductSpace ContDiff


lemma saddleUnitCircleDirection_norm {y : ℂ} (hy : ‖y‖ = 1) (t : ℝ) :
    ‖saddleUnitCircleDirection y t‖ = 1 := by
  have hrotSq :
      ‖(Real.cos t : ℂ) + Real.sin t * Complex.I‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hrot : ‖(Real.cos t : ℂ) + Real.sin t * Complex.I‖ = 1 := by
    nlinarith [norm_nonneg ((Real.cos t : ℂ) + Real.sin t * Complex.I), hrotSq]
  have hform : saddleUnitCircleDirection y t =
      ((Real.cos t : ℂ) + Real.sin t * Complex.I) * y := by
    simp [saddleUnitCircleDirection, smul_eq_mul]
    ring
  rw [hform, norm_mul, hrot, hy]
  norm_num


set_option maxHeartbeats 1000000


end SteklovLean.Costa
