module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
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
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Costa.Statement.Challenge

@[expose] public section

/-! # The Robin condition of a rotation field at a free boundary

One-sided derivatives at a boundary point of a half-plane chart. The surface
meets the unit sphere orthogonally along the boundary; then the conormal is a
principal direction and `w = ⟨n, J f⟩`, `J` skew, satisfies `∂_η w = -w`. -/
noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Filter Topology Set
open scoped ContDiff


/-- The closed half-plane of the boundary charts. -/
def chartHalfPlane : Set Plane := {x | 0 ≤ x 0}

theorem chartHalfPlane_convex : Convex ℝ chartHalfPlane := by
  intro x hx y hy a b ha hb _
  simp only [chartHalfPlane, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  positivity

theorem chartHalfPlane_interior : {x : Plane | 0 < x 0} ⊆ interior chartHalfPlane :=
  interior_maximal (fun x (h : 0 < x 0) => show 0 ≤ x 0 from le_of_lt h)
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)

theorem chartHalfPlane_uniqueDiff : UniqueDiffOn ℝ chartHalfPlane :=
  uniqueDiffOn_convex chartHalfPlane_convex
    ⟨EuclideanSpace.single 0 1, chartHalfPlane_interior (by simp)⟩


variable {f n : Plane → Space} {x₀ η : Plane}


end SteklovLean.Costa
