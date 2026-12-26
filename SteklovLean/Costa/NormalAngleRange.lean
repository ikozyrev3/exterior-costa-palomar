module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.HasPrimitives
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
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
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
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Costa.Statement.Challenge

@[expose] public section

/-! The angle condition for an immersed surface in three-space. -/
noncomputable section
namespace SteklovLean.Costa
open scoped RealInnerProductSpace

/-- In codimension one, the vanishing of the normal component is
equivalent to membership in the image of the differential. -/
theorem surface_mem_differential_range_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2)
    (A : E →L[ℝ] CostaChallenge.Space) (hA : Function.Injective A)
    (n r : CostaChallenge.Space) (hn : ‖n‖ = 1)
    (hnormal : ∀ v, inner ℝ n (A v) = 0) :
    r ∈ LinearMap.range A.toLinearMap ↔ inner ℝ n r = 0 := by
  let N : Submodule ℝ CostaChallenge.Space := ℝ ∙ n
  have hn0 : n ≠ 0 := by
    intro h
    simp [h] at hn
  have hle : LinearMap.range A.toLinearMap ≤ Nᗮ := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hnormal v)
  have hrank : Module.finrank ℝ (LinearMap.range A.toLinearMap) = 2 :=
    (LinearMap.finrank_range_of_inj hA).trans hdim
  have hrank' : Module.finrank ℝ Nᗮ = 2 := by
    have hh := N.finrank_add_finrank_orthogonal
    have hs : Module.finrank ℝ CostaChallenge.Space = 3 := by simp [CostaChallenge.Space]
    rw [show Module.finrank ℝ N = 1 from finrank_span_singleton hn0, hs] at hh
    omega
  have he : LinearMap.range A.toLinearMap = Nᗮ :=
    Submodule.eq_of_le_of_finrank_eq hle (hrank.trans hrank'.symm)
  rw [he, Submodule.mem_orthogonal_singleton_iff_inner_right]


end SteklovLean.Costa


