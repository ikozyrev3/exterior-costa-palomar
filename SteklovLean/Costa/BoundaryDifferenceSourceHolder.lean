module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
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
public import Mathlib.Analysis.Calculus.TaylorIntegral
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
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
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
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.TietzeExtension

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric

/-- Simultaneous supremum and Hölder bounds for a real-valued field. -/
def costaGTRealHolderBound {X : Type*} [PseudoMetricSpace X] (S : Set X) (α M L : ℝ)
    (f : X → ℝ) : Prop :=
  (∀ x ∈ S, ‖f x‖ ≤ M) ∧ ∀ x ∈ S, ∀ y ∈ S,
    dist (f x) (f y) ≤ L * dist x y ^ α

theorem costaGTRealHolderBound_sub {X : Type*} [PseudoMetricSpace X] {S : Set X} {α M L N T : ℝ}
    {f g : X → ℝ} (hf : costaGTRealHolderBound S α M L f)
    (hg : costaGTRealHolderBound S α N T g) :
    costaGTRealHolderBound S α (M+N) (L+T) (fun x => f x-g x) := by
  constructor
  · intro x hx
    exact (norm_sub_le _ _).trans (add_le_add (hf.1 x hx) (hg.1 x hx))
  · intro x hx y hy
    calc
      dist (f x-g x) (f y-g y) ≤ dist (f x) (f y) + dist (g x) (g y) := dist_sub_sub_le _ _ _ _
      _ ≤ L * dist x y ^ α + T * dist x y ^ α := add_le_add (hf.2 x hx y hy) (hg.2 x hx y hy)
      _ = (L+T) * dist x y ^ α := by ring

theorem costaGTRealHolderBound_mul {X : Type*} [PseudoMetricSpace X] {S : Set X} {α M L N T : ℝ}
    {f g : X → ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hf : costaGTRealHolderBound S α M L f) (hg : costaGTRealHolderBound S α N T g) :
    costaGTRealHolderBound S α (M*N) (M*T+N*L) (fun x => f x*g x) := by
  constructor
  · intro x hx
    rw [norm_mul]
    exact mul_le_mul (hf.1 x hx) (hg.1 x hx) (norm_nonneg _) hM
  · intro x hx y hy
    have hmul : f x*g x-f y*g y = f x*(g x-g y)+g y*(f x-f y) := by ring
    rw [dist_eq_norm,hmul]
    calc
      ‖f x*(g x-g y)+g y*(f x-f y)‖ ≤ ‖f x‖*‖g x-g y‖+‖g y‖*‖f x-f y‖ := by
        simpa [norm_mul] using norm_add_le (f x*(g x-g y)) (g y*(f x-f y))
      _ ≤ M*(T*dist x y^α)+N*(L*dist x y^α) := by
        gcongr
        · exact hf.1 x hx
        · simpa [dist_eq_norm] using hg.2 x hx y hy
        · exact hg.1 y hy
        · simpa [dist_eq_norm] using hf.2 x hx y hy
      _ = (M*T+N*L)*dist x y^α := by ring


end SteklovLean.Costa
