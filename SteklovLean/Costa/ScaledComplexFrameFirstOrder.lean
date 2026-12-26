module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TaylorIntegral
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
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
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
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped NNReal
set_option maxHeartbeats 3000000

/-- A fixed real-linear frame coordinate preserves scaled first-order
Hölder estimates of a complex-valued boundary field. -/
theorem costaScaledComplexFrame_first_order
    (S : Set ℝ) (α ρ M K : ℝ) (hρ : 0 ≤ ρ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ K) (f df : ℝ → ℂ)
    (hfirst : ∀ x ∈ S, HasDerivAt f (df x) x ∧ ‖f x‖ ≤ M ∧ ‖df x‖ ≤ ρ*M)
    (hholder : ∀ x ∈ S, ∀ y ∈ S,
      ‖df x-df y‖ ≤ (M*ρ*ρ^α)*|x-y|^α) :
    (∀ x ∈ S, HasDerivAt (fun x => L (f x)) (L (df x)) x ∧
      |L (f x)| ≤ K*M ∧ |L (df x)| ≤ ρ*(K*M)) ∧
    ∀ x ∈ S, ∀ y ∈ S,
      |L (df x)-L (df y)| ≤ ((K*M)*ρ*ρ^α)*|x-y|^α := by
  constructor
  · intro x hx
    obtain ⟨hd,hf,hdf⟩ := hfirst x hx
    have hc := (L.hasFDerivAt.comp x hd.hasFDerivAt).hasDerivAt
    refine ⟨?_,?_,?_⟩
    · simpa [Function.comp_def] using hc
    · rw [← Real.norm_eq_abs]
      exact (L.le_opNorm (f x)).trans (mul_le_mul hL hf (norm_nonneg _) hK)
    · rw [← Real.norm_eq_abs]
      calc
        _ ≤ ‖L‖*‖df x‖ := L.le_opNorm _
        _ ≤ K*(ρ*M) := mul_le_mul hL hdf (norm_nonneg _) hK
        _ = ρ*(K*M) := by ring
  · intro x hx y hy
    rw [← map_sub,← Real.norm_eq_abs]
    calc
      _ ≤ ‖L‖*‖df x-df y‖ := L.le_opNorm _
      _ ≤ K*((M*ρ*ρ^α)*|x-y|^α) :=
        mul_le_mul hL (hholder x hx y hy) (norm_nonneg _) hK
      _ = ((K*M)*ρ*ρ^α)*|x-y|^α := by ring

end SteklovLean.Costa
