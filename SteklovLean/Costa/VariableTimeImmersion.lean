module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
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
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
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
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! Linear criteria for variable-time flow immersions. -/
noncomputable section
namespace SteklovLean.Costa

/-- A variable-time differential is injective when the starting tangent is
transverse to the flow velocity, and the fixed-time differential is injective. -/
theorem variableTime_differential_injective
    {E A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (Dx : E →L[ℝ] A) (Dτ : E →L[ℝ] ℝ)
    (L : A × ℝ →L[ℝ] B) (M : A →L[ℝ] B) (w : A)
    (hL : ∀ v t, L (v, t) = M (v + t • w))
    (hM : Function.Injective M)
    (htrans : ∀ v : E, ∀ t : ℝ, Dx v + t • w = 0 → v = 0) :
    Function.Injective (L.comp (Dx.prod Dτ)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply htrans v (Dτ v)
  apply hM
  change L (Dx v, Dτ v) = 0 at hv
  rw [hL] at hv
  simpa using hv

/-- A transverse velocity is detected by any linear functional that
annihilates the initial tangent. -/
theorem variableTime_transverse_of_covector
    {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (Dx : E →L[ℝ] A) (hx : Function.Injective Dx)
    (w : A) (ell : A →L[ℝ] ℝ) (hell : ∀ v, ell (Dx v) = 0) (hw : ell w ≠ 0) :
    ∀ v : E, ∀ t : ℝ, Dx v + t • w = 0 → v = 0 := by
  intro v t h
  have ht : t = 0 := by
    have hh := congrArg ell h
    simp only [map_add, map_smul, smul_eq_mul, hell, zero_add, map_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_right hw
  rw [ht, zero_smul, add_zero] at h
  exact hx (by simpa using h)

end SteklovLean.Costa
