module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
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
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! # A uniform gap on a finite-dimensional negative space

A quadratic form on a finite coordinate space is continuous, so a negative form has a uniform negative
margin on the unit sphere. -/

open scoped BigOperators

noncomputable section

namespace SteklovLean.Costa

/-- Every real quadratic form on a finite coordinate space is a continuous
quadratic polynomial. The proof writes its polar bilinear form in the
coordinate basis, so it does not assume a topology on the original test
function space. -/
theorem costa_continuous_quadraticForm_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : QuadraticForm ℝ (ι → ℝ)) : Continuous q := by
  classical
  let e : ι → (ι → ℝ) := fun i => Pi.single i 1
  have hx (x : ι → ℝ) : x = ∑ i, x i • e i := by
    ext j
    simp [e, Pi.single_apply]
  have hbexp (x y : ι → ℝ) : QuadraticMap.polar q x y =
      ∑ i, ∑ j, x i * y j * QuadraticMap.polar q (e i) (e j) := by
    change q.polarBilin x y = _
    calc
      q.polarBilin x y = q.polarBilin (∑ i, x i • e i) (∑ j, y j • e j) := by
        rw [← hx x, ← hx y]
      _ = ∑ i, q.polarBilin (x i • e i) (∑ j, y j • e j) := by
        exact LinearMap.map_sum₂ q.polarBilin Finset.univ _ _
      _ = ∑ i, (q.polarBilin.flip (∑ j, y j • e j)) (x i • e i) := by
        simp only [LinearMap.flip_apply]
      _ = ∑ i, ∑ j, (q.polarBilin.flip (y j • e j)) (x i • e i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact LinearMap.map_sum₂ q.polarBilin.flip Finset.univ _ _
      _ = ∑ i, ∑ j, q.polarBilin (x i • e i) (y j • e j) := by
        simp only [LinearMap.flip_apply]
      _ = ∑ i, ∑ j, x i * y j * q.polarBilin (e i) (e j) := by
        simp only [map_smul, LinearMap.smul_apply]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        simp only [smul_eq_mul]
        ring
  have hqexp (x : ι → ℝ) : q x =
      (1 / 2 : ℝ) * ∑ i, ∑ j,
        x i * x j * q.polarBilin (e i) (e j) := by
    calc
      q x = (1 / 2 : ℝ) * QuadraticMap.polar q x x := by
        rw [QuadraticMap.polar_self]
        ring
      _ = _ := by rw [hbexp x x]; rfl
  let p : (ι → ℝ) → ℝ := fun x =>
    (1 / 2 : ℝ) * ∑ i, ∑ j, x i * x j * q.polarBilin (e i) (e j)
  have hp : Continuous p := by
    dsimp [p]
    fun_prop
  exact hp.congr fun x => (hqexp x).symm


end SteklovLean.Costa


