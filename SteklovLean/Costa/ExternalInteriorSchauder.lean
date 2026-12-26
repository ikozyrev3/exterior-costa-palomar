module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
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

@[expose] public section

/-! The statement of the interior Schauder estimate for the center-weight-normalized Costa Jacobi equation. The principal
part is the ordinary Laplacian; the zero-order coefficient and source have separately stated Holder and supremum controls.
The estimate is proved in `InteriorSchauder`. -/

noncomputable section
namespace SteklovLean.Costa

open Metric Complex InnerProductSpace Laplacian
open scoped NNReal Laplacian

def costaGTInteriorSchauderConclusion
    (α C uSup sourceSup sourceHolder : ℝ≥0) (u : ℂ → ℝ) : Prop :=
  let K : ℝ≥0 := C * (uSup + sourceSup + sourceHolder)
  (∀ y : Metric.ball (0 : ℂ) (1 / 2 : ℝ),
    ‖u y‖ ≤ (K : ℝ) ∧
      ‖fderiv ℝ u y‖ ≤ (K : ℝ) ∧
      ‖iteratedFDeriv ℝ 2 u y‖ ≤ (K : ℝ)) ∧
    HolderWith K α (fun y : Metric.ball (0 : ℂ) (1 / 2 : ℝ) =>
      iteratedFDeriv ℝ 2 u y)

/-- Explicit version of the classical interior Schauder estimate for
`Delta u + c*u = f` on the unit disk. The estimate constant is uniform over
all problems with the same exponent and coefficient bounds. The inputs include
the C2 solution with its existing Holder Hessian, a Holder zero-order
coefficient, a Holder source, and their separate supremum bounds. The
Holder-Hessian hypothesis matches the classical a-priori theorem; this
interface does not assert a regularity upgrade. The proof is `interiorSchauder` in `InteriorSchauder`. -/
def GilbargTrudinger1983InteriorSchauder : Prop :=
  ∀ (α : ℝ≥0), 0 < α → α < 1 →
    ∀ (coefficientSup coefficientHolder : ℝ≥0),
      ∃ C : ℝ≥0, 0 < C ∧
        ∀ (u coefficient source : ℂ → ℝ)
          (uSup sourceSup sourceHolder solutionHolder : ℝ≥0),
          ContDiffOn ℝ 2 u (ball (0 : ℂ) 1) →
          HolderWith solutionHolder α
            (fun y : Metric.ball (0 : ℂ) 1 => iteratedFDeriv ℝ 2 u y) →
          HolderWith coefficientHolder α
            (fun y : Metric.ball (0 : ℂ) 1 => coefficient y) →
          (∀ y : Metric.ball (0 : ℂ) 1,
            ‖coefficient y‖ ≤ (coefficientSup : ℝ)) →
          HolderWith sourceHolder α
            (fun y : Metric.ball (0 : ℂ) 1 => source y) →
          (∀ y : Metric.ball (0 : ℂ) 1, ‖source y‖ ≤ (sourceSup : ℝ)) →
          (∀ y : Metric.ball (0 : ℂ) 1, ‖u y‖ ≤ (uSup : ℝ)) →
          (∀ y : Metric.ball (0 : ℂ) 1,
            Δ u y + coefficient y * u y = source y) →
          costaGTInteriorSchauderConclusion α C uSup sourceSup sourceHolder u


end SteklovLean.Costa
