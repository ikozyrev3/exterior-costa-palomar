module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.MeasureTheory.Function.L2Space
public import SteklovLean.Costa.ScalarCoverSmoothness

@[expose] public section

/-! The first jet at the planar compactification point for actual torus scalars. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Filter Manifold
open scoped Topology Manifold ContDiff ComplexConjugate

lemma contDiffAt_costaCompactScalarCover {n : ℕ∞} (u : CostaParameterTorus → ℝ) (z : ℂ)
    (hu : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) n u (costaTorusProjection z)) :
    ContDiffAt ℝ n (u ∘ costaTorusProjection) z := by
  apply contMDiffAt_iff_contDiffAt.mp
  exact hu.comp z ((contMDiff_costaTorusProjection.of_le
    (show (n : WithTop ℕ∞) ≤ ∞ by simp)) z)


end SteklovLean.Costa
