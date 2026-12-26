module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.PSeries
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import SteklovLean.Costa.ScalarCoverSmoothness

@[expose] public section

/-! Scalar symmetry identities in the actual translated conformal coordinates. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Filter Manifold
open scoped Topology Manifold ContDiff ComplexConjugate

lemma costaScalarCoverReadout_add_period (u : costaRegularTorusOpen → ℝ)
    (l : squareLattice) (z : ℂ) :
    costaScalarCoverReadout u (z + l) = costaScalarCoverReadout u z := by
  classical
  unfold costaScalarCoverReadout
  simp only [costaRegularParameters_add_period]
  split_ifs with hz
  · congr 1
    apply Subtype.ext
    exact costaTorusProjection_add_period z l
  · rfl


end SteklovLean.Costa
