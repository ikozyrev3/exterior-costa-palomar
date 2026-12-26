module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic

@[expose] public section

/-! The divergence form of the Euclidean minimal-graph operator and its
Hessian-numerator identity on the actual complex plane. -/

noncomputable section
namespace SteklovLean.Costa


def graphSlopeX (f : ℂ → ℝ) : ℂ → ℝ := fun z => fderiv ℝ f z 1
def graphSlopeY (f : ℂ → ℝ) : ℂ → ℝ := fun z => fderiv ℝ f z Complex.I
def graphSlopeSquare (f : ℂ → ℝ) : ℂ → ℝ := fun z =>
  1 + graphSlopeX f z ^ 2 + graphSlopeY f z ^ 2


end SteklovLean.Costa
