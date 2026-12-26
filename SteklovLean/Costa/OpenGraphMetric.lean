module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic
public import SteklovLean.Costa.OpenGraphImmersion

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ImmersionInducedMetric
end SteklovLean.ImmersionInducedMetric
namespace SteklovLean.ImmersionPullbackMetric
end SteklovLean.ImmersionPullbackMetric

@[expose] public section

/-!
# Exact induced metric of the genuine open graph immersion

The source tangent carrier is ℂ over ℝ with the canonical open-subtype
charts. The target is EuclideanSpace ℝ (Fin 3). The metric below is the
inherited geometric pullbackInner, not an independently assumed metric.
-/
noncomputable section
namespace SteklovLean.Costa
open Manifold Set
open scoped Manifold ContDiff Topology RealInnerProductSpace
open SteklovLean.ImmersionInducedMetric SteklovLean.ImmersionPullbackMetric


/-- The derivative of a graph, with the actual Euclidean carrier conversion. -/
def openGraphDifferential (d : ℂ →L[ℝ] ℝ) : ℂ →L[ℝ] GraphAmbient :=
  (graphAmbientEquiv : (ℂ × ℝ) →L[ℝ] GraphAmbient).comp ((1 : ℂ →L[ℝ] ℂ).prod d)


lemma inner_graphAmbientEquiv (q w : ℂ) (s t : ℝ) :
    inner ℝ (graphAmbientEquiv (q, s)) (graphAmbientEquiv (w, t)) =
      q.re * w.re + q.im * w.im + s * t := by
  simp [graphAmbientEquiv, graphLinearEquiv, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_three]
  ring


end SteklovLean.Costa


