module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.ArticleWeightedSourceProperness

@[expose] public section

/-! Index on the canonical exterior subset of the regular Costa carrier. -/
noncomputable section
namespace SteklovLean.Costa
open Set Filter Manifold
open scoped Topology ContDiff Manifold

/-- The canonical exterior carrier is closed in the regular carrier. -/
theorem costaArticleExterior_closedEmbedding (ε : ℝ) :
    Topology.IsClosedEmbedding (Subtype.val : CostaArticleExteriorDomain ε → costaRegularTorusOpen) := by
  have hc : IsClosed {q : costaRegularTorusOpen | ε ≤ ‖costaEuclideanTorusMap q‖} :=
    isClosed_le continuous_const (continuous_norm.comp contMDiff_costaEuclideanTorusMap.continuous)
  exact hc.isClosedEmbedding_subtypeVal


end SteklovLean.Costa
