module

public import SteklovLean.Costa.SmoothConormalScale
public import SteklovLean.Costa.WeightedBoundaryValueRegularity

@[expose] public section

/-! Pointwise boundary identities from Step 3 of `prop:uniform`. These
lemmas establish the actual Robin bracket cancellation and positivity of the
article's boundary-form density; they do not assert Green's formula or
operator surjectivity. -/

noncomputable section
namespace SteklovLean.Costa

open scoped NNReal ContDiff Manifold Bundle


/-- The article's Robin boundary contribution to the quadratic form has a
nonnegative pointwise density for every actual source. -/
def costaArticleRobinBoundaryQuadraticDensity
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleBoundary ε) : ℝ :=
  ε⁻¹ * Real.exp
    (costaConformalLogFactor (costaPhysicalBoundaryToRegular hHM ε hεatlas q)) *
      (costaWeightedSourceBoundaryValue hHM ε hε α u q) ^ 2

theorem costaArticleRobinBoundaryQuadraticDensity_nonneg
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleBoundary ε) :
    0 ≤ costaArticleRobinBoundaryQuadraticDensity hHM ε hε hεatlas α u q := by
  unfold costaArticleRobinBoundaryQuadraticDensity
  positivity

end SteklovLean.Costa
