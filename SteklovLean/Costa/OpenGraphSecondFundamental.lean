module

public import SteklovLean.Costa.OpenGraphMetric

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ImmersionGaussFormula
end SteklovLean.ImmersionGaussFormula
namespace SteklovLean.ImmersionNormalProjection
end SteklovLean.ImmersionNormalProjection
namespace SteklovLean.ImmersionPointwiseSecondFundamentalForm
end SteklovLean.ImmersionPointwiseSecondFundamentalForm
namespace SteklovLean.ImmersionSecondFundamentalFormSymmetry
end SteklovLean.ImmersionSecondFundamentalFormSymmetry

@[expose] public section

/-!
# The genuine second fundamental form of an open graph

The normal projection and second fundamental form are the inherited geometric
objects of the actual C2Immersion. Their input is the Hessian of the actual
height, derived from the fixed-chart representative, with no minimality premise.
-/
noncomputable section
namespace SteklovLean.Costa
open Manifold Set Filter
open scoped Manifold ContDiff Topology
open SteklovLean.ImmersionNormalProjection
open SteklovLean.ImmersionPointwiseSecondFundamentalForm
open SteklovLean.ImmersionSecondFundamentalFormSymmetry
open SteklovLean.ImmersionGaussFormula

lemma hasFDerivAt_openGraphReading {f : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    HasFDerivAt (fun q : ℂ ↦ graphAmbientEquiv (q, f q))
      (openGraphDifferential (fderiv ℝ f z)) z :=
  graphAmbientEquiv.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk hf.hasFDerivAt)


end SteklovLean.Costa
