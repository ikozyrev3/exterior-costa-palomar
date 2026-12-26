module

public import SteklovLean.Costa.ArticleRobinShiftedForm
public import SteklovLean.Costa.PhysicalHoleRobinCovariance

@[expose] public section

/-! Pointwise invariance of the actual Robin boundary pairing. -/
noncomputable section
set_option maxHeartbeats 800000
namespace SteklovLean.Costa
open scoped NNReal

lemma costaConformalLogFactor_sourceAction
    (e : costaArticleSymmetryGroup) (q : costaRegularTorusOpen) :
    costaConformalLogFactor (costaArticleSourceAction e q) = costaConformalLogFactor q := by
  unfold costaConformalLogFactor
  rw [costaConformalMetricFactor_sourceAction]

theorem costaArticlePhysicalHoleShiftedBoundaryDensity_pullback
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleBoundary ε) :
    costaArticlePhysicalHoleShiftedBoundaryPairingDensity hHM ε hε ha α
      (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u)
      (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e v) q =
    costaArticlePhysicalHoleShiftedBoundaryPairingDensity hHM ε hε ha α u v
      (costaPhysicalBoundaryAction ε e q) := by
  have hu := costaWeightedSourceBoundaryValue_pullback_apply hHM ε hε α e u q
  have hv := costaWeightedSourceBoundaryValue_pullback_apply hHM ε hε α e v q
  have hc : costaConformalLogFactor (costaPhysicalBoundaryToRegular hHM ε ha
      (costaPhysicalBoundaryAction ε e q)) =
      costaConformalLogFactor (costaPhysicalBoundaryToRegular hHM ε ha q) := by
    rw [costaPhysicalBoundaryToRegular_action, costaConformalLogFactor_sourceAction]
  unfold costaArticlePhysicalHoleShiftedBoundaryPairingDensity
  exact congrArg (fun p : ℝ × ℝ × ℝ => ε⁻¹ * Real.exp p.1 * p.2.1 * p.2.2)
    (show (_, _, _) = (_, _, _) from Prod.ext hc.symm (Prod.ext hu hv))

end SteklovLean.Costa
