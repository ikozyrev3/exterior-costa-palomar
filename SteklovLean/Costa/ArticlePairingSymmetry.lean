module

public import SteklovLean.Costa.ArticleBoundaryDensitySymmetry
public import SteklovLean.Costa.ArticleGradientSymmetry

@[expose] public section

/-! Pullback of the shifted form, with the boundary measure obligation explicit. -/
noncomputable section
set_option maxHeartbeats 1200000
namespace SteklovLean.Costa
open MeasureTheory
open scoped NNReal

theorem costaArticlePhysicalHoleShiftedPairing_pullback_of_boundary
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup)
    (he : MeasurePreserving (costaPhysicalBoundaryAction ε e)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha))
    (hemb : MeasurableEmbedding (costaPhysicalBoundaryAction ε e))
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticlePhysicalHoleShiftedPairing hHM ε hε ha α
      (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u)
      (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e v) =
    costaArticlePhysicalHoleShiftedPairing hHM ε hε ha α u v := by
  have hb :
      (∫ q, costaArticlePhysicalHoleShiftedBoundaryPairingDensity hHM ε hε ha α
        (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u)
        (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e v) q
          ∂costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha) =
      ∫ q, costaArticlePhysicalHoleShiftedBoundaryPairingDensity hHM ε hε ha α u v q
        ∂costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha := by
    calc
      _ = ∫ q, costaArticlePhysicalHoleShiftedBoundaryPairingDensity hHM ε hε ha α u v
          (costaPhysicalBoundaryAction ε e q)
            ∂costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha := by
        apply integral_congr_ae
        filter_upwards [] with q
        exact costaArticlePhysicalHoleShiftedBoundaryDensity_pullback hHM ε hε ha α e u v q
      _ = _ := he.integral_comp hemb _
  exact congrArg₂ (· + ·)
    (costaArticlePhysicalHoleShiftedInteriorIntegral_pullback hHM ε hε α e u v) hb

end SteklovLean.Costa
