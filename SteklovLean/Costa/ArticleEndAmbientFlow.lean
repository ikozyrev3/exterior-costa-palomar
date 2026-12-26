module

public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import SteklovLean.Costa.ArticleEndVerticalPaths

@[expose] public section

/-! The global scalar end flow lifts to global trajectories of the full article
cutoff field wherever the horizontal radius lies in its end plateau. -/
noncomputable section
namespace SteklovLean.Costa

open Filter
open scoped Topology

/-- Lift a vertical height to the ambient line over a fixed horizontal point. -/
def costaArticleEndSpeedLift (p : CostaAmbient) (z : ℝ) : CostaAmbient :=
  p + (z - p 2) • costaVerticalUnitDirection

@[simp] theorem costaArticleEndSpeedLift_apply_two (p : CostaAmbient) (z : ℝ) :
    costaArticleEndSpeedLift p z 2 = z := by
  simp [costaArticleEndSpeedLift, costaVerticalUnitDirection, costaAmbientCoordinates]

theorem costaArticleEndSpeedLift_horizontalPosition (p : CostaAmbient) (z : ℝ) :
    costaArticleAmbientHorizontalPosition (costaArticleEndSpeedLift p z) =
      costaArticleAmbientHorizontalPosition p := by
  have h0 : costaVerticalUnitDirection 0 = 0 := by
    simp [costaVerticalUnitDirection, costaAmbientCoordinates]
  have h1 : costaVerticalUnitDirection 1 = 0 := by
    simp [costaVerticalUnitDirection, costaAmbientCoordinates]
  simp [costaArticleAmbientHorizontalPosition, costaArticleEndSpeedLift, h0, h1]

theorem costaArticleEndSpeedLift_hasDerivAt
    (p : CostaAmbient) {z : ℝ → ℝ} {z' t : ℝ}
    (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ costaArticleEndSpeedLift p (z s))
      (z' • costaVerticalUnitDirection) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ z s - p 2) z' t := hz.sub_const (p 2)
  have hsmul := hsub.smul_const costaVerticalUnitDirection
  have hadd := HasDerivAt.const_add p hsmul
  simpa [costaArticleEndSpeedLift, Function.comp_def] using hadd


end SteklovLean.Costa
