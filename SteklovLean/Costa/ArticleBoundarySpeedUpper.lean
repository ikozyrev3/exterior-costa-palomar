module

public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import SteklovLean.Costa.SaddleRescaledBoundaryConformalParam

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set
open scoped ContDiff
set_option maxHeartbeats 4000000

/-- The upper speed estimate applies to every radial root satisfying the
article's exact boundary equation, by uniqueness of the root. -/
theorem costaArticleBoundary_radialRoot_speed_upper_uniform :
    ∃ e > 0, ∀ ε (hε : 0 < ε), ε < e → ∀ y : ℂ, ‖y‖ = 1 →
      ∀ radius : ℝ → ℝ,
        (∀ t : ℝ, radius t ∈ Ioo (1/2) (3/2) ∧
          ε • (radius t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
          ‖ε • (radius t • saddleUnitCircleDirection y t)‖^2 +
            saddleGraphHeight (ε • (radius t • saddleUnitCircleDirection y t))^2 = ε^2) →
      ∀ t : ℝ, ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤ 2 := by
  obtain ⟨a,ha,hupper⟩ := saddleRescaledSphereLevel_global_article_boundary_speed_upper_bound
  obtain ⟨b,hb,hroot⟩ := saddleRescaledSphereLevel_existsUnique_radial_root
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro ε hε he y hy radius hspec t
  obtain ⟨r,_,_,hr,hbound⟩ := hupper ε hε (he.trans_le (min_le_left _ _)) y hy
  have heq : radius = r := by
    funext z
    obtain ⟨_,_,hu⟩ := hroot ε hε (he.trans_le (min_le_right _ _))
      (saddleUnitCircleDirection y z) (saddleUnitCircleDirection_norm hy z)
    exact (hu _ (hspec z)).trans (hu _ (hr z)).symm
  simpa [heq] using hbound t

end SteklovLean.Costa
