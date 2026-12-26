module

public import SteklovLean.Costa.ArticleBoundaryKinematicsUniform
public import SteklovLean.Costa.SaddleRescaledBoundaryUniformFlatteningChart

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set
open scoped NNReal ContDiff
set_option maxHeartbeats 6000000

/-- Every actual radial-root boundary curve has simultaneous uniform speed,
acceleration and third-derivative controls. -/
theorem costaArticleBoundary_radialRoot_full_kinematics_uniform :
    ∃ C > 0, ∃ e > 0, ∀ ε (hε : 0 < ε), ε < e → ∀ y : ℂ, ‖y‖ = 1 →
      ∀ radius : ℝ → ℝ,
        (∀ t : ℝ, radius t ∈ Ioo (1/2) (3/2) ∧
          ε • (radius t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
          ‖ε • (radius t • saddleUnitCircleDirection y t)‖^2 +
            saddleGraphHeight (ε • (radius t • saddleUnitCircleDirection y t))^2 = ε^2) →
      ∀ t : ℝ,
        (1/2:ℝ) ≤ ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ∧
        ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2 ∧
        ‖iteratedDeriv 3 (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤ C := by
  obtain ⟨C,hC,a,ha,hkin⟩ := costaArticleBoundary_radialRoot_kinematics_uniform
  obtain ⟨b,hb,hcharts⟩ := saddleRescaledSphereLevel_global_article_boundary_uniform_flattening_charts
  obtain ⟨c,hc,hroot⟩ := saddleRescaledSphereLevel_existsUnique_radial_root
  refine ⟨C,hC,min a (min b c),by positivity,?_⟩
  intro ε hε he y hy radius hspec t
  have hs : ε < a ∧ ε < b ∧ ε < c := by simpa [lt_min_iff] using he
  obtain ⟨r,_,_,_,_,hr,_⟩ := hcharts ε hε hs.2.1 y hy
  have hradius : radius = r := by
    funext z
    obtain ⟨_,_,hu⟩ := hroot ε hε hs.2.2 (saddleUnitCircleDirection y z)
      (saddleUnitCircleDirection_norm hy z)
    exact (hu _ (hspec z)).trans (hu _ ⟨(hr z).1,(hr z).2.1,(hr z).2.2.1⟩).symm
  have hacc : ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2 := by
    simpa [hradius] using (hr t).2.2.2.2
  obtain ⟨hspeed,hthird⟩ := hkin ε hε hs.1 y hy radius hspec t
  exact ⟨hspeed,hacc,hthird⟩

end SteklovLean.Costa
