module

public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import SteklovLean.Costa.SaddleRescaledBoundaryConformalParam

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set
open scoped ContDiff
set_option maxHeartbeats 5000000

/-- Every actual radial-root article curve stays in the fixed disk of radius
two, uniformly as the physical hole shrinks. -/
theorem costaArticleBoundary_radialRoot_value_upper_uniform :
    ∃ e > 0, ∀ ε (hε : 0 < ε), ε < e → ∀ y : ℂ, ‖y‖ = 1 →
      ∀ radius : ℝ → ℝ,
        (∀ t : ℝ, radius t ∈ Ioo (1/2) (3/2) ∧
          ε • (radius t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
          ‖ε • (radius t • saddleUnitCircleDirection y t)‖^2 +
            saddleGraphHeight (ε • (radius t • saddleUnitCircleDirection y t))^2 = ε^2) →
      ∀ t : ℝ, ‖saddleRescaledBoundaryArticleCoordinate ε radius y t‖ ≤ 2 := by
  obtain ⟨K,hK,a,ha,hvalue⟩ := saddleRescaledSphereLevel_global_article_boundary_value_estimate
  obtain ⟨b,hb,hroot⟩ := saddleRescaledSphereLevel_existsUnique_radial_root
  let e : ℝ := min a (min b (min 1 (1/(K+1))))
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨e,he,?_⟩
  intro ε hε hεsmall y hy radius hspec t
  have hs : ε < a ∧ ε < b ∧ ε < 1 ∧ ε < 1/(K+1) := by
    simpa [e,lt_min_iff] using hεsmall
  obtain ⟨r,_,_,hr⟩ := hvalue ε hε hs.1 y hy
  have heq : radius = r := by
    funext z
    obtain ⟨_,_,hu⟩ := hroot ε hε hs.2.1
      (saddleUnitCircleDirection y z) (saddleUnitCircleDirection_norm hy z)
    exact (hu _ (hspec z)).trans (hu _ ⟨(hr z).1,(hr z).2.1,(hr z).2.2.1⟩).symm
  have hε2 : ε^2 ≤ ε := by nlinarith [hs.2.2.1]
  have hεK : ε*(K+1) < 1 := (lt_div_iff₀ (by linarith : 0 < K+1)).mp hs.2.2.2
  have hsmall : K*ε^2 ≤ 1 := by nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hε2)]
  have hdiff := (hr t).2.2.2
  have hcircle : ‖saddleUnitCircleDirection y t‖ = 1 := saddleUnitCircleDirection_norm hy t
  have htriangle := norm_sub_norm_le (saddleRescaledBoundaryArticleCoordinate ε r y t)
    (saddleUnitCircleDirection y t)
  rw [hcircle] at htriangle
  rw [heq]
  linarith

end SteklovLean.Costa
