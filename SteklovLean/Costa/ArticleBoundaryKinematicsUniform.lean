module

public import SteklovLean.Costa.SaddleRescaledBoundaryArticleC3

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set
open scoped NNReal ContDiff
set_option maxHeartbeats 6000000

/-- Every radial-root parameterization of the actual article boundary has
the same uniform speed and third-derivative bounds. -/
theorem costaArticleBoundary_radialRoot_kinematics_uniform :
    ∃ C > 0, ∃ e > 0, ∀ ε (hε : 0 < ε), ε < e → ∀ y : ℂ, ‖y‖ = 1 →
      ∀ radius : ℝ → ℝ,
        (∀ t : ℝ, radius t ∈ Ioo (1/2) (3/2) ∧
          ε • (radius t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
          ‖ε • (radius t • saddleUnitCircleDirection y t)‖^2 +
            saddleGraphHeight (ε • (radius t • saddleUnitCircleDirection y t))^2 = ε^2) →
      ∀ t : ℝ,
        (1/2:ℝ) ≤ ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ∧
        ‖iteratedDeriv 3 (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤ C := by
  obtain ⟨C,hC,_,_,a,ha,hthird⟩ := saddleRescaledSphereLevel_global_article_boundary_third_derivative_estimate
  obtain ⟨b,hb,hlow⟩ := saddleRescaledSphereLevel_global_article_boundary_speed_lower_bound
  obtain ⟨c,hc,hroot⟩ := saddleRescaledSphereLevel_existsUnique_radial_root
  refine ⟨C+1,by positivity,min a (min b (min c 1)),by positivity,?_⟩
  intro ε hε he y hy radius hspec t
  have hs : ε < a ∧ ε < b ∧ ε < c ∧ ε < 1 := by simpa [lt_min_iff] using he
  obtain ⟨r,_,_,_,_,hr⟩ := hthird ε hε hs.1 y hy
  obtain ⟨v,_,_,_,_,hv⟩ := hlow ε hε hs.2.1 y hy
  have hradius : radius = r := by
    funext z
    obtain ⟨_,_,hu⟩ := hroot ε hε hs.2.2.1 (saddleUnitCircleDirection y z)
      (saddleUnitCircleDirection_norm hy z)
    exact (hu _ (hspec z)).trans (hu _ ⟨(hr z).1,(hr z).2.1,(hr z).2.2.1⟩).symm
  have hvradius : radius = v := by
    funext z
    obtain ⟨_,_,hu⟩ := hroot ε hε hs.2.2.1 (saddleUnitCircleDirection y z)
      (saddleUnitCircleDirection_norm hy z)
    exact (hu _ (hspec z)).trans (hu _ ⟨(hv z).1,(hv z).2.1,(hv z).2.2.1⟩).symm
  constructor
  · simpa [hvradius] using (hv t).2.2.2
  · let circle := saddleUnitCircleDirection y
    have hsecond : deriv (deriv circle) = -circle := by
      funext z
      simpa [circle] using saddleUnitCircleDirection_second_derivative y z
    have hthirdcircle : iteratedDeriv 3 circle t = -deriv circle t := by
      rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_one]
      change deriv (deriv (deriv circle)) t = -deriv circle t
      rw [hsecond]
      simp
    have hcircle : ‖iteratedDeriv 3 circle t‖ = 1 := by
      rw [hthirdcircle,norm_neg]
      simpa [circle] using saddleUnitCircleDirection_fderiv_one_norm hy t
    have herror := (hr t).2.2.2.1
    have hnorm := norm_sub_norm_le (iteratedDeriv 3 (saddleRescaledBoundaryArticleCoordinate ε r y) t)
      (iteratedDeriv 3 circle t)
    rw [hcircle] at hnorm
    have hεsq : ε^2 ≤ 1 := by nlinarith [hs.2.2.2.le]
    rw [hradius]
    nlinarith only [hnorm,herror,mul_nonneg hC.le (sub_nonneg.mpr hεsq)]

end SteklovLean.Costa
