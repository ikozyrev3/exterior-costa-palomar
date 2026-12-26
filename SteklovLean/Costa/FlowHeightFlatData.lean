module

public import SteklovLean.Costa.FlowHeightFlatFirstJet

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1200000

theorem costaArticle_flat_height_data (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (hα : α ≤ 1) (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (x : costaPhysicalHoleInteriorLift ε) (hx : x.val ∈ costaRegularParameters) :
    ∃ R M c C N J : ℝ, ∃ B : ℝ≥0, 0 < R ∧ 0 < M ∧ 0 < c ∧ 0 < C ∧ 0 < N ∧ 0 ≤ J ∧
      ∀ r : ℝ, 0 < r → r ≤ R → ∀ a : ℂ, ∀ h : ℝ, ‖a‖ ≤ R → ‖a‖ = |h| → h ≠ 0 →
        let φ := costaHeightFlatChart (costaHeightFlatOrigin x.val r) r
        let A := costaHeightFlatLinear r
        let q := fun z => costaHeightCoefficients (costaArticleSectionKernel D)
          (costaTimeReading H ε hε α u) (φ z+a)
        let F := fun z => r^2 * costaHeightForcing (costaArticleSectionKernel D)
          (costaTimeReading H ε hε α u) a h (φ z)
        (∀ z ∈ costaGTOuterHalfSquare, ‖q z‖ ≤ M ∧ ∀ ξ : ℝ × ℝ,
          c * (ξ.1^2+ξ.2^2) ≤ (q z).1 * ξ.1^2 + 2*(q z).2.1*ξ.1*ξ.2 + (q z).2.2*ξ.2^2 ∧
          (q z).1 * ξ.1^2 + 2*(q z).2.1*ξ.1*ξ.2 + (q z).2.2*ξ.2^2 ≤ C * (ξ.1^2+ξ.2^2)) ∧
        (∀ y ∈ costaGTOuterHalfSquare, ∀ z ∈ costaGTOuterHalfSquare,
          dist (q y) (q z) ≤ (B:ℝ) * ‖A‖ * dist y z) ∧
        (∀ z ∈ costaGTOuterHalfSquare, ‖F z‖ ≤ r^2*N) ∧
        ∀ y ∈ costaGTOuterHalfSquare, ∀ z ∈ costaGTOuterHalfSquare,
          dist (F y) (F z) ≤ r^2 * J * ‖A‖ ^ (α:ℝ) * dist y z ^ (α:ℝ) := by
  obtain ⟨s,M,c,C,B,hs,hM,hc,hC,hcoeff⟩ :=
    costaArticle_height_coefficients D ha H ε hε α u x hx
  obtain ⟨t,N,J,ht,hN,hJ,hforce⟩ :=
    costaArticle_height_forcing D ha H ε hε α hα u x hx
  let R := min s t
  refine ⟨R,M,c,C,N,J,B,by dsimp [R]; positivity,hM,hc,hC,hN,hJ,?_⟩
  intro r hr hrR a h har hh hn φ A q F
  have hrs : R ≤ s := min_le_left _ _
  have hrt : R ≤ t := min_le_right _ _
  have hm (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) :
      φ z ∈ closedBall x.val R :=
    closedBall_subset_closedBall hrR (costaHeightFlatOrigin_ball x.val r hr z hz)
  have hq := hcoeff a (har.trans hrs)
  have hf := hforce a h (har.trans hrt) hh hn
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    exact hq.2 (φ z) (closedBall_subset_closedBall hrs (hm z hz))
  · intro y hy z hz
    have hp := hq.1.dist_le_mul (φ y) (closedBall_subset_closedBall hrs (hm y hy))
      (φ z) (closedBall_subset_closedBall hrs (hm z hz))
    have hd := costaHeightFlatChart_dist (costaHeightFlatOrigin x.val r) r y z
    exact hp.trans (by nlinarith [mul_le_mul_of_nonneg_left hd B.coe_nonneg])
  · intro z hz
    dsimp [F]
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_left (hf.1 (φ z) (closedBall_subset_closedBall hrt (hm z hz))) (sq_nonneg r)
  · intro y hy z hz
    dsimp [F]
    rw [dist_eq_norm,← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r),← dist_eq_norm]
    have hd := Real.rpow_le_rpow dist_nonneg (costaHeightFlatChart_dist
      (costaHeightFlatOrigin x.val r) r y z) α.coe_nonneg
    rw [Real.mul_rpow (norm_nonneg _) dist_nonneg] at hd
    have hh' := hf.2 (φ y) (closedBall_subset_closedBall hrt (hm y hy))
      (φ z) (closedBall_subset_closedBall hrt (hm z hz))
    calc
      r^2 * dist _ _ ≤ r^2 * (J * (‖A‖ ^ (α:ℝ) * dist y z ^ (α:ℝ))) :=
        mul_le_mul_of_nonneg_left (hh'.trans (mul_le_mul_of_nonneg_left hd hJ)) (sq_nonneg r)
      _ = _ := by ring

end SteklovLean.Costa
