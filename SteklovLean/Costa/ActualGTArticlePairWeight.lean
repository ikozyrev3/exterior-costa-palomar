module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import SteklovLean.Costa.FlatTorusLocalMetric

@[expose] public section

/-! The actual article weight is quantitatively comparable on every exact
local-Hölder pair ball in the physical carrier. The proof splits the true
near-saddle region from its complement and uses the Costa position chart. -/

noncomputable section
namespace SteklovLean.Costa

open Set Metric
open scoped Topology

/-- At every article-pair endpoint in the physical carrier, the center weight
is at most twice the endpoint weight. This is proved from the actual Costa
near-saddle position chart and the article cutoff outside `U₂`; no numerical
bound on the global weight's Lipschitz seminorm is assumed. -/
theorem costaPhysicalHole_weight_le_two_of_article_holder_ball
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (q x : CostaPhysicalHoleCarrier ε)
    (hx : x.val ∈ ball q.val
      (costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))) :
    costaPhysicalHoleWeight hHM ε q ≤
      2 * costaPhysicalHoleWeight hHM ε x := by
  let R := costaArticleScaleRadius hHM
  let wq := costaPhysicalHoleWeight hHM ε q
  let wx := costaPhysicalHoleWeight hHM ε x
  have hR : 0 < R := costaArticleScaleRadius_pos hHM
  have hρ : 0 < costaSaddleScaleRadius := costaSaddleScaleRadius_pos
  have hdist : dist x.val q.val < wq / (8 * Real.pi) := by
    simpa [wq] using Metric.mem_ball.mp hx
  by_cases hqU2 : q.val ∈ costaArticlePhysicalU2 hHM
  · by_cases hxU2 : x.val ∈ costaArticlePhysicalU2 hHM
    · have hqSublevel : costaInvariantTorusSaddleScale q.val < 2 * R := by
        have hU2 := hqU2
        rw [costaArticlePhysicalU2_eq_sublevel hHM] at hU2
        simpa [R] using hU2
      have hqRegion : q.val ∈ costaInvariantSaddleScaleRegion := by
        by_contra hnot
        have hconst := costaInvariantTorusSaddleScale_eq_const_outside q.val hnot
        have hRρ : R ≤ costaSaddleScaleRho := costaArticleScaleRadius_le hHM
        dsimp [R] at hqSublevel hRρ
        linarith [costaSaddleScaleRho_pos]
      obtain ⟨e, himage⟩ := (costaInvariantSaddleScaleRegion_mem q.val).mp hqRegion
      obtain ⟨z, hz, hzq⟩ := himage
      have hzlocal : z ∈ ball omega costaSaddleScaleRadius := by
        exact Metric.ball_subset_ball (by linarith [hρ]) hz
      have hzclosed : z ∈ closedBall omega (2 * costaSaddleScaleRadius) :=
        Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by linarith [hρ])) hzlocal
      let q' := costaArticleFullTorusAction e q.val
      let x' := costaArticleFullTorusAction e x.val
      have hq'action : q' = costaTorusProjection z := hzq.symm
      have hx'U2 : x' ∈ costaArticlePhysicalU2 hHM :=
        (costaArticlePhysicalU2_invariant hHM e x.val).mpr hxU2
      have hqweight : wq = ‖costaEuclideanCover z‖ := by
        change costaArticleSaddleWeight hHM q.val = _
        rw [costaArticleSaddleWeight_eq_position_on_U2 hHM q.val hqU2]
        calc
          costaTorusPositionNorm q.val = costaTorusPositionNorm q' :=
            (costaTorusPositionNorm_action e ⟨q.val, hqU2.1⟩).symm
          _ = costaTorusPositionNorm (costaTorusProjection z) := by rw [hq'action]
          _ = ‖costaEuclideanCover z‖ :=
            costaTorusPositionNorm_coe (costaSaddleScaleRadius_control z hzclosed).1
      have hx'ball : x' ∈ ball (costaTorusProjection z)
          (‖costaEuclideanCover z‖ / (4 * Real.pi)) := by
        rw [Metric.mem_ball, ← hq'action]
        have hdist' : dist x' q' < wq / (8 * Real.pi) := by
          calc
            dist x' q' = dist x.val q.val :=
              (costaArticleFullTorusAction e).dist_eq x.val q.val
            _ < wq / (8 * Real.pi) := hdist
        have hrad : wq / (8 * Real.pi) <
            ‖costaEuclideanCover z‖ / (4 * Real.pi) := by
          rw [hqweight]
          have hcenterpos : 0 < ‖costaEuclideanCover z‖ := by
            rw [← hqweight]
            exact costaPhysicalHoleWeight_pos hHM ε hε q
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.pi_pos, hcenterpos]
        exact hdist'.trans hrad
      obtain ⟨t, hxt, htdist⟩ :=
        costaTorusProjection_exists_lift_in_ball x' z (Metric.mem_ball.mp hx'ball)
      have htStep := costaSaddleScaleRadius_step1_ball_control z hzlocal t
        (by simpa only [dist_eq_norm] using htdist)
      have hxweight : wx = ‖costaEuclideanCover t‖ := by
        change costaArticleSaddleWeight hHM x.val = _
        rw [costaArticleSaddleWeight_eq_position_on_U2 hHM x.val hxU2]
        calc
          costaTorusPositionNorm x.val = costaTorusPositionNorm x' :=
            (costaTorusPositionNorm_action e ⟨x.val, hxU2.1⟩).symm
          _ = costaTorusPositionNorm (costaTorusProjection t) := by rw [← hxt]
          _ = ‖costaEuclideanCover t‖ :=
            costaTorusPositionNorm_coe htStep.2.1
      have hhalf : (1 / 2 : ℝ) * ‖costaEuclideanCover z‖ <
          ‖costaEuclideanCover t‖ := htStep.2.2.1
      change wq ≤ 2 * wx
      rw [hqweight, hxweight]
      nlinarith
    · have hqweight : wq < 2 * R := by
        change costaArticleSaddleWeight hHM q.val < 2 * R
        rw [costaArticleSaddleWeight_eq_position_on_U2 hHM q.val hqU2]
        have hpos : costaTorusPositionNorm q.val < 2 * R := by
          simpa [R] using hqU2.2
        exact hpos
      have hxweight : 2 * R ≤ wx := by
        change 2 * R ≤ costaArticleSaddleWeight hHM x.val
        exact (costaArticleSaddleWeight_bounds_outside_U2 hHM x.val hxU2).1
      change wq ≤ 2 * wx
      linarith
  · have hqBounds : 2 * R ≤ wq ∧ wq ≤ 3 * R := by
      change 2 * R ≤ costaArticleSaddleWeight hHM q.val ∧
        costaArticleSaddleWeight hHM q.val ≤ 3 * R
      exact costaArticleSaddleWeight_bounds_outside_U2 hHM q.val hqU2
    by_cases hxU2 : x.val ∈ costaArticlePhysicalU2 hHM
    · obtain ⟨e, himage⟩ :=
        (costaInvariantSaddleScaleRegion_mem x.val).mp (by
          have hscaleSub : costaInvariantTorusSaddleScale x.val < 2 * R := by
            have hU2 := hxU2
            rw [costaArticlePhysicalU2_eq_sublevel hHM] at hU2
            simpa [R] using hU2
          by_contra hnot
          have hconst := costaInvariantTorusSaddleScale_eq_const_outside x.val hnot
          have hRρ : R ≤ costaSaddleScaleRho := costaArticleScaleRadius_le hHM
          dsimp [R] at hscaleSub hRρ
          linarith [costaSaddleScaleRho_pos])
      obtain ⟨z, hz, hzx⟩ := himage
      have hzlocal : z ∈ ball omega costaSaddleScaleRadius := by
        exact Metric.ball_subset_ball (by linarith [hρ]) hz
      let q' := costaArticleFullTorusAction e q.val
      let x' := costaArticleFullTorusAction e x.val
      have hx'action : x' = costaTorusProjection z := hzx.symm
      have hq'outside : q' ∉ costaArticlePhysicalU2 hHM := by
        intro hq'where
        exact hqU2 ((costaArticlePhysicalU2_invariant hHM e q.val).mp hq'where)
      have hclose : dist q' (costaTorusProjection z) < 3 * R / (8 * Real.pi) := by
        calc
          dist q' (costaTorusProjection z) = dist q.val x.val := by
            rw [← hx'action]
            exact (costaArticleFullTorusAction e).dist_eq q.val x.val
          _ = dist x.val q.val := dist_comm _ _
          _ < wq / (8 * Real.pi) := hdist
          _ ≤ 3 * R / (8 * Real.pi) := by
            exact div_le_div_of_nonneg_right hqBounds.2 (by positivity)
      obtain ⟨t, hqt, htdist⟩ :=
        costaTorusProjection_exists_lift_in_ball q' z hclose
      have htdistSmall : dist t z < costaSaddleScaleRadius / 64 := by
        have hRbound : 3 * R / (8 * Real.pi) ≤
            costaSaddleScaleRadius / 64 := by
          rw [div_le_iff₀ (by positivity : 0 < 8 * Real.pi)]
          have hRρ : R ≤ costaSaddleScaleRho := costaArticleScaleRadius_le hHM
          unfold costaSaddleScaleRho at hRρ
          nlinarith [hRρ]
        exact htdist.trans_le hRbound
      have hzclosed : z ∈ closedBall omega (2 * costaSaddleScaleRadius) :=
        Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by linarith [hρ])) hzlocal
      have htlocal : t ∈ ball omega (2 * costaSaddleScaleRadius) := by
        rw [Metric.mem_ball]
        calc
          dist t omega ≤ dist t z + dist z omega := dist_triangle t z omega
          _ < costaSaddleScaleRadius / 64 + costaSaddleScaleRadius :=
            add_lt_add_of_le_of_lt (le_of_lt htdistSmall)
              (Metric.mem_ball.mp hzlocal)
          _ < 2 * costaSaddleScaleRadius := by nlinarith [hρ]
      have htclosed : t ∈ closedBall omega (2 * costaSaddleScaleRadius) :=
        Metric.ball_subset_closedBall htlocal
      have htreg := (costaSaddleScaleRadius_control t htclosed).1
      have hq'reg : q' ∈ costaRegularTorusDomain := by
        rw [← hqt]
        exact (mem_costaRegularTorusDomain t).mpr htreg
      have hq'position : 2 * R ≤ costaTorusPositionNorm q' := by
        by_contra hnot
        apply hq'outside
        exact ⟨hq'reg, lt_of_not_ge hnot⟩
      have hq'position' : 2 * R ≤ ‖costaEuclideanCover t‖ := by
        rw [← hqt, costaTorusPositionNorm_coe htreg] at hq'position
        exact hq'position
      have hx'position : costaTorusPositionNorm x' =
          ‖costaEuclideanCover z‖ := by
        rw [hx'action, costaTorusPositionNorm_coe
          (costaSaddleScaleRadius_control z hzclosed).1]
      have hxweight : wx = ‖costaEuclideanCover z‖ := by
        change costaArticleSaddleWeight hHM x.val = _
        rw [costaArticleSaddleWeight_eq_position_on_U2 hHM x.val hxU2]
        calc
          costaTorusPositionNorm x.val = costaTorusPositionNorm x' :=
            (costaTorusPositionNorm_action e ⟨x.val, hxU2.1⟩).symm
          _ = ‖costaEuclideanCover z‖ := hx'position
      have hdiff := costaSaddleScaleRadius_position_lipschitz_tight
        t htclosed z hzclosed
      have hdiffSmall : (4 * Real.pi / 3) * dist t z < R / 2 := by
        have hmul := (lt_div_iff₀
          (show 0 < 8 * Real.pi by positivity)).mp htdist
        nlinarith [Real.pi_pos]
      have hdiffSmall' : (4 * Real.pi / 3) * ‖t - z‖ < R / 2 := by
        simpa [dist_eq_norm] using hdiffSmall
      have hpositionDrop : ‖costaEuclideanCover t‖ -
          ‖costaEuclideanCover z‖ < R / 2 := by
        have hright := (abs_le.mp hdiff).2
        linarith [hdiffSmall']
      change wq ≤ 2 * wx
      rw [hxweight]
      have hqUpper : wq ≤ 3 * R := hqBounds.2
      linarith
    · have hxBounds : 2 * R ≤ wx := by
        change 2 * R ≤ costaArticleSaddleWeight hHM x.val
        exact (costaArticleSaddleWeight_bounds_outside_U2 hHM x.val hxU2).1
      change wq ≤ 2 * wx
      linarith [hqBounds.2, hxBounds]

end SteklovLean.Costa
