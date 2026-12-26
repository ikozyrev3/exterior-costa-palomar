module

public import SteklovLean.Costa.FlowLinearDifference

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 1500000

local notation "Hess" => (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
local instance localInstance_39573787_1 : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_39573787_2 : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance localInstance_39573787_3 : NormedAddCommGroup Hess := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_39573787_4 : NormedSpace ℝ Hess := ContinuousLinearMap.toNormedSpace


theorem costaLinearPrincipal_smooth :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × Hess => costaLinearPrincipal p.1 p.2) := by
  unfold costaLinearPrincipal
  fun_prop

def costaLinearCoefficientQuotient (q : ℂ → ℝ × ℝ × ℝ) (w : ℂ → ℝ) :=
  costaFrozenQuotient (fun U x => costaLinearPrincipal (q x) U) (fderiv ℝ (fderiv ℝ w))

theorem costaLinearDifferenceForcing_decompose (q : ℂ → ℝ × ℝ × ℝ)
    (F w : ℂ → ℝ) (a : ℂ) (h : ℝ) (x : ℂ) :
    costaLinearDifferenceForcing q F w a h x =
      costaLinearCoefficientQuotient q w a h x + costaLinearSourceQuotient F a h x := by
  unfold costaLinearDifferenceForcing costaLinearCoefficientQuotient
    costaLinearSourceQuotient costaFrozenQuotient costaLinearOperator
  ring

theorem costaLinearCoefficientQuotient_bound (q : ℂ → ℝ × ℝ × ℝ) (w : ℂ → ℝ) (x : ℂ)
    (hq : ContDiffAt ℝ 2 q x) (hw : ContDiffAt ℝ 2 w x)
    (α L : ℝ) (hα : α ≤ 1) (_hL : 0 ≤ L) (S : Set ℂ) (hS : S ∈ 𝓝 x)
    (hU : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ (fderiv ℝ w) y) (fderiv ℝ (fderiv ℝ w) z) ≤ L * dist y z ^ α) :
    ∃ r M C : ℝ, 0 < r ∧ 0 < M ∧ 0 ≤ C ∧
      ∀ a : ℂ, ∀ h : ℝ, ‖a‖ ≤ r → ‖a‖ = |h| → h ≠ 0 →
        (∀ y ∈ closedBall x r, ‖costaLinearCoefficientQuotient q w a h y‖ ≤ M) ∧
        ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
          dist (costaLinearCoefficientQuotient q w a h y)
            (costaLinearCoefficientQuotient q w a h z) ≤ C * dist y z ^ α := by
  let U := fderiv ℝ (fderiv ℝ w)
  let P := fun y => (q y,fderiv ℝ q y)
  have hp : ContDiffAt ℝ 1 P x :=
    (hq.of_le (by norm_num)).prodMk (hq.fderiv_right (m := 1) (by norm_num))
  obtain ⟨B,T,hT,hB⟩ := hp.exists_lipschitzOnWith
  let S' := S ∩ T ∩ ball x (1/2)
  have hS' : S' ∈ 𝓝 x := inter_mem (inter_mem hS hT) (ball_mem_nhds _ (by norm_num))
  let C := max (B:ℝ) L
  have hP (y) (hy : y ∈ S') (z) (hz : z ∈ S') : dist (P y) (P z) ≤ C * dist y z ^ α := by
    by_cases h : y = z
    · subst z
      rw [dist_self]
      exact mul_nonneg (le_max_of_le_left B.coe_nonneg) (by positivity)
    have hd : dist y z ≤ 1 := by
      linarith [dist_triangle_right y z x,mem_ball.mp hy.2,mem_ball.mp hz.2]
    exact (hB.dist_le_mul _ hy.1.2 _ hz.1.2).trans
      (mul_le_mul (le_max_left _ _) (by simpa using
        Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr h) hd hα)
        dist_nonneg (le_max_of_le_left B.coe_nonneg))
  have hj : ∀ y ∈ S', ∀ z ∈ S', ∀ b : ℂ, y+b ∈ S' → z+b ∈ S' →
      dist ((q (y+b),U y),fderiv ℝ q (y+b)) ((q (z+b),U z),fderiv ℝ q (z+b)) ≤
        C * dist y z ^ α := by
    intro y hy z hz b hyb hzb
    have hP' := hP (y+b) hyb (z+b) hzb
    rw [dist_add_right] at hP'
    have hU' : dist (U y) (U z) ≤ C * dist y z ^ α := (hU y hy.1.1 z hz.1.1).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
    rw [Prod.dist_eq,Prod.dist_eq]
    have hP'' : dist (q (y+b)) (q (z+b)) ≤ C * dist y z ^ α := by
      exact (le_max_left _ _).trans hP'
    have hD : dist (fderiv ℝ q (y+b)) (fderiv ℝ q (z+b)) ≤ C * dist y z ^ α := by
      exact (le_max_right _ _).trans hP'
    exact max_le (max_le hP'' hU') hD
  have hg : ContDiffAt ℝ 2 (fun p : (ℝ × ℝ × ℝ) × Hess =>
      costaLinearPrincipal p.1 p.2) (q x,U x) := costaLinearPrincipal_smooth.contDiffAt.of_le (by simp)
  have hc := costaFrozen_local_estimate (fun p : (ℝ × ℝ × ℝ) × Hess => costaLinearPrincipal p.1 p.2)
    q U x hg (hq.of_le (by norm_num))
    ((hw.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
    α C S' hj hS'
  simpa [costaLinearCoefficientQuotient] using hc


end SteklovLean.Costa
