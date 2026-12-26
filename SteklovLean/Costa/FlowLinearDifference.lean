module

public import SteklovLean.Costa.FlowHeightCoefficients
public import SteklovLean.Costa.FlowHeightForcing

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1200000

local notation "Hess" => (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)

def costaLinearPrincipal (q : ℝ × ℝ × ℝ) (U : Hess) : ℝ :=
  q.1 * U 1 1 + q.2.1 * (U I 1 + U 1 I) + q.2.2 * U I I

def costaLinearOperator (q : ℂ → ℝ × ℝ × ℝ) (F : ℂ → ℝ) (x : ℂ) (U : Hess) : ℝ :=
  costaLinearPrincipal (q x) U - F x

def costaLinearDifferenceForcing (q : ℂ → ℝ × ℝ × ℝ) (F : ℂ → ℝ) (w : ℂ → ℝ) :=
  costaFrozenQuotient (fun U x => costaLinearOperator q F x U) (fderiv ℝ (fderiv ℝ w))


theorem costaLinearPrincipal_height (K : ℂ × ℝ → Space) (u : ℂ → ℝ)
    (x : ℂ) (U : Hess) :
    costaLinearPrincipal (costaHeightCoefficients K u x) U =
      costaHeightPrincipal (fderiv ℝ K (x,u x)) (fderiv ℝ u x) U := by
  simp only [costaLinearPrincipal,costaHeightCoefficients,costaHeightPrincipal]
  ring

theorem costaLinear_difference_equation (q : ℂ → ℝ × ℝ × ℝ) (F w : ℂ → ℝ)
    (x a : ℂ) (h : ℝ)
    (he : ∀ y ∈ ({x,x+a} : Set ℂ), ContDiffAt ℝ 2 w y ∧
      costaLinearOperator q F y (fderiv ℝ (fderiv ℝ w) y) = 0) :
    let d := h⁻¹ • ((fun y => w (y+a)) - w)
    costaLinearPrincipal (q (x+a)) (fderiv ℝ (fderiv ℝ d) x) =
      costaLinearDifferenceForcing q F w a h x := by
  obtain ⟨hx,hx'⟩ := he x (by simp)
  obtain ⟨hy,hy'⟩ := he (x+a) (by simp)
  intro d
  rw [show fderiv ℝ (fderiv ℝ d) x = _ from
    costaHeight_difference_hessian w x a h hx hy]
  unfold costaLinearDifferenceForcing costaFrozenQuotient costaLinearOperator at *
  simp only [costaLinearPrincipal,smul_apply,sub_apply,smul_eq_mul] at *
  rw [div_eq_mul_inv]
  linear_combination h⁻¹ * (hy' - hx')

def costaLinearSourceQuotient (F : ℂ → ℝ) (a : ℂ) (h : ℝ) (x : ℂ) :=
  (F (x+a) - F x) / h

theorem costaLinearSourceQuotient_bound (F : ℂ → ℝ) (x : ℂ) (α L : ℝ)
    (_hL : 0 ≤ L) (hF : ContDiffAt ℝ 1 F x) (S : Set ℂ) (hS : S ∈ 𝓝 x)
    (hholder : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ F y) (fderiv ℝ F z) ≤ L * dist y z ^ α) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧
      ∀ a : ℂ, ∀ h : ℝ, ‖a‖ ≤ r → ‖a‖ = |h| → h ≠ 0 →
        (∀ y ∈ closedBall x r, ‖costaLinearSourceQuotient F a h y‖ ≤ M) ∧
        ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
          dist (costaLinearSourceQuotient F a h y)
            (costaLinearSourceQuotient F a h z) ≤ L * dist y z ^ α := by
  let M := ‖fderiv ℝ F x‖ + 1
  have hb := (hF.fderiv_right (m := 0) (by norm_num)).continuousAt.norm.eventually
    (gt_mem_nhds (show ‖fderiv ℝ F x‖ < M by dsimp [M]; linarith))
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hS (inter_mem hb (hF.eventually (by norm_num))))
  let r := R/2
  have hmem (y b : ℂ) (hy : y ∈ closedBall x r) (hb : b ∈ closedBall (0:ℂ) r) :
      y+b ∈ closedBall x R := by
    rw [mem_closedBall] at hy hb ⊢
    rw [dist_zero_right] at hb
    apply (dist_triangle _ y _).trans
    rw [dist_eq_norm,add_sub_cancel_left]
    dsimp [r] at *
    linarith
  refine ⟨r,M,by dsimp [r]; positivity,by dsimp [M]; positivity,?_⟩
  intro a h ha hh hn
  have hc := costaFrozenQuotient_bound (fun (_ : Unit) => F) (fun _ => ())
    (closedBall x r) r M L α (by dsimp [r]; positivity)
    (by intro y hy b hb
        have hd : ContDiffAt ℝ 1 F (y+b) := (hsub (hmem y b hy hb)).2.2
        exact hd.differentiableAt one_ne_zero)
    (by intro y hy b hb; exact le_of_lt (hsub (hmem y b hy hb)).2.1)
    (by intro y hy z hz b hb
        have hd := hholder (y+b) (hsub (hmem y b hy hb)).1 (z+b) (hsub (hmem z b hz hb)).1
        rw [dist_add_right,dist_eq_norm] at hd
        exact hd)
    a h ha hh hn
  constructor
  · intro y hy
    have h := hc.1 y hy
    simpa [costaFrozenQuotient,costaLinearSourceQuotient,norm_div,abs_sub_comm] using h
  · intro y hy z hz
    have hbound := hc.2 y hy z hz
    have he (w : ℂ) : costaFrozenQuotient (fun (_ : Unit) => F) (fun _ => ()) a h w =
        -costaLinearSourceQuotient F a h w := by unfold costaFrozenQuotient costaLinearSourceQuotient; ring
    rw [he,he,dist_neg_neg] at hbound
    exact hbound


end SteklovLean.Costa
