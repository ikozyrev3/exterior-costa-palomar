module

public import SteklovLean.Costa.PlaneScaledGreen

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory InnerProductSpace Laplacian Filter Set Metric
open scoped Topology ContDiff
set_option maxHeartbeats 1200000

local notation "G" => costaPlaneLocalizedLogPotential
local notation "R" => costaPlaneLogResidual
local notation "M" => ContinuousLinearMap.mul ℝ ℝ

lemma residual_swap {g ψ : ℂ → ℝ} (hgm : Measurable g) (hg : Integrable g)
    (hc : HasCompactSupport ψ) (hf : Continuous ψ) (b : ℝ) :
    Integrable (fun x => g x * ∫ y : ℂ, R y * ψ (x - b • y)) ∧
    (∫ x : ℂ, g x * ∫ y : ℂ, R y * ψ (x - b • y)) =
      ∫ x : ℂ, ψ x * ∫ y : ℂ, R y * g (x + b • y) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  let F := fun x y : ℂ => g x * R y * ψ (x - b • y)
  have hi : Integrable (Function.uncurry F) (volume.prod volume) :=
    (hg.mul_prod costaPlaneLogResidual_integrable).mul_bdd
      (hf.comp (continuous_fst.sub ((continuous_const (y := b)).smul continuous_snd))).aestronglyMeasurable
      (ae_of_all _ fun w => hC _)
  have he (x : ℂ) : g x * (∫ y : ℂ, R y * ψ (x - b • y)) = ∫ y : ℂ, F x y := by
    simp only [F,mul_assoc,integral_const_mul]
  simp_rw [he]
  refine ⟨hi.integral_prod_left,(integral_integral_swap hi).trans ?_⟩
  let H := fun y x : ℂ => R y * g (x + b • y) * ψ x
  have hm : AEStronglyMeasurable (fun w : ℂ × ℂ => g (w.2 + b • w.1))
      (volume.prod volume) := by
    exact (hgm.comp (show Continuous (fun w : ℂ × ℂ => w.2 + b • w.1) by fun_prop).measurable).aestronglyMeasurable
  have hj : Integrable (Function.uncurry H) (volume.prod volume) := by
    apply (integrable_prod_iff ((costaPlaneLogResidual_integrable.aestronglyMeasurable.comp_fst.mul
      hm).mul hf.aestronglyMeasurable.comp_snd)).mpr
    refine ⟨ae_of_all _ fun y => ((hg.comp_add_right (b • y)).const_mul (R y)).mul_bdd
      hf.aestronglyMeasurable (ae_of_all _ hC),?_⟩
    refine (hi.norm.integral_prod_right).congr (ae_of_all _ fun y => ?_)
    change (∫ x : ℂ, ‖F x y‖) = ∫ x : ℂ, ‖H y x‖
    rw [← integral_add_right_eq_self (fun x => ‖F x y‖) (b • y)]
    simp [H,F,mul_comm]
  refine Eq.trans ?_ ((integral_integral_swap hj).trans ?_)
  · apply integral_congr_ae
    filter_upwards with y
    rw [← integral_add_right_eq_self (fun x => F x y) (b • y)]
    simp [F,H,mul_comm]
  · simp only [H,integral_mul_const]
    simp only [mul_comm]

theorem costaArticle_disk_weyl (v : ℂ → ℝ) (b : ℝ) (hb : 0 < b)
    (hv : IntegrableOn v (closedBall 0 b))
    (he : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 b →
      (∫ z in closedBall (0 : ℂ) b, v z * Δ ψ z) = 0) :
    ∃ w : ℂ → ℝ, ContDiff ℝ ∞ w ∧ ∀ᵐ z : ℂ ∂volume, z ∈ ball 0 (b/2) → v z = w z := by
  let V := (closedBall (0 : ℂ) b).indicator v
  have hi := hv.integrable_indicator isClosed_closedBall.measurableSet
  let g := hi.aestronglyMeasurable.mk V
  have hg : V =ᵐ[volume] g := hi.aestronglyMeasurable.ae_eq_mk
  have hgm : Measurable g := hi.aestronglyMeasurable.measurable_mk
  have hgi : Integrable g := hi.congr hg
  let w := fun x : ℂ => ∫ y : ℂ, R y * g (x + b • y)
  have hw : ContDiff ℝ ∞ w := by
    let u := fun x : ℂ => g ((-b) • x)
    have hu : Integrable u := hgi.comp_smul (neg_ne_zero.mpr hb.ne')
    have hr := costaPlaneLogResidual_hasCompactSupport.contDiff_convolution_left M
      costaPlaneLogResidual_contDiff hu.locallyIntegrable
    have h := hr.comp (show ContDiff ℝ ∞ (fun x : ℂ => (-b)⁻¹ • x) by fun_prop)
    convert h using 1
    funext x
    apply integral_congr_ae
    filter_upwards with y
    change R y * g (x + b • y) = R y * g ((-b) • ((-b)⁻¹ • x - y))
    rw [smul_sub,smul_inv_smul₀ (neg_ne_zero.mpr hb.ne'),neg_smul,sub_neg_eq_add]
  have ha : ∀ᵐ z : ℂ ∂volume, z ∈ ball 0 (b/2) → (g + w) z = 0 := by
    apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hgi.locallyIntegrable.add hw.continuous.locallyIntegrable).locallyIntegrableOn _)
    intro ψ hψ hc ht
    let k := fun y : ℂ => G (b⁻¹ • y)
    let f := convolution k ψ M volume
    have hk : Integrable k := costaPlaneLocalizedLogPotential_integrable.comp_smul (inv_ne_zero hb.ne')
    have hf : ContDiff ℝ ∞ f := hc.contDiff_convolution_right M hk.locallyIntegrable hψ
    have hsub : tsupport f ⊆ closedBall 0 (3*b/4) := by
      apply closure_minimal _ isClosed_closedBall
      intro x hx
      by_contra h
      apply hx
      have hl : 3*b/4 < ‖x‖ := by simpa [mem_closedBall] using h
      have hz (y : ℂ) : k y * ψ (x-y) = 0 := by
        by_cases hy : x-y ∈ tsupport ψ
        · have hy' : ‖x-y‖ < b/2 := by simpa [mem_ball] using ht hy
          have hh := norm_add_le (x-y) y
          rw [sub_add_cancel] at hh
          apply mul_eq_zero_of_left
          apply costaPlaneLocalizedLogPotential_zero_outside
          rw [norm_smul,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ hb]
          linarith
        · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hy)
      change (∫ y : ℂ, k y * ψ (x-y)) = 0
      simp only [hz,integral_zero]
    have h0 := he f hf (hsub.trans (closedBall_subset_ball (by linarith)))
    have h1 : (∫ x : ℂ, g x * Δ f x) = 0 := by
      rw [← h0,← integral_indicator isClosed_closedBall.measurableSet]
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [← hx]
      exact (indicator_mul_left _ _ _).symm
    have hswap := residual_swap hgm hgi hc hψ.continuous b
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hψ.continuous
    have hψg := hgi.mul_bdd hψ.continuous.aestronglyMeasurable (ae_of_all _ hC)
    have hψw : Integrable (fun x => ψ x * w x) := by
      exact (hψ.continuous.mul hw.continuous).integrable_of_hasCompactSupport hc.mul_right
    simp only [f,k,costaPlane_scaled_green hc hψ b hb,mul_add] at h1
    rw [integral_add hψg hswap.1,hswap.2] at h1
    simp only [smul_eq_mul,Pi.add_apply,mul_add]
    rw [integral_add _ hψw]
    · simpa only [w,mul_comm] using h1
    · simpa only [mul_comm] using hψg
  refine ⟨-w,hw.neg,?_⟩
  filter_upwards [ha,hg] with x hx heq
  intro ht
  have hm : x ∈ closedBall (0 : ℂ) b := ball_subset_closedBall (ball_subset_ball (by linarith : b/2 ≤ b) ht)
  have h := hx ht
  rw [Pi.add_apply,← heq,show V x = v x from indicator_of_mem hm _] at h
  exact eq_neg_of_add_eq_zero_left h

open scoped NNReal


end SteklovLean.Costa
