module

public import SteklovLean.Costa.LocalizedLogGradientLimit
public import SteklovLean.Costa.WeightedHessianRegularizationError

@[expose] public section

/-! Cutoff compensated Hessian limits without any radiality assumption on the cutoff. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology ContDiff NNReal

set_option backward.isDefEq.respectTransparency false in
local instance costaCutoffLimitHessianNormedGroup : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
local instance costaCutoffLimitHessianNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

lemma costaPlaneLogCutoff_sub_one_bound (α : ℝ) (hα : 0 < α) (z : ℂ) :
    |costaPlaneLogCutoff z - 1| ≤ ((1 / 8 : ℝ) ^ α)⁻¹ * ‖z‖ ^ α := by
  by_cases hz : ‖z‖ < 1 / 8
  · have hχ : costaPlaneLogCutoff z = 1 := costaPlaneLogCutoff.one_of_mem_closedBall (by
      simpa only [Metric.mem_closedBall, dist_zero_right, costaPlaneLogCutoff] using hz.le)
    rw [hχ, sub_self, abs_zero]
    positivity
  · have hr : 1 / 8 ≤ ‖z‖ := le_of_not_gt hz
    have hp : 0 < (1 / 8 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
    have hpow : (1 / 8 : ℝ) ^ α ≤ ‖z‖ ^ α := Real.rpow_le_rpow (by norm_num) hr hα.le
    have hχ : |costaPlaneLogCutoff z - 1| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr costaPlaneLogCutoff.le_one)]
      linarith [costaPlaneLogCutoff.nonneg (x := z)]
    apply hχ.trans
    have h := (one_le_div hp).mpr hpow
    simpa only [div_eq_mul_inv, mul_comm] using h

lemma costaPlaneLogCutoff_holder_compensation_bound (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα : 0 < α) (hf : HolderWith C α f) (M : ℝ) (hM : 0 ≤ M)
    (hMf : ∀ x, |f x| ≤ M) (x z : ℂ) :
    |costaPlaneLogCutoff z * f (x-z) - f x| ≤
      ((C : ℝ) + ((1 / 8 : ℝ) ^ (α : ℝ))⁻¹ * M) * ‖z‖ ^ (α : ℝ) := by
  have ha : 0 < (α : ℝ) := by exact_mod_cast hα
  have hd : |f (x-z)-f x| ≤ (C : ℝ) * ‖z‖ ^ (α : ℝ) := by
    simpa only [dist_eq_norm, Real.norm_eq_abs, sub_sub_cancel_left, norm_neg] using hf.dist_le (x-z) x
  have he : costaPlaneLogCutoff z * f (x-z) - f x =
      costaPlaneLogCutoff z * (f (x-z)-f x) + (costaPlaneLogCutoff z-1) * f x := by ring
  rw [he]
  calc
    _ ≤ |costaPlaneLogCutoff z| * |f (x-z)-f x| + |costaPlaneLogCutoff z-1| * |f x| := by
      simpa only [abs_mul] using abs_add_le (costaPlaneLogCutoff z * (f (x-z)-f x))
        ((costaPlaneLogCutoff z-1) * f x)
    _ ≤ 1 * ((C : ℝ) * ‖z‖ ^ (α : ℝ)) +
        (((1 / 8 : ℝ) ^ (α : ℝ))⁻¹ * ‖z‖ ^ (α : ℝ)) * M := by
      apply add_le_add
      · exact mul_le_mul (by simpa only [← Real.norm_eq_abs] using costaPlaneLogCutoff_norm_le_one z)
          hd (abs_nonneg _) (by norm_num)
      · exact mul_le_mul (costaPlaneLogCutoff_sub_one_bound α ha z) (hMf x)
          (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma costaPlaneGrowthCompensatedHessian_integrable (a : ℂ → ℝ) (ha : Continuous a)
    (α D R : ℝ) (hα : 0 < α) (hD : 0 ≤ D) (hbound : ∀ z, |a z| ≤ D * ‖z‖ ^ α) :
    IntegrableOn (fun z : ℂ ↦ a z • costaPlaneLogHessian z) (Metric.closedBall (0 : ℂ) R) volume := by
  apply ((costaPlane_closedBall_rpow_integrable α R hα).const_mul (D * (3 * (2 * Real.pi)⁻¹))).mono'
    (ha.aestronglyMeasurable.smul costaPlaneLogHessian_stronglyMeasurable.aestronglyMeasurable)
  have hne : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_of_ae hne] with z hz
  change ‖a z • costaPlaneLogHessian z‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  calc
    _ ≤ (D * ‖z‖ ^ α) * (3 * (2 * Real.pi)⁻¹ * (‖z‖ ^ 2)⁻¹) :=
      mul_le_mul (hbound z) (costaPlaneLogHessian_norm_le hz) (norm_nonneg _) (by positivity)
    _ = _ := by rw [Real.rpow_sub hp, Real.rpow_two]; ring

lemma costaPlaneGrowthCompensatedHessian_norm_sub_le (a : ℂ → ℝ) (ha : Continuous a)
    (α D R : ℝ) (hα : 0 < α) (hD : 0 ≤ D) (hbound : ∀ z, |a z| ≤ D * ‖z‖ ^ α)
    (t : ℝ) (ht : 0 < t) :
    ‖(∫ z in Metric.closedBall (0 : ℂ) R, a z • costaPlaneRegularizedLogTracelessHessian t z) -
      ∫ z in Metric.closedBall (0 : ℂ) R, a z • costaPlaneLogHessian z‖ ≤
        D * costaPlaneWeightedHessianError α t R := by
  have hi : IntegrableOn (fun z : ℂ ↦ a z • costaPlaneRegularizedLogTracelessHessian t z)
      (Metric.closedBall (0 : ℂ) R) :=
    (ha.smul (costaPlaneRegularizedLogTracelessHessian_continuous t ht)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)
  have hj := costaPlaneGrowthCompensatedHessian_integrable a ha α D R hα hD hbound
  rw [← integral_sub hi hj]
  unfold costaPlaneWeightedHessianError
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le
    ((costaPlaneWeightedHessianErrorIntegrand_integrable α t R hα ht).const_mul D)
  filter_upwards [] with z
  change ‖a z • costaPlaneRegularizedLogTracelessHessian t z - a z • costaPlaneLogHessian z‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ (D * ‖z‖ ^ α) * ‖costaPlaneRegularizedLogTracelessHessian t z - costaPlaneLogHessian z‖ :=
      mul_le_mul_of_nonneg_right (hbound z) (norm_nonneg _)
    _ = _ := by unfold costaPlaneWeightedHessianErrorIntegrand; ring

lemma costaPlaneGrowthCompensatedHessian_tendstoUniformly {X : Type*} (a : X → ℂ → ℝ)
    (ha : ∀ x, Continuous (a x)) (α D R : ℝ) (hα : 0 < α) (hD : 0 ≤ D)
    (hbound : ∀ x z, |a x z| ≤ D * ‖z‖ ^ α) :
    TendstoUniformly (fun t : ℝ ↦ fun x : X ↦ ∫ z in Metric.closedBall (0 : ℂ) R,
      a x z • costaPlaneRegularizedLogTracelessHessian t z)
      (fun x : X ↦ ∫ z in Metric.closedBall (0 : ℂ) R, a x z • costaPlaneLogHessian z) (𝓝[>] 0) := by
  have h := (costaPlaneWeightedHessianError_tendsto α R hα).const_mul D
  simp only [mul_zero] at h
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp h).2 ε hε] with t ht hb
  intro x
  have hh := (costaPlaneGrowthCompensatedHessian_norm_sub_le (a x) (ha x) α D R hα hD
    (hbound x) t ht).trans_lt hb
  simpa only [dist_eq_norm, norm_sub_rev] using hh

lemma costaPlaneLogCutoff_compensatedHessian_tendstoUniformly
    (f : ℂ → ℝ) (α C : ℝ≥0) (hα : 0 < α) (hf : HolderWith C α f)
    (M : ℝ) (hM : 0 ≤ M) (hMf : ∀ x, |f x| ≤ M) (R : ℝ) :
    TendstoUniformly (fun t : ℝ ↦ fun x : ℂ ↦ ∫ z in Metric.closedBall (0 : ℂ) R,
      (costaPlaneLogCutoff z * f (x-z)-f x) • costaPlaneRegularizedLogTracelessHessian t z)
      (fun x : ℂ ↦ ∫ z in Metric.closedBall (0 : ℂ) R,
        (costaPlaneLogCutoff z * f (x-z)-f x) • costaPlaneLogHessian z) (𝓝[>] 0) := by
  apply costaPlaneGrowthCompensatedHessian_tendstoUniformly
    (D := (C : ℝ) + ((1 / 8 : ℝ) ^ (α : ℝ))⁻¹ * M)
  · intro x
    exact (((costaPlaneLogCutoff.contDiff (n := 2)).continuous.mul
      ((hf.continuous hα).comp (continuous_const.sub continuous_id))).sub continuous_const)
  · exact_mod_cast hα
  · positivity
  · exact costaPlaneLogCutoff_holder_compensation_bound f α C hα hf M hM hMf

lemma costaPlaneLogCutoff_traceless_integral_eq_compensated (f : ℂ → ℝ)
    (hf : Continuous f) (x : ℂ) (t : ℝ) (ht : 0 < t) (R : ℝ) :
    (∫ z in Metric.closedBall (0 : ℂ) R,
      (costaPlaneLogCutoff z * f (x-z)) • costaPlaneRegularizedLogTracelessHessian t z) =
      ∫ z in Metric.closedBall (0 : ℂ) R,
        (costaPlaneLogCutoff z * f (x-z)-f x) • costaPlaneRegularizedLogTracelessHessian t z := by
  have hχ : Continuous (fun y : ℂ ↦ costaPlaneLogCutoff (x-y) * f y) :=
    (((costaPlaneLogCutoff.contDiff (n := 2)).continuous.comp
      (continuous_const.sub continuous_id)).mul hf)
  have h := costaPlaneRegularizedLogTracelessHessian_integral_eq_compensated
    (fun y : ℂ ↦ costaPlaneLogCutoff (x-y) * f y) hχ x t ht R
  have h0 : costaPlaneLogCutoff (0 : ℂ) = 1 := costaPlaneLogCutoff.one_of_mem_closedBall (by
    simp only [Metric.mem_closedBall, dist_self]
    exact costaPlaneLogCutoff.rIn_pos.le)
  simpa only [sub_sub_cancel, sub_self, h0, one_mul] using h

lemma costaPlaneLogCutoff_traceless_integral_tendstoUniformly
    (f : ℂ → ℝ) (α C : ℝ≥0) (hα : 0 < α) (hf : HolderWith C α f)
    (M : ℝ) (hM : 0 ≤ M) (hMf : ∀ x, |f x| ≤ M) (R : ℝ) :
    TendstoUniformly (fun t : ℝ ↦ fun x : ℂ ↦ ∫ z in Metric.closedBall (0 : ℂ) R,
      (costaPlaneLogCutoff z * f (x-z)) • costaPlaneRegularizedLogTracelessHessian t z)
      (fun x : ℂ ↦ ∫ z in Metric.closedBall (0 : ℂ) R,
        (costaPlaneLogCutoff z * f (x-z)-f x) • costaPlaneLogHessian z) (𝓝[>] 0) := by
  have h := costaPlaneLogCutoff_compensatedHessian_tendstoUniformly f α C hα hf M hM hMf R
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, (Metric.tendstoUniformly_iff.mp h) ε hε] with t ht hb
  intro x
  rw [costaPlaneLogCutoff_traceless_integral_eq_compensated f (hf.continuous hα) x t ht R]
  exact hb x


lemma costaPlaneLogCutoff_traceless_global_integrable (f : ℂ → ℝ) (hf : Continuous f)
    (x : ℂ) (t : ℝ) (ht : 0 < t) :
    Integrable (fun z : ℂ ↦ (costaPlaneLogCutoff z * f (x-z)) •
      costaPlaneRegularizedLogTracelessHessian t z) volume := by
  have hc : Continuous (fun z : ℂ ↦ costaPlaneLogCutoff z * f (x-z)) :=
    (costaPlaneLogCutoff.contDiff (n := 2)).continuous.mul
      (hf.comp (continuous_const.sub continuous_id))
  have hs : HasCompactSupport (fun z : ℂ ↦ costaPlaneLogCutoff z * f (x-z)) :=
    costaPlaneLogCutoff.hasCompactSupport.mul_right
  exact (hc.smul (costaPlaneRegularizedLogTracelessHessian_continuous t ht)).integrable_of_hasCompactSupport hs.smul_right

lemma costaPlaneLogCutoff_traceless_global_integral_eq_disk (f : ℂ → ℝ) (x : ℂ) (t : ℝ) :
    (∫ z : ℂ, (costaPlaneLogCutoff z * f (x-z)) • costaPlaneRegularizedLogTracelessHessian t z) =
      ∫ z in Metric.closedBall (0 : ℂ) 1,
        (costaPlaneLogCutoff z * f (x-z)) • costaPlaneRegularizedLogTracelessHessian t z := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hn : 1 < ‖z‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hz
  have hχ : costaPlaneLogCutoff z = 0 := costaPlaneLogCutoff.zero_of_le_dist (by
    simp only [dist_zero_right]
    change 1 / 4 ≤ ‖z‖
    linarith)
  simp [hχ]

lemma costaPlaneLogCutoff_traceless_global_tendstoUniformly
    (f : ℂ → ℝ) (α C : ℝ≥0) (hα : 0 < α) (hf : HolderWith C α f)
    (M : ℝ) (hM : 0 ≤ M) (hMf : ∀ x, |f x| ≤ M) :
    TendstoUniformly (fun t : ℝ ↦ fun x : ℂ ↦ ∫ z : ℂ,
      (costaPlaneLogCutoff z * f (x-z)) • costaPlaneRegularizedLogTracelessHessian t z)
      (fun x : ℂ ↦ ∫ z in Metric.closedBall (0 : ℂ) 1,
        (costaPlaneLogCutoff z * f (x-z)-f x) • costaPlaneLogHessian z) (𝓝[>] 0) := by
  have h := costaPlaneLogCutoff_traceless_integral_tendstoUniformly f α C hα hf M hM hMf 1
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformly_iff.mp h) ε hε] with t ht
  intro x
  rw [costaPlaneLogCutoff_traceless_global_integral_eq_disk]
  exact ht x

end SteklovLean.Costa
