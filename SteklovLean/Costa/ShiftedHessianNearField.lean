module

public import SteklovLean.Costa.HolderHessianNearField

@[expose] public section

/-! Genuine translated compensated near-field integrals on arbitrary measurable subdomains. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology ContDiff NNReal

set_option backward.isDefEq.respectTransparency false in
local instance costaShiftedNearHessianNormedGroup : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
local instance costaShiftedNearHessianNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

section Translation
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma costaPlane_setIntegral_sub_right (g : ℂ → F) (s : Set ℂ) (hs : MeasurableSet s) (h : ℂ) :
    (∫ z in (fun z : ℂ ↦ z-h) ⁻¹' s, g (z-h)) = ∫ z in s, g z := by
  have hpre : MeasurableSet ((fun z : ℂ ↦ z-h) ⁻¹' s) :=
    hs.preimage (continuous_id.sub continuous_const).measurable
  rw [← integral_indicator hpre, ← integral_indicator hs]
  have he : ((fun z : ℂ ↦ z-h) ⁻¹' s).indicator (fun z ↦ g (z-h)) =
      (fun z ↦ s.indicator g (z-h)) := by
    funext z
    by_cases hz : z-h ∈ s
    · have hzp : z ∈ (fun z : ℂ ↦ z-h) ⁻¹' s := hz
      rw [Set.indicator_of_mem hzp, Set.indicator_of_mem hz]
    · have hzp : z ∉ (fun z : ℂ ↦ z-h) ⁻¹' s := hz
      rw [Set.indicator_of_notMem hzp, Set.indicator_of_notMem hz]
  rw [he]
  exact integral_sub_right_eq_self (s.indicator g) h

end Translation

lemma costaPlaneLogCompensatedHessian_subset_integral_bound
    (f : ℂ → ℝ) (α C : ℝ≥0) (hα : 0 < α) (hf : HolderWith C α f) (x : ℂ)
    (s : Set ℂ) (R : ℝ) (hR : 0 < R) (hsub : s ⊆ Metric.ball (0 : ℂ) R) :
    ‖∫ z in s, costaPlaneLogCompensatedHessian f x z‖ ≤ (3 * (C : ℝ) / (α : ℝ)) * R ^ (α : ℝ) := by
  have ha : 0 < (α : ℝ) := by exact_mod_cast hα
  have hg : IntegrableOn (fun z : ℂ ↦ (3 * (2 * Real.pi)⁻¹ * (C : ℝ)) * ‖z‖ ^ ((α : ℝ)-2))
      (Metric.ball (0 : ℂ) R) volume :=
    (costaPlane_ball_rpow_integrable α R ha).const_mul (3 * (2 * Real.pi)⁻¹ * (C : ℝ))
  have hb : ∀ᵐ z : ℂ ∂volume.restrict s, ‖costaPlaneLogCompensatedHessian f x z‖ ≤
      (3 * (2 * Real.pi)⁻¹ * (C : ℝ)) * ‖z‖ ^ ((α : ℝ)-2) := by
    have hne : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_of_ae hne] with z hz
    exact costaPlaneLogCompensatedHessian_norm_bound f α C hf x hz
  calc
    _ ≤ ∫ z in s, (3 * (2 * Real.pi)⁻¹ * (C : ℝ)) * ‖z‖ ^ ((α : ℝ)-2) :=
      norm_integral_le_of_norm_le (hg.mono_set hsub) hb
    _ ≤ ∫ z in Metric.ball (0 : ℂ) R, (3 * (2 * Real.pi)⁻¹ * (C : ℝ)) * ‖z‖ ^ ((α : ℝ)-2) := by
      apply setIntegral_mono_set hg
      · exact Eventually.of_forall (fun z ↦ by positivity)
      · exact Eventually.of_forall (fun z hz ↦ hsub hz)
    _ = _ := by
      rw [integral_const_mul, costaPlane_integral_ball_rpow α R ha hR]
      field_simp

def costaPlaneLogShiftedCompensatedHessian (f : ℂ → ℝ) (x h z : ℂ) : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (f (x-z)-f (x-h)) • costaPlaneLogHessian (z-h)

lemma costaPlaneLogShiftedCompensatedHessian_eq (f : ℂ → ℝ) (x h z : ℂ) :
    costaPlaneLogShiftedCompensatedHessian f x h z = costaPlaneLogCompensatedHessian f (x-h) (z-h) := by
  simp only [costaPlaneLogShiftedCompensatedHessian, costaPlaneLogCompensatedHessian, sub_sub_sub_cancel_right]

lemma costaPlane_shifted_set_subset_ball (s : Set ℂ) (h : ℂ) (R : ℝ)
    (hsub : s ⊆ Metric.ball (0 : ℂ) R) :
    (fun z : ℂ ↦ z+h) ⁻¹' s ⊆ Metric.ball (0 : ℂ) (R+‖h‖) := by
  intro z hz
  have hs := hsub hz
  have hn : ‖z+h‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hs
  have ht : ‖z‖ ≤ ‖z+h‖ + ‖h‖ := by simpa only [add_sub_cancel_right] using norm_sub_le (z+h) h
  simp only [Metric.mem_ball, dist_zero_right]
  linarith

lemma costaPlaneLogShiftedCompensatedHessian_set_integral (f : ℂ → ℝ) (x h : ℂ)
    (s : Set ℂ) (hs : MeasurableSet s) :
    (∫ z in s, costaPlaneLogShiftedCompensatedHessian f x h z) =
      ∫ z in (fun z : ℂ ↦ z+h) ⁻¹' s, costaPlaneLogCompensatedHessian f (x-h) z := by
  have he : (fun z : ℂ ↦ z-h) ⁻¹' ((fun z : ℂ ↦ z+h) ⁻¹' s) = s := by
    ext z
    simp only [Set.mem_preimage, sub_add_cancel]
  have hI := costaPlane_setIntegral_sub_right (costaPlaneLogCompensatedHessian f (x-h))
    ((fun z : ℂ ↦ z+h) ⁻¹' s) (hs.preimage (continuous_id.add continuous_const).measurable) h
  rw [he] at hI
  simpa only [costaPlaneLogShiftedCompensatedHessian_eq] using hI


lemma costaPlaneLogShiftedCompensatedHessian_integral_bound
    (f : ℂ → ℝ) (α C : ℝ≥0) (hα : 0 < α) (hf : HolderWith C α f) (x h : ℂ)
    (s : Set ℂ) (hs : MeasurableSet s) (R : ℝ) (hR : 0 < R) (hsub : s ⊆ Metric.ball (0 : ℂ) R) :
    ‖∫ z in s, costaPlaneLogShiftedCompensatedHessian f x h z‖ ≤
      (3 * (C : ℝ) / (α : ℝ)) * (R+‖h‖) ^ (α : ℝ) := by
  rw [costaPlaneLogShiftedCompensatedHessian_set_integral f x h s hs]
  exact costaPlaneLogCompensatedHessian_subset_integral_bound f α C hα hf (x-h) _ (R+‖h‖)
    (by positivity) (costaPlane_shifted_set_subset_ball s h R hsub)

lemma costaPlaneLogShiftedCompensatedHessian_scale_bound
    (f : ℂ → ℝ) (α C : ℝ≥0) (hα : 0 < α) (hf : HolderWith C α f) (x h : ℂ) (hh : h ≠ 0)
    (s : Set ℂ) (hs : MeasurableSet s) (hsub : s ⊆ Metric.ball (0 : ℂ) (2*‖h‖)) :
    ‖∫ z in s, costaPlaneLogShiftedCompensatedHessian f x h z‖ ≤
      ((3 * (C : ℝ) / (α : ℝ)) * (3 : ℝ) ^ (α : ℝ)) * ‖h‖ ^ (α : ℝ) := by
  have hp : 0 < ‖h‖ := norm_pos_iff.mpr hh
  calc
    _ ≤ (3 * (C : ℝ) / (α : ℝ)) * (2*‖h‖+‖h‖) ^ (α : ℝ) :=
      costaPlaneLogShiftedCompensatedHessian_integral_bound f α C hα hf x h s hs (2*‖h‖) (by positivity) hsub
    _ = _ := by
      rw [show 2*‖h‖+‖h‖ = 3*‖h‖ by ring, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (norm_nonneg h)]
      ring

lemma costaPlaneLogCompensatedHessian_scale_subset_bound
    (f : ℂ → ℝ) (α C : ℝ≥0) (hα : 0 < α) (hf : HolderWith C α f) (x h : ℂ) (hh : h ≠ 0)
    (s : Set ℂ) (hsub : s ⊆ Metric.ball (0 : ℂ) (2*‖h‖)) :
    ‖∫ z in s, costaPlaneLogCompensatedHessian f x z‖ ≤
      ((3 * (C : ℝ) / (α : ℝ)) * (2 : ℝ) ^ (α : ℝ)) * ‖h‖ ^ (α : ℝ) := by
  have hp : 0 < ‖h‖ := norm_pos_iff.mpr hh
  calc
    _ ≤ (3 * (C : ℝ) / (α : ℝ)) * (2*‖h‖) ^ (α : ℝ) :=
      costaPlaneLogCompensatedHessian_subset_integral_bound f α C hα hf x s (2*‖h‖) (by positivity) hsub
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg h)]; ring

lemma costaPlaneLogHessian_two_near_fields_bound
    (f : ℂ → ℝ) (α C : ℝ≥0) (hα : 0 < α) (hf : HolderWith C α f) (x h : ℂ) (hh : h ≠ 0)
    (s t : Set ℂ) (ht : MeasurableSet t)
    (hsball : s ⊆ Metric.ball (0 : ℂ) (2*‖h‖)) (htball : t ⊆ Metric.ball (0 : ℂ) (2*‖h‖)) :
    ‖(∫ z in s, costaPlaneLogCompensatedHessian f x z) -
      ∫ z in t, costaPlaneLogShiftedCompensatedHessian f x h z‖ ≤
        (3 * (C : ℝ) / (α : ℝ)) * ((2 : ℝ) ^ (α : ℝ) + (3 : ℝ) ^ (α : ℝ)) * ‖h‖ ^ (α : ℝ) := by
  calc
    _ ≤ ‖∫ z in s, costaPlaneLogCompensatedHessian f x z‖ +
        ‖∫ z in t, costaPlaneLogShiftedCompensatedHessian f x h z‖ := norm_sub_le _ _
    _ ≤ ((3 * (C : ℝ) / (α : ℝ)) * (2 : ℝ) ^ (α : ℝ)) * ‖h‖ ^ (α : ℝ) +
        ((3 * (C : ℝ) / (α : ℝ)) * (3 : ℝ) ^ (α : ℝ)) * ‖h‖ ^ (α : ℝ) :=
      add_le_add (costaPlaneLogCompensatedHessian_scale_subset_bound f α C hα hf x h hh s hsball)
        (costaPlaneLogShiftedCompensatedHessian_scale_bound f α C hα hf x h hh t ht htball)
    _ = _ := by ring

lemma costaPlaneLogHessian_two_near_fields_holder_bound
    (f : ℂ → ℝ) (α C : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (hf : HolderWith C α f) (x h : ℂ) (hh : h ≠ 0)
    (s t : Set ℂ) (ht : MeasurableSet t)
    (hsball : s ⊆ Metric.ball (0 : ℂ) (2*‖h‖)) (htball : t ⊆ Metric.ball (0 : ℂ) (2*‖h‖)) :
    ‖(∫ z in s, costaPlaneLogCompensatedHessian f x z) -
      ∫ z in t, costaPlaneLogShiftedCompensatedHessian f x h z‖ ≤
        (15 * (C : ℝ) / (α : ℝ)) * ‖h‖ ^ (α : ℝ) := by
  have ha : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
  have h2 : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha
  have h3 : (3 : ℝ) ^ (α : ℝ) ≤ 3 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) ha
  apply (costaPlaneLogHessian_two_near_fields_bound f α C hα hf x h hh s t ht hsball htball).trans
  have hcoeff : 0 ≤ 3 * (C : ℝ) / (α : ℝ) := by positivity
  have hp := Real.rpow_nonneg (norm_nonneg h) (α : ℝ)
  have hsum := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hcoeff
  have hmul := mul_le_mul_of_nonneg_right hsum hp
  convert! hmul using 1 <;> ring

def costaPlaneTruncatedLogHessian (R : ℝ) : ℂ → (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) :=
  (Metric.ball (0 : ℂ) R).indicator costaPlaneLogHessian


lemma costaPlaneTruncatedHessian_near_integral (f : ℂ → ℝ) (x : ℂ) (R r : ℝ) :
    (∫ z in Metric.ball (0 : ℂ) r, (f (x-z)-f x) • costaPlaneTruncatedLogHessian R z) =
      ∫ z in Metric.ball (0 : ℂ) r ∩ Metric.ball 0 R, costaPlaneLogCompensatedHessian f x z := by
  have he : (fun z : ℂ ↦ (f (x-z)-f x) • costaPlaneTruncatedLogHessian R z) =
      (Metric.ball (0 : ℂ) R).indicator (costaPlaneLogCompensatedHessian f x) := by
    funext z
    by_cases hz : z ∈ Metric.ball (0 : ℂ) R
    · simp only [costaPlaneTruncatedLogHessian, Set.indicator_of_mem hz, costaPlaneLogCompensatedHessian]
    · simp only [costaPlaneTruncatedLogHessian, Set.indicator_of_notMem hz, smul_zero]
  rw [he, setIntegral_indicator measurableSet_ball]

lemma costaPlaneTruncatedHessian_shifted_near_integral (f : ℂ → ℝ) (x h : ℂ) (R r : ℝ) :
    (∫ z in Metric.ball (0 : ℂ) r, (f (x-z)-f (x-h)) • costaPlaneTruncatedLogHessian R (z-h)) =
      ∫ z in Metric.ball (0 : ℂ) r ∩ ((fun z : ℂ ↦ z-h) ⁻¹' Metric.ball 0 R),
        costaPlaneLogShiftedCompensatedHessian f x h z := by
  have he : (fun z : ℂ ↦ (f (x-z)-f (x-h)) • costaPlaneTruncatedLogHessian R (z-h)) =
      ((fun z : ℂ ↦ z-h) ⁻¹' Metric.ball (0 : ℂ) R).indicator
        (costaPlaneLogShiftedCompensatedHessian f x h) := by
    funext z
    by_cases hz : z-h ∈ Metric.ball (0 : ℂ) R
    · have hzp : z ∈ (fun z : ℂ ↦ z-h) ⁻¹' Metric.ball (0 : ℂ) R := hz
      simp only [costaPlaneTruncatedLogHessian, Set.indicator_of_mem hz, Set.indicator_of_mem hzp,
        costaPlaneLogShiftedCompensatedHessian]
    · have hzp : z ∉ (fun z : ℂ ↦ z-h) ⁻¹' Metric.ball (0 : ℂ) R := hz
      simp only [costaPlaneTruncatedLogHessian, Set.indicator_of_notMem hz, Set.indicator_of_notMem hzp, smul_zero]
  have hm : MeasurableSet ((fun z : ℂ ↦ z-h) ⁻¹' Metric.ball (0 : ℂ) R) :=
    measurableSet_ball.preimage (continuous_id.sub continuous_const).measurable
  rw [he, setIntegral_indicator hm]

lemma costaPlaneTruncatedHessian_two_near_fields_bound
    (f : ℂ → ℝ) (α C : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (hf : HolderWith C α f)
    (x h : ℂ) (hh : h ≠ 0) (R : ℝ) :
    ‖(∫ z in Metric.ball (0 : ℂ) (2*‖h‖), (f (x-z)-f x) • costaPlaneTruncatedLogHessian R z) -
      ∫ z in Metric.ball (0 : ℂ) (2*‖h‖), (f (x-z)-f (x-h)) • costaPlaneTruncatedLogHessian R (z-h)‖ ≤
        (15 * (C : ℝ) / (α : ℝ)) * ‖h‖ ^ (α : ℝ) := by
  rw [costaPlaneTruncatedHessian_near_integral, costaPlaneTruncatedHessian_shifted_near_integral]
  exact costaPlaneLogHessian_two_near_fields_holder_bound f α C hα hα1 hf x h hh _ _
    (measurableSet_ball.inter (measurableSet_ball.preimage (continuous_id.sub continuous_const).measurable))
    Set.inter_subset_left Set.inter_subset_left

lemma costaPlaneTruncatedHessian_compensated_eq (f : ℂ → ℝ) (x : ℂ) (R : ℝ) :
    (fun z : ℂ ↦ (f (x-z)-f x) • costaPlaneTruncatedLogHessian R z) =
      (Metric.ball (0 : ℂ) R).indicator (costaPlaneLogCompensatedHessian f x) := by
  funext z
  by_cases hz : z ∈ Metric.ball (0 : ℂ) R
  · simp only [costaPlaneTruncatedLogHessian, Set.indicator_of_mem hz, costaPlaneLogCompensatedHessian]
  · simp only [costaPlaneTruncatedLogHessian, Set.indicator_of_notMem hz, smul_zero]

lemma costaPlaneTruncatedHessian_compensated_integrable (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα : 0 < α) (hf : HolderWith C α f) (x : ℂ) (R : ℝ) :
    Integrable (fun z : ℂ ↦ (f (x-z)-f x) • costaPlaneTruncatedLogHessian R z) volume := by
  rw [costaPlaneTruncatedHessian_compensated_eq]
  exact (integrable_indicator_iff measurableSet_ball).mpr
    (costaPlaneLogCompensatedHessian_integrableOn_ball f α C hα hf x R)

lemma costaPlaneTruncatedHessian_compensated_integral (f : ℂ → ℝ) (x : ℂ) (R : ℝ) :
    (∫ z : ℂ, (f (x-z)-f x) • costaPlaneTruncatedLogHessian R z) =
      costaPlaneLogHessianNearField f x R := by
  rw [costaPlaneTruncatedHessian_compensated_eq, integral_indicator measurableSet_ball]
  rfl

lemma costaPlaneTruncatedHessian_shifted_compensated_integrable (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα : 0 < α) (hf : HolderWith C α f) (x h : ℂ) (R : ℝ) :
    Integrable (fun z : ℂ ↦ (f (x-z)-f (x-h)) • costaPlaneTruncatedLogHessian R (z-h)) volume := by
  have he : (fun z : ℂ ↦ (f (x-z)-f (x-h)) • costaPlaneTruncatedLogHessian R (z-h)) =
      (fun w : ℂ ↦ (f ((x-h)-w)-f (x-h)) • costaPlaneTruncatedLogHessian R w) ∘ (fun z : ℂ ↦ z-h) := by
    funext z
    simp only [Function.comp_apply, sub_sub_sub_cancel_right]
  rw [he]
  exact ((measurePreserving_sub_right (volume : Measure ℂ) h).integrable_comp_emb
    (Homeomorph.subRight h).measurableEmbedding).mpr
      (costaPlaneTruncatedHessian_compensated_integrable f α C hα hf (x-h) R)

lemma costaPlaneTruncatedHessian_shifted_compensated_integral (f : ℂ → ℝ) (x h : ℂ) (R : ℝ) :
    (∫ z : ℂ, (f (x-z)-f (x-h)) • costaPlaneTruncatedLogHessian R (z-h)) =
      costaPlaneLogHessianNearField f (x-h) R := by
  have he : (fun z : ℂ ↦ (f (x-z)-f (x-h)) • costaPlaneTruncatedLogHessian R (z-h)) =
      (fun w : ℂ ↦ (f ((x-h)-w)-f (x-h)) • costaPlaneTruncatedLogHessian R w) ∘ (fun z : ℂ ↦ z-h) := by
    funext z
    simp only [Function.comp_apply, sub_sub_sub_cancel_right]
  rw [he]
  exact (integral_sub_right_eq_self
    (fun w : ℂ ↦ (f ((x-h)-w)-f (x-h)) • costaPlaneTruncatedLogHessian R w) h).trans
      (costaPlaneTruncatedHessian_compensated_integral f (x-h) R)

def costaPlaneTruncatedHessianFarDifference (f : ℂ → ℝ) (x h : ℂ) (R : ℝ) (z : ℂ) :
    ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (f (x-z)-f x) • (costaPlaneTruncatedLogHessian R z-costaPlaneTruncatedLogHessian R (z-h)) +
    (f (x-h)-f x) • costaPlaneTruncatedLogHessian R (z-h)

lemma costaPlaneTruncatedHessian_difference_eq (f : ℂ → ℝ) (x h : ℂ) (R : ℝ) :
    (fun z : ℂ ↦ (f (x-z)-f x) • costaPlaneTruncatedLogHessian R z -
      (f (x-z)-f (x-h)) • costaPlaneTruncatedLogHessian R (z-h)) =
        costaPlaneTruncatedHessianFarDifference f x h R := by
  funext z
  unfold costaPlaneTruncatedHessianFarDifference
  simp only [smul_sub, sub_smul]
  abel


lemma costaPlaneLogHessianNearField_difference_split (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα : 0 < α) (hf : HolderWith C α f) (x h : ℂ) (R r : ℝ) :
    costaPlaneLogHessianNearField f x R - costaPlaneLogHessianNearField f (x-h) R =
      ((∫ z in Metric.ball (0 : ℂ) r, (f (x-z)-f x) • costaPlaneTruncatedLogHessian R z) -
        ∫ z in Metric.ball (0 : ℂ) r, (f (x-z)-f (x-h)) • costaPlaneTruncatedLogHessian R (z-h)) +
      ∫ z in (Metric.ball (0 : ℂ) r)ᶜ, costaPlaneTruncatedHessianFarDifference f x h R z := by
  have hi := costaPlaneTruncatedHessian_compensated_integrable f α C hα hf x R
  have hj := costaPlaneTruncatedHessian_shifted_compensated_integrable f α C hα hf x h R
  have hs := (integral_add_compl (s := Metric.ball (0 : ℂ) r) measurableSet_ball (hi.sub hj)).symm
  simp only [Pi.sub_apply] at hs
  rw [integral_sub hi hj, costaPlaneTruncatedHessian_compensated_integral,
    costaPlaneTruncatedHessian_shifted_compensated_integral] at hs
  rw [integral_sub hi.integrableOn hj.integrableOn] at hs
  have hfar := congrArg (fun g : ℂ → (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) ↦
    ∫ z in (Metric.ball (0 : ℂ) r)ᶜ, g z) (costaPlaneTruncatedHessian_difference_eq f x h R)
  rw [hfar] at hs
  exact hs

lemma costaPlaneLogHessianNearField_difference_near_bound (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα : 0 < α) (hα1 : α ≤ 1) (hf : HolderWith C α f) (x h : ℂ) (hh : h ≠ 0) (R : ℝ) :
    ‖costaPlaneLogHessianNearField f x R - costaPlaneLogHessianNearField f (x-h) R‖ ≤
      (15 * (C : ℝ) / (α : ℝ)) * ‖h‖ ^ (α : ℝ) +
        ‖∫ z in (Metric.ball (0 : ℂ) (2*‖h‖))ᶜ, costaPlaneTruncatedHessianFarDifference f x h R z‖ := by
  rw [costaPlaneLogHessianNearField_difference_split f α C hα hf x h R (2*‖h‖)]
  exact (norm_add_le _ _).trans (add_le_add
    (costaPlaneTruncatedHessian_two_near_fields_bound f α C hα hα1 hf x h hh R) (le_refl _))

end SteklovLean.Costa
