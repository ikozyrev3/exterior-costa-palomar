module

public import SteklovLean.Costa.LatticePeriodizationHessian

@[expose] public section

/-! Genuine cutoff Hessian remainders and their regularization limits. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false in
local instance costaRemainderHessianNormedGroup : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
local instance costaRemainderHessianNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

def costaSymmetricRealTensor (a b : ℂ →L[ℝ] ℝ) : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  a.smulRight b + (a.smulRight b).flip

lemma costaSymmetricRealTensor_apply (a b : ℂ →L[ℝ] ℝ) (v w : ℂ) :
    costaSymmetricRealTensor a b v w = a v * b w + a w * b v := by
  simp [costaSymmetricRealTensor]

lemma costaSymmetricRealTensor_sub_right (a b c : ℂ →L[ℝ] ℝ) :
    costaSymmetricRealTensor a b - costaSymmetricRealTensor a c = costaSymmetricRealTensor a (b-c) := by
  ext v w
  simp [costaSymmetricRealTensor_apply]
  ring

lemma costaSymmetricRealTensor_norm_le (a b : ℂ →L[ℝ] ℝ) :
    ‖costaSymmetricRealTensor a b‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  calc
    _ ≤ ‖a.smulRight b‖ + ‖(a.smulRight b).flip‖ := norm_add_le _ _
    _ = _ := by rw [ContinuousLinearMap.opNorm_flip, ContinuousLinearMap.norm_smulRight_apply]; ring

section Weight
variable {F : Type*} [NormedAddCommGroup F]

lemma costaPlaneRegularizedLogGradient_weighted_norm_sub_integrable
    (a : ℂ → F) (ha : Continuous a) (hac : HasCompactSupport a) (t : ℝ) (ht : 0 < t) :
    Integrable (fun z : ℂ ↦ ‖a z‖ * ‖costaPlaneRegularizedLogGradient t z - costaPlaneLogGradient z‖) volume := by
  have hg := (costaPlaneRegularizedLogGradient_continuous t ht).locallyIntegrable.sub
    costaPlaneLogGradient_locallyIntegrable
  have hn : LocallyIntegrable (fun z : ℂ ↦ ‖costaPlaneRegularizedLogGradient t z - costaPlaneLogGradient z‖) volume := by
    rw [← locallyIntegrableOn_univ]
    exact (hg.locallyIntegrableOn Set.univ).norm
  exact hn.integrable_smul_left_of_hasCompactSupport ha.norm hac.norm

lemma costaPlaneRegularizedLogGradient_weighted_norm_sub_tendsto
    (a : ℂ → F) (ha : Continuous a) (hac : HasCompactSupport a) :
    Tendsto (fun t : ℝ ↦ ∫ z : ℂ,
      ‖a z‖ * ‖costaPlaneRegularizedLogGradient t z - costaPlaneLogGradient z‖) (𝓝[>] 0) (𝓝 0) := by
  have hb := costaPlane_inverse_norm_locallyIntegrable.integrable_smul_left_of_hasCompactSupport ha.norm hac.norm
  have hne : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by simp [ae_iff, measure_singleton]
  have hlim : Tendsto (fun t : ℝ ↦ ∫ z : ℂ,
      ‖a z‖ * ‖costaPlaneRegularizedLogGradient t z - costaPlaneLogGradient z‖)
      (𝓝[>] 0) (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z : ℂ ↦ (2 * (2 * Real.pi)⁻¹) * (‖a z‖ * ‖z‖⁻¹))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (ha.norm.aestronglyMeasurable.mul
        (((costaPlaneRegularizedLogGradient_continuous t ht).aestronglyMeasurable.sub
          costaPlaneLogGradient_stronglyMeasurable.aestronglyMeasurable).norm))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [hne] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hg : ‖costaPlaneRegularizedLogGradient t z - costaPlaneLogGradient z‖ ≤
          2 * (2 * Real.pi)⁻¹ * ‖z‖⁻¹ := by
        have h := norm_sub_le (costaPlaneRegularizedLogGradient t z) (costaPlaneLogGradient z)
        have h₁ := costaPlaneRegularizedLogGradient_norm_le t ht hz
        have h₂ := costaPlaneLogGradient_norm_le hz
        linarith
      calc
        _ ≤ ‖a z‖ * (2 * (2 * Real.pi)⁻¹ * ‖z‖⁻¹) := mul_le_mul_of_nonneg_left hg (norm_nonneg _)
        _ = _ := by ring
    · simpa only [smul_eq_mul] using hb.const_mul (2 * (2 * Real.pi)⁻¹)
    · filter_upwards [hne] with z hz
      simpa only [sub_self, norm_zero, mul_zero] using
        (((costaPlaneRegularizedLogGradient_tendsto hz).sub_const (costaPlaneLogGradient z)).norm).const_mul ‖a z‖
  simpa only [integral_zero] using hlim

end Weight

def costaPlaneLogHessianCutoffRemainder (z : ℂ) : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  costaPlaneLogPotential z • fderiv ℝ (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ)) z +
    costaSymmetricRealTensor (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) z) (costaPlaneLogGradient z)

def costaPlaneRegularizedLogHessianCutoffRemainder (t : ℝ) (z : ℂ) : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  costaPlaneRegularizedLogPotential t z • fderiv ℝ (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ)) z +
    costaSymmetricRealTensor (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) z) (costaPlaneRegularizedLogGradient t z)

lemma costaPlaneRegularizedLogHessianCutoffRemainder_sub (t : ℝ) (z : ℂ) :
    costaPlaneRegularizedLogHessianCutoffRemainder t z - costaPlaneLogHessianCutoffRemainder z =
      (costaPlaneRegularizedLogPotential t z - costaPlaneLogPotential z) •
        fderiv ℝ (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ)) z +
        costaSymmetricRealTensor (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) z)
          (costaPlaneRegularizedLogGradient t z - costaPlaneLogGradient z) := by
  unfold costaPlaneRegularizedLogHessianCutoffRemainder costaPlaneLogHessianCutoffRemainder
  rw [← costaSymmetricRealTensor_sub_right, sub_smul]
  abel

lemma costaPlaneRegularizedLocalLogPotential_hessian_split (t : ℝ) (ht : 0 < t) (z : ℂ) :
    fderiv ℝ (fderiv ℝ (costaPlaneRegularizedLocalLogPotential t)) z =
      costaPlaneLogCutoff z • costaPlaneRegularizedLogHessian t z +
        costaPlaneRegularizedLogHessianCutoffRemainder t z := by
  ext v w
  rw [costaPlaneRegularizedLocalLogPotential_hessian_product t ht]
  simp [costaPlaneRegularizedLogHessianCutoffRemainder, costaSymmetricRealTensor_apply]
  ring

lemma costaSymmetricRealTensor_continuous :
    Continuous (fun p : (ℂ →L[ℝ] ℝ) × (ℂ →L[ℝ] ℝ) ↦ costaSymmetricRealTensor p.1 p.2) := by
  have hc : Continuous (fun p : (ℂ →L[ℝ] ℝ) × (ℂ →L[ℝ] ℝ) ↦ p.1.smulRight p.2) :=
    ((ContinuousLinearMap.smulRightL ℝ ℂ (ℂ →L[ℝ] ℝ)).continuous.comp continuous_fst).clm_apply continuous_snd
  exact hc.add ((ContinuousLinearMap.flipₗᵢ ℝ ℂ ℂ ℝ).continuous.comp hc)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
lemma costaSymmetricRealTensor_integrable (a b : ℂ → (ℂ →L[ℝ] ℝ))
    (ha : Continuous a) (hac : HasCompactSupport a) (hb : LocallyIntegrable b volume)
    (hbs : StronglyMeasurable b) : Integrable (fun z ↦ costaSymmetricRealTensor (a z) (b z)) volume := by
  have hn : LocallyIntegrable (fun z ↦ ‖b z‖) volume := by
    rw [← locallyIntegrableOn_univ]
    exact (hb.locallyIntegrableOn Set.univ).norm
  have hi : Integrable (fun z : ℂ ↦ ‖a z‖ * ‖b z‖) volume :=
    hn.integrable_smul_left_of_hasCompactSupport ha.norm hac.norm
  have hpair : StronglyMeasurable (fun z : ℂ ↦ (a z, b z)) := ha.stronglyMeasurable.prodMk hbs
  have hs : StronglyMeasurable (fun z ↦ costaSymmetricRealTensor (a z) (b z)) :=
    costaSymmetricRealTensor_continuous.comp_stronglyMeasurable hpair
  apply (hi.const_mul 2).mono' hs.aestronglyMeasurable
  filter_upwards [] with z
  simpa only [smul_eq_mul, mul_assoc] using costaSymmetricRealTensor_norm_le (a z) (b z)

lemma costaPlaneLogHessianCutoffRemainder_integrable :
    Integrable costaPlaneLogHessianCutoffRemainder volume := by
  have hχ := costaPlaneLogCutoff.contDiff (n := (⊤ : ℕ∞))
  have hA : Continuous (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ)) := hχ.continuous_fderiv (by simp)
  have hB : Continuous (fderiv ℝ (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ))) :=
    (hχ.fderiv_right (m := 2) (by simp)).continuous_fderiv (by norm_num)
  have hi := costaPlaneLogPotential_locallyIntegrable.integrable_smul_right_of_hasCompactSupport hB
    ((costaPlaneLogCutoff.hasCompactSupport.fderiv ℝ).fderiv ℝ)
  have hj := costaSymmetricRealTensor_integrable _ _ hA (costaPlaneLogCutoff.hasCompactSupport.fderiv ℝ)
    costaPlaneLogGradient_locallyIntegrable costaPlaneLogGradient_stronglyMeasurable
  exact hi.add hj

lemma costaPlaneRegularizedLogHessianCutoffRemainder_sub_integrable (t : ℝ) (ht : 0 < t) :
    Integrable (fun z ↦ costaPlaneRegularizedLogHessianCutoffRemainder t z - costaPlaneLogHessianCutoffRemainder z) volume := by
  have hχ := costaPlaneLogCutoff.contDiff (n := (⊤ : ℕ∞))
  have hA : Continuous (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ)) := hχ.continuous_fderiv (by simp)
  have hB : Continuous (fderiv ℝ (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ))) :=
    (hχ.fderiv_right (m := 2) (by simp)).continuous_fderiv (by norm_num)
  have hi := ((costaPlaneRegularizedLogPotential_contDiff t ht).continuous.locallyIntegrable.sub
    costaPlaneLogPotential_locallyIntegrable).integrable_smul_right_of_hasCompactSupport hB
      ((costaPlaneLogCutoff.hasCompactSupport.fderiv ℝ).fderiv ℝ)
  have hj := costaSymmetricRealTensor_integrable _ _ hA (costaPlaneLogCutoff.hasCompactSupport.fderiv ℝ)
    ((costaPlaneRegularizedLogGradient_continuous t ht).locallyIntegrable.sub costaPlaneLogGradient_locallyIntegrable)
    ((costaPlaneRegularizedLogGradient_continuous t ht).stronglyMeasurable.sub costaPlaneLogGradient_stronglyMeasurable)
  have he : (fun z ↦ costaPlaneRegularizedLogHessianCutoffRemainder t z - costaPlaneLogHessianCutoffRemainder z) =
      (fun z ↦ (costaPlaneRegularizedLogPotential t z - costaPlaneLogPotential z) •
        fderiv ℝ (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ)) z +
          costaSymmetricRealTensor (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) z)
            (costaPlaneRegularizedLogGradient t z - costaPlaneLogGradient z)) :=
    funext (costaPlaneRegularizedLogHessianCutoffRemainder_sub t)
  rw [he]
  exact hi.add hj

lemma costaPlaneRegularizedLogHessianCutoffRemainder_norm_sub_integral_le (t : ℝ) (ht : 0 < t) :
    (∫ z : ℂ, ‖costaPlaneRegularizedLogHessianCutoffRemainder t z - costaPlaneLogHessianCutoffRemainder z‖) ≤
      (∫ z : ℂ, ‖(costaPlaneRegularizedLogPotential t z - costaPlaneLogPotential z) •
        fderiv ℝ (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ)) z‖) +
        2 * ∫ z : ℂ, ‖fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) z‖ *
          ‖costaPlaneRegularizedLogGradient t z - costaPlaneLogGradient z‖ := by
  have hχ := costaPlaneLogCutoff.contDiff (n := (⊤ : ℕ∞))
  have hA : Continuous (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ)) := hχ.continuous_fderiv (by simp)
  have hB : Continuous (fderiv ℝ (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ))) :=
    (hχ.fderiv_right (m := 2) (by simp)).continuous_fderiv (by norm_num)
  have hi := ((costaPlaneRegularizedLogPotential_contDiff t ht).continuous.locallyIntegrable.sub
    costaPlaneLogPotential_locallyIntegrable).integrable_smul_right_of_hasCompactSupport hB
      ((costaPlaneLogCutoff.hasCompactSupport.fderiv ℝ).fderiv ℝ)
  have hj := costaPlaneRegularizedLogGradient_weighted_norm_sub_integrable _ hA
    (costaPlaneLogCutoff.hasCompactSupport.fderiv ℝ) t ht
  change Integrable (fun z ↦ (costaPlaneRegularizedLogPotential t z - costaPlaneLogPotential z) •
    fderiv ℝ (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ)) z) volume at hi
  rw [← integral_const_mul, ← integral_add hi.norm (hj.const_mul 2)]
  apply integral_mono_ae (costaPlaneRegularizedLogHessianCutoffRemainder_sub_integrable t ht).norm
    (hi.norm.add (hj.const_mul 2))
  filter_upwards [] with z
  change ‖costaPlaneRegularizedLogHessianCutoffRemainder t z - costaPlaneLogHessianCutoffRemainder z‖ ≤ _
  rw [costaPlaneRegularizedLogHessianCutoffRemainder_sub]
  have hc := costaSymmetricRealTensor_norm_le
    (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) z) (costaPlaneRegularizedLogGradient t z - costaPlaneLogGradient z)
  apply (norm_add_le _ _).trans
  exact add_le_add (le_refl _) (by simpa only [mul_assoc] using hc)

lemma costaPlaneRegularizedLogHessianCutoffRemainder_norm_sub_integral_tendsto :
    Tendsto (fun t : ℝ ↦ ∫ z : ℂ,
      ‖costaPlaneRegularizedLogHessianCutoffRemainder t z - costaPlaneLogHessianCutoffRemainder z‖)
      (𝓝[>] 0) (𝓝 0) := by
  have hχ := costaPlaneLogCutoff.contDiff (n := (⊤ : ℕ∞))
  have hA : Continuous (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ)) := hχ.continuous_fderiv (by simp)
  have hB : Continuous (fderiv ℝ (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ))) :=
    (hχ.fderiv_right (m := 2) (by simp)).continuous_fderiv (by norm_num)
  have h₁ := costaPlaneRegularizedLogPotential_weighted_norm_sub_integral_tendsto _ hB
    ((costaPlaneLogCutoff.hasCompactSupport.fderiv ℝ).fderiv ℝ)
  have h₂ := (costaPlaneRegularizedLogGradient_weighted_norm_sub_tendsto _ hA
    (costaPlaneLogCutoff.hasCompactSupport.fderiv ℝ)).const_mul 2
  apply squeeze_zero' (Eventually.of_forall (fun t ↦ integral_nonneg (fun _ ↦ norm_nonneg _)))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact costaPlaneRegularizedLogHessianCutoffRemainder_norm_sub_integral_le t ht
  · simpa only [mul_zero, zero_add] using h₁.add h₂

lemma costaPlaneRegularizedLogHessianCutoffRemainder_integrable (t : ℝ) (ht : 0 < t) :
    Integrable (costaPlaneRegularizedLogHessianCutoffRemainder t) volume := by
  have h := (costaPlaneRegularizedLogHessianCutoffRemainder_sub_integrable t ht).add
    costaPlaneLogHessianCutoffRemainder_integrable
  convert! h using 1
  funext z
  exact (sub_add_cancel _ _).symm

end SteklovLean.Costa
