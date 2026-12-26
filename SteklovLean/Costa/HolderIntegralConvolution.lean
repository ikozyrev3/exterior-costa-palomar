module

public import SteklovLean.Costa.LocalPoissonHessianLimit

@[expose] public section

/-! Holder estimates for genuine shifted kernel integrals in the actual Costa quotient metric. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology NNReal Convolution

section Generic
variable {A F : Type*} [MeasurableSpace A] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def costaShiftKernelIntegral (μ : Measure A) (p : A → CostaParameterTorus) (K : A → F)
    (f : C(CostaParameterTorus, ℝ)) (q : CostaParameterTorus) : F :=
  ∫ a, f (q-p a) • K a ∂μ

lemma costaShiftKernelIntegral_integrable (μ : Measure A) (p : A → CostaParameterTorus)
    (hp : Measurable p) (K : A → F) (hK : Integrable K μ) (f : C(CostaParameterTorus, ℝ))
    (q : CostaParameterTorus) : Integrable (fun a ↦ f (q-p a) • K a) μ := by
  have hs : StronglyMeasurable (fun a ↦ f (q-p a)) :=
    f.continuous.stronglyMeasurable.comp_measurable (measurable_const.sub hp)
  exact hK.bdd_smul ‖f‖ hs.aestronglyMeasurable
    (Eventually.of_forall (fun a ↦ f.norm_coe_le_norm _))


lemma costaShiftKernelIntegral_dist_le (μ : Measure A) (p : A → CostaParameterTorus)
    (hp : Measurable p) (K : A → F) (hK : Integrable K μ) (f : C(CostaParameterTorus, ℝ))
    (α C : ℝ≥0) (hf : HolderWith C α f) (q r : CostaParameterTorus) :
    dist (costaShiftKernelIntegral μ p K f q) (costaShiftKernelIntegral μ p K f r) ≤
      ((∫ a, ‖K a‖ ∂μ) * (C : ℝ)) * dist q r ^ (α : ℝ) := by
  rw [dist_eq_norm]
  unfold costaShiftKernelIntegral
  rw [← integral_sub (costaShiftKernelIntegral_integrable μ p hp K hK f q)
    (costaShiftKernelIntegral_integrable μ p hp K hK f r)]
  rw [mul_assoc, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hK.norm.mul_const ((C : ℝ) * dist q r ^ (α : ℝ)))
  filter_upwards [] with a
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  have hd : |f (q-p a)-f (r-p a)| ≤ (C : ℝ) * dist q r ^ (α : ℝ) := by
    simpa only [dist_eq_norm, Real.norm_eq_abs, sub_sub_sub_cancel_right] using hf.dist_le (q-p a) (r-p a)
  exact (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans_eq (mul_comm _ _)

lemma costaShiftKernelIntegral_holderWith (μ : Measure A) (p : A → CostaParameterTorus)
    (hp : Measurable p) (K : A → F) (hK : Integrable K μ) (f : C(CostaParameterTorus, ℝ))
    (α C : ℝ≥0) (hf : HolderWith C α f) :
    HolderWith (Real.toNNReal (∫ a, ‖K a‖ ∂μ) * C) α (costaShiftKernelIntegral μ p K f) := by
  apply compactHolderWith_of_dist_bound
  intro q r
  simpa only [NNReal.coe_mul, Real.coe_toNNReal _ (integral_nonneg (fun _ ↦ norm_nonneg _))] using
    costaShiftKernelIntegral_dist_le μ p hp K hK f α C hf q r

end Generic
set_option backward.isDefEq.respectTransparency false in
local instance costaHolderConvolutionHessianNormedGroup : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
local instance costaHolderConvolutionHessianNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

def costaTorusCutoffRemainderConvolution (f : C(CostaParameterTorus, ℝ)) :
    CostaParameterTorus → (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) :=
  costaShiftKernelIntegral volume costaTorusProjection costaPlaneLogHessianCutoffRemainder f

lemma costaTorusCutoffRemainderConvolution_holderWith (f : C(CostaParameterTorus, ℝ))
    (α C : ℝ≥0) (hf : HolderWith C α f) :
    HolderWith (Real.toNNReal (∫ z : ℂ, ‖costaPlaneLogHessianCutoffRemainder z‖) * C) α
      (costaTorusCutoffRemainderConvolution f) :=
  costaShiftKernelIntegral_holderWith volume costaTorusProjection
    (QuotientAddGroup.continuous_mk : Continuous costaTorusProjection).measurable _
    costaPlaneLogHessianCutoffRemainder_integrable f α C hf

lemma costaTorusCutoffRemainderConvolution_lift (f : C(CostaParameterTorus, ℝ)) (x : ℂ) :
    costaTorusCutoffRemainderConvolution f (costaTorusProjection x) = costaCutoffRemainderConvolution f x := by
  unfold costaTorusCutoffRemainderConvolution costaShiftKernelIntegral costaCutoffRemainderConvolution
  simp only [costaTorusProjection, QuotientAddGroup.mk_sub]

section Kernel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

lemma costaTorusKernelConvolution_forcing_holderWith (f : C(CostaParameterTorus, ℝ))
    (g : C(CostaParameterTorus, F)) (α C : ℝ≥0) (hf : HolderWith C α f) :
    HolderWith (Real.toNNReal (∫ q, ‖g q‖ ∂costaTorusHaarProbability) * C) α
      (costaTorusKernelConvolution f g) := by
  have he : (costaTorusKernelConvolution f g : CostaParameterTorus → F) =
      costaShiftKernelIntegral costaTorusHaarProbability id g f := by
    funext q
    change (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, costaTorusHaarProbability] g) q = _
    rw [MeasureTheory.convolution_eq_swap]
    rfl
  rw [he]
  exact costaShiftKernelIntegral_holderWith costaTorusHaarProbability id measurable_id g
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) f α C hf

end Kernel


section Descent
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma costaTorus_holder_of_cover (f : CostaParameterTorus → F) (α C : ℝ≥0)
    (hf : HolderWith C α (f ∘ costaTorusProjection)) : HolderWith C α f := by
  apply compactHolderWith_of_dist_bound
  intro q r
  have hc : Continuous (fun ε : ℝ ↦ (C : ℝ) * (‖q-r‖ + ε) ^ (α : ℝ)) :=
    continuous_const.mul ((Real.continuous_rpow_const α.coe_nonneg).comp (continuous_const.add continuous_id))
  have hl : Tendsto (fun ε : ℝ ↦ (C : ℝ) * (‖q-r‖ + ε) ^ (α : ℝ)) (𝓝[>] 0)
      (𝓝 ((C : ℝ) * ‖q-r‖ ^ (α : ℝ))) := by
    simpa only [add_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [dist_eq_norm q r]
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨z, hz, hzn⟩ := QuotientAddGroup.exists_norm_mk_lt (q-r) hε
  have he : costaTorusProjection (z + Quotient.out r) = q := by
    change (z : CostaParameterTorus) + ((Quotient.out r : ℂ) : CostaParameterTorus) = q
    have hr : ((Quotient.out r : ℂ) : CostaParameterTorus) = r := Quotient.out_eq r
    rw [hr, hz]
    abel
  have hh := hf.dist_le (z + Quotient.out r) (Quotient.out r)
  simp only [Function.comp_apply] at hh
  rw [he] at hh
  have hb : dist (f q) (f r) ≤ (C : ℝ) * ‖z‖ ^ (α : ℝ) := by
    simpa only [Function.comp_apply, he, costaTorusProjection, Quotient.out_eq,
      dist_eq_norm, add_sub_cancel_right] using hh
  exact hb.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg z) hzn.le α.coe_nonneg) C.coe_nonneg)

end Descent
def costaIsotropicHessianMap : ℝ →L[ℝ] (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ ℝ).smulRight costaPlaneLogEuclideanForm

lemma costaIsotropicHessianMap_apply (a : ℝ) :
    costaIsotropicHessianMap a = (a / 2) • costaPlaneLogEuclideanForm := by
  simp [costaIsotropicHessianMap, ContinuousLinearMap.smulRight_apply, smul_smul, div_eq_mul_inv, mul_comm]

lemma costaIsotropicHessianPart_holderWith (f : CostaParameterTorus → ℝ)
    (α C : ℝ≥0) (hf : HolderWith C α f) :
    HolderWith (‖costaIsotropicHessianMap‖₊ * C) α
      (fun q ↦ (f q / 2) • costaPlaneLogEuclideanForm) := by
  have h := costaIsotropicHessianMap.lipschitz.holderWith.comp hf
  simpa only [Function.comp_def, costaIsotropicHessianMap_apply, NNReal.coe_one, NNReal.rpow_one, one_mul] using h

end SteklovLean.Costa
