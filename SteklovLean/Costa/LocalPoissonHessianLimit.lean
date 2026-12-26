module

public import SteklovLean.Costa.CutoffHessianRemainderLimit
public import SteklovLean.Costa.UniformLogDensityApproximation

@[expose] public section

/-! Assembly of the actual local Poisson Hessian regularization limit. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter Manifold
open scoped Topology ContDiff NNReal

set_option backward.isDefEq.respectTransparency false in
local instance costaLocalPoissonHessianNormedGroup : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
local instance costaLocalPoissonHessianNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

def costaRegularizedCutoffRemainderConvolution (f : C(CostaParameterTorus, ℝ)) (t : ℝ) (x : ℂ) :
    ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  ∫ z : ℂ, f (costaTorusProjection (x-z)) • costaPlaneRegularizedLogHessianCutoffRemainder t z

def costaCutoffRemainderConvolution (f : C(CostaParameterTorus, ℝ)) (x : ℂ) :
    ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  ∫ z : ℂ, f (costaTorusProjection (x-z)) • costaPlaneLogHessianCutoffRemainder z

lemma costaCutoffRemainderConvolution_integrable (f : C(CostaParameterTorus, ℝ)) (x : ℂ) :
    Integrable (fun z : ℂ ↦ f (costaTorusProjection (x-z)) • costaPlaneLogHessianCutoffRemainder z) volume := by
  have hc : Continuous (fun z : ℂ ↦ f (costaTorusProjection (x-z))) :=
    f.continuous.comp ((QuotientAddGroup.continuous_mk : Continuous costaTorusProjection).comp
      (continuous_const.sub continuous_id))
  exact costaPlaneLogHessianCutoffRemainder_integrable.bdd_smul ‖f‖ hc.aestronglyMeasurable
    (Eventually.of_forall (fun z ↦ f.norm_coe_le_norm _))

lemma costaRegularizedCutoffRemainderConvolution_integrable (f : C(CostaParameterTorus, ℝ))
    (t : ℝ) (ht : 0 < t) (x : ℂ) :
    Integrable (fun z : ℂ ↦ f (costaTorusProjection (x-z)) • costaPlaneRegularizedLogHessianCutoffRemainder t z) volume := by
  have hc : Continuous (fun z : ℂ ↦ f (costaTorusProjection (x-z))) :=
    f.continuous.comp ((QuotientAddGroup.continuous_mk : Continuous costaTorusProjection).comp
      (continuous_const.sub continuous_id))
  exact (costaPlaneRegularizedLogHessianCutoffRemainder_integrable t ht).bdd_smul ‖f‖ hc.aestronglyMeasurable
    (Eventually.of_forall (fun z ↦ f.norm_coe_le_norm _))

lemma costaRegularizedCutoffRemainderConvolution_norm_sub_le (f : C(CostaParameterTorus, ℝ))
    (t : ℝ) (ht : 0 < t) (x : ℂ) :
    ‖costaRegularizedCutoffRemainderConvolution f t x - costaCutoffRemainderConvolution f x‖ ≤
      (∫ z : ℂ, ‖costaPlaneRegularizedLogHessianCutoffRemainder t z - costaPlaneLogHessianCutoffRemainder z‖) * ‖f‖ := by
  unfold costaRegularizedCutoffRemainderConvolution costaCutoffRemainderConvolution
  rw [← integral_sub (costaRegularizedCutoffRemainderConvolution_integrable f t ht x)
    (costaCutoffRemainderConvolution_integrable f x), ← integral_mul_const]
  apply norm_integral_le_of_norm_le
    ((costaPlaneRegularizedLogHessianCutoffRemainder_sub_integrable t ht).norm.mul_const ‖f‖)
  filter_upwards [] with z
  rw [← smul_sub, norm_smul]
  calc
    _ ≤ ‖f‖ * ‖costaPlaneRegularizedLogHessianCutoffRemainder t z - costaPlaneLogHessianCutoffRemainder z‖ :=
      mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)
    _ = _ := mul_comm _ _

lemma costaRegularizedCutoffRemainderConvolution_tendstoUniformly (f : C(CostaParameterTorus, ℝ)) :
    TendstoUniformly (costaRegularizedCutoffRemainderConvolution f) (costaCutoffRemainderConvolution f) (𝓝[>] 0) := by
  have h := costaPlaneRegularizedLogHessianCutoffRemainder_norm_sub_integral_tendsto.mul_const ‖f‖
  simp only [zero_mul] at h
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp h).2 ε hε] with t ht hb
  intro x
  have hh := (costaRegularizedCutoffRemainderConvolution_norm_sub_le f t ht x).trans_lt hb
  simpa only [dist_eq_norm, norm_sub_rev] using hh

def costaLocalLogHessianConvolution (f : C(CostaParameterTorus, ℝ)) (x : ℂ) :
    ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (∫ z in Metric.closedBall (0 : ℂ) 1,
    (costaPlaneLogCutoff z * f (costaTorusProjection (x-z))-f (costaTorusProjection x)) • costaPlaneLogHessian z) +
    (f (costaTorusProjection x) / 2) • costaPlaneLogEuclideanForm + costaCutoffRemainderConvolution f x

lemma costaRegularizedLocalLogConvolution_hessian_decomposition
    (f : C(CostaParameterTorus, ℝ)) (t : ℝ) (ht : 0 < t) (x : ℂ) :
    fderiv ℝ (fderiv ℝ (costaRegularizedLocalLogConvolution f t ht ∘ costaTorusProjection)) x =
      (∫ z : ℂ, (costaPlaneLogCutoff z * f (costaTorusProjection (x-z))) • costaPlaneRegularizedLogTracelessHessian t z) +
      (∫ z : ℂ, (costaPlaneLogCutoff z * f (costaTorusProjection (x-z))) •
        (costaPlaneRegularizedLogHessian t z - costaPlaneRegularizedLogTracelessHessian t z)) +
      costaRegularizedCutoffRemainderConvolution f t x := by
  have hc : Continuous (f ∘ costaTorusProjection) :=
    f.continuous.comp (QuotientAddGroup.continuous_mk : Continuous costaTorusProjection)
  have hP := costaPlaneLogCutoff_traceless_global_integrable (f ∘ costaTorusProjection) hc x t ht
  have hI := costaPlaneLogCutoff_isotropic_integrable (f ∘ costaTorusProjection) hc ‖f‖
    (fun y ↦ by simpa only [Function.comp_apply, ← Real.norm_eq_abs] using f.norm_coe_le_norm (costaTorusProjection y)) x t ht
  have hR := costaRegularizedCutoffRemainderConvolution_integrable f t ht x
  have hsum := hP.add hI
  simp only [Function.comp_apply] at hP hI hsum
  calc
    _ = ∫ z : ℂ, ((costaPlaneLogCutoff z * f (costaTorusProjection (x-z))) •
        costaPlaneRegularizedLogTracelessHessian t z +
        (costaPlaneLogCutoff z * f (costaTorusProjection (x-z))) •
          (costaPlaneRegularizedLogHessian t z - costaPlaneRegularizedLogTracelessHessian t z)) +
        f (costaTorusProjection (x-z)) • costaPlaneRegularizedLogHessianCutoffRemainder t z := by
      rw [costaRegularizedLocalLogConvolution_hessian_plane]
      apply integral_congr_ae
      filter_upwards [] with z
      have hp : costaTorusProjection x-costaTorusProjection z = costaTorusProjection (x-z) := by
        simp only [costaTorusProjection, QuotientAddGroup.mk_sub]
      rw [hp, costaPlaneRegularizedLocalLogPotential_hessian_split t ht]
      ext v w
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    _ = _ := by
      erw [integral_add hsum hR, integral_add hP hI]
      rfl

lemma costaRegularizedLocalLogConvolution_hessian_tendstoUniformly
    (f : C(CostaParameterTorus, ℝ)) (α C : ℝ≥0) (hα : 0 < α) (hf : HolderWith C α f)
    {ι : Type*} {l : Filter ι} (t : ι → ℝ) (ht : ∀ i, 0 < t i) (hlim : Tendsto t l (𝓝[>] 0)) :
    TendstoUniformly (fun i ↦ fderiv ℝ (fderiv ℝ
      (costaRegularizedLocalLogConvolution f (t i) (ht i) ∘ costaTorusProjection)))
      (costaLocalLogHessianConvolution f) l := by
  have hP := costaPlaneLogCutoff_traceless_global_tendstoUniformly (f ∘ costaTorusProjection)
    α C hα (costaTorusHolder_cover f α C hf) ‖f‖ (norm_nonneg _)
    (fun y ↦ by simpa only [Function.comp_apply, ← Real.norm_eq_abs] using f.norm_coe_le_norm (costaTorusProjection y))
  have hI := costaTorusLogCutoff_isotropic_tendstoUniformly f α C hα hf
  have hR := costaRegularizedCutoffRemainderConvolution_tendstoUniformly f
  have h := (hP.add hI).add hR
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hlim.eventually ((Metric.tendstoUniformly_iff.mp h) ε hε)] with i hi
  intro x
  rw [costaRegularizedLocalLogConvolution_hessian_decomposition f (t i) (ht i) x]
  exact hi x

lemma costaLocalLogHessianConvolution_continuous
    (f : C(CostaParameterTorus, ℝ)) (α C : ℝ≥0) (hα : 0 < α) (hf : HolderWith C α f) :
    Continuous (costaLocalLogHessianConvolution f) := by
  have h := costaRegularizedLocalLogConvolution_hessian_tendstoUniformly f α C hα hf
    costaLogRegularizationScale costaLogRegularizationScale_pos costaLogRegularizationScale_tendsto
  apply h.continuous
  apply Eventually.frequently
  exact Eventually.of_forall (fun n ↦
    ((costaRegularizedLocalLogConvolution_cover_C2 f _ (costaLogRegularizationScale_pos n)).fderiv_right
      (m := 1) (by norm_num)).continuous_fderiv (by norm_num))

lemma costaLocalLogGradientConvolution_hasFDerivAt
    (f : C(CostaParameterTorus, ℝ)) (α C : ℝ≥0) (hα : 0 < α) (hf : HolderWith C α f) (x : ℂ) :
    HasFDerivAt (costaLocalLogGradientConvolution f ∘ costaTorusProjection)
      (costaLocalLogHessianConvolution f x) x := by
  apply hasFDerivAt_of_tendstoUniformly
    (costaRegularizedLocalLogConvolution_hessian_tendstoUniformly f α C hα hf
      costaLogRegularizationScale costaLogRegularizationScale_pos costaLogRegularizationScale_tendsto)
  · intro n y
    exact (((costaRegularizedLocalLogConvolution_cover_C2 f _ (costaLogRegularizationScale_pos n)).fderiv_right
      (m := 1) (by norm_num)).differentiable one_ne_zero y).hasFDerivAt
  · intro y
    exact (costaRegularizedLocalLogConvolution_fderiv_tendstoUniformly f costaLogRegularizationScale
      costaLogRegularizationScale_pos costaLogRegularizationScale_tendsto).tendsto_at y

lemma costaLocalLogConvolution_cover_C2
    (f : C(CostaParameterTorus, ℝ)) (α C : ℝ≥0) (hα : 0 < α) (hf : HolderWith C α f) :
    ContDiff ℝ 2 (costaLocalLogConvolution f ∘ costaTorusProjection) := by
  apply contDiff_succ_iff_hasFDerivAt.mpr
  refine ⟨costaLocalLogGradientConvolution f ∘ costaTorusProjection, ?_, costaLocalLogConvolution_hasFDerivAt f⟩
  exact contDiff_one_iff_hasFDerivAt.mpr ⟨costaLocalLogHessianConvolution f,
    costaLocalLogHessianConvolution_continuous f α C hα hf,
    costaLocalLogGradientConvolution_hasFDerivAt f α C hα hf⟩

lemma costaLocalLogConvolution_hessian
    (f : C(CostaParameterTorus, ℝ)) (α C : ℝ≥0) (hα : 0 < α) (hf : HolderWith C α f) (x : ℂ) :
    fderiv ℝ (fderiv ℝ (costaLocalLogConvolution f ∘ costaTorusProjection)) x =
      costaLocalLogHessianConvolution f x := by
  have he : fderiv ℝ (costaLocalLogConvolution f ∘ costaTorusProjection) =
      costaLocalLogGradientConvolution f ∘ costaTorusProjection :=
    funext (fun y ↦ (costaLocalLogConvolution_hasFDerivAt f y).fderiv)
  rw [he]
  exact (costaLocalLogGradientConvolution_hasFDerivAt f α C hα hf x).fderiv


lemma costaRealGreenConvolution_cover_C2
    (f : C(CostaParameterTorus, ℝ)) (α C : ℝ≥0) (hα : 0 < α) (hf : HolderWith C α f) :
    ContDiff ℝ 2 (costaRealGreenConvolution f ∘ costaTorusProjection) := by
  rw [costaRealGreenConvolution_local_regular]
  exact (costaLocalLogConvolution_cover_C2 f α C hα hf).add (costaRegularLogConvolution_cover_C2 f)


lemma costaRealGreenConvolution_hessian_formula
    (f : C(CostaParameterTorus, ℝ)) (α C : ℝ≥0) (hα : 0 < α) (hf : HolderWith C α f) (x : ℂ) :
    fderiv ℝ (fderiv ℝ (costaRealGreenConvolution f ∘ costaTorusProjection)) x =
      costaLocalLogHessianConvolution f x +
        costaTorusKernelConvolution f (costaTorusCoverSecondDerivative costaLogGreenRegularKernel
          (contDiff_costaCompactC2Cover costaLogGreenRegularPart)) (costaTorusProjection x) := by
  have hL := costaLocalLogConvolution_cover_C2 f α C hα hf
  have hR := costaRegularLogConvolution_cover_C2 f
  have he : fderiv ℝ (costaRealGreenConvolution f ∘ costaTorusProjection) =
      (fun y ↦ fderiv ℝ (costaLocalLogConvolution f ∘ costaTorusProjection) y +
        fderiv ℝ (costaRegularLogConvolution f ∘ costaTorusProjection) y) := by
    funext y
    rw [costaRealGreenConvolution_local_regular]
    exact fderiv_fun_add (hL.differentiable (by norm_num) y) (hR.differentiable (by norm_num) y)
  rw [he, fderiv_fun_add
    ((hL.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
    ((hR.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)]
  rw [costaLocalLogConvolution_hessian f α C hα hf x]
  exact congrArg (fun A : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) ↦ costaLocalLogHessianConvolution f x + A)
    (congrFun (costaRegularLogConvolution_hessian f) x)

end SteklovLean.Costa
