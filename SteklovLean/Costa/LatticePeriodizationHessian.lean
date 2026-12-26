module

public import SteklovLean.Costa.LatticePeriodizationDerivative
public import SteklovLean.Costa.PlaneLogHessianCutoff
public import SteklovLean.Costa.PlaneLogHessianUnrestrictedTests
public import SteklovLean.Costa.RegularizedLogHessian

@[expose] public section

/-! Genuine second derivative periodization and regularized convolution Hessians. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology ContDiff Convolution

set_option backward.isDefEq.respectTransparency false in
local instance costaPeriodizedHessianNormedGroup : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
local instance costaPeriodizedHessianNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

lemma costaLatticePeriodization_mixed_fderiv (f : ℂ → ℝ) (hfc : HasCompactSupport f)
    (hf : ContDiff ℝ 2 f) (z v w : ℂ) :
    fderiv ℝ (fun y ↦ fderiv ℝ (costaLatticePeriodization f) y w) z v =
      costaLatticePeriodization (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v) z := by
  have he : (fun y ↦ fderiv ℝ (costaLatticePeriodization f) y w) =
      costaLatticePeriodization (fun y ↦ fderiv ℝ f y w) :=
    funext (fun y ↦ costaLatticePeriodization_fderiv_apply f hfc (hf.differentiable (by norm_num)) y w)
  rw [he]
  apply costaLatticePeriodization_fderiv_apply _ (hfc.fderiv_apply ℝ w)
  exact ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero

lemma costaLatticePeriodization_hessian_apply (f : ℂ → ℝ) (hfc : HasCompactSupport f)
    (hf : ContDiff ℝ ∞ f) (z v w : ℂ) :
    fderiv ℝ (fderiv ℝ (costaLatticePeriodization f)) z v w =
      costaLatticePeriodization (fun y ↦ fderiv ℝ (fderiv ℝ f) y v w) z := by
  have h2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  rw [← costaPlane_C2_mixed_eq_hessian _
    ((costaLatticePeriodization_contDiff f hfc hf).of_le (by simp)) z v w,
    costaLatticePeriodization_mixed_fderiv f hfc h2 z v w]
  congr 1
  funext y
  exact costaPlane_C2_mixed_eq_hessian f h2 y v w

section Generic
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

lemma costaTorusCoverSecondDerivative_lift (g : C(CostaParameterTorus, F))
    (hg : ContDiff ℝ 2 (g ∘ costaTorusProjection)) (z : ℂ) :
    costaTorusCoverSecondDerivative g hg (costaTorusProjection z) =
      fderiv ℝ (fderiv ℝ (g ∘ costaTorusProjection)) z := by
  unfold costaTorusCoverSecondDerivative
  rw [costaTorusCoverDerivative_lift]
  have he : costaTorusCoverDerivative g (hg.of_le (by norm_num)) ∘ costaTorusProjection =
      fderiv ℝ (g ∘ costaTorusProjection) := funext (costaTorusCoverDerivative_lift g _)
  rw [he]

end Generic

def costaRegularizedLocalLogHessianKernel (t : ℝ) (ht : 0 < t) :
    C(CostaParameterTorus, ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) :=
  costaTorusCoverSecondDerivative (costaRegularizedLocalLogKernel t ht)
    ((costaTorusRegularizedLocalLogPotential_cover_contDiff t ht).of_le (by simp))

lemma costaRegularizedLocalLogHessianKernel_apply (t : ℝ) (ht : 0 < t)
    (q : CostaParameterTorus) (v w : ℂ) :
    costaRegularizedLocalLogHessianKernel t ht q v w =
      costaTorusPeriodization (fun z ↦ fderiv ℝ (fderiv ℝ (costaPlaneRegularizedLocalLogPotential t)) z v w) q := by
  have h := costaLatticePeriodization_hessian_apply _
    (costaPlaneRegularizedLocalLogPotential_hasCompactSupport t)
    (costaPlaneRegularizedLocalLogPotential_contDiff t ht) (Quotient.out q) v w
  have hq : costaTorusProjection (Quotient.out q) = q := Quotient.out_eq q
  rw [← hq, costaTorusPeriodization_coe]
  change costaTorusCoverSecondDerivative (costaRegularizedLocalLogKernel t ht) _
    (costaTorusProjection (Quotient.out q)) v w = _
  have hl := congrArg (fun A : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) ↦ A v w)
    (costaTorusCoverSecondDerivative_lift (costaRegularizedLocalLogKernel t ht)
      ((costaTorusRegularizedLocalLogPotential_cover_contDiff t ht).of_le (by simp)) (Quotient.out q))
  exact hl.trans h

lemma costaPlaneRegularizedLocalLogPotential_hessian_zero_outside (t : ℝ)
    (z : ℂ) (hz : 1 / 4 < ‖z‖) :
    fderiv ℝ (fderiv ℝ (costaPlaneRegularizedLocalLogPotential t)) z = 0 := by
  have he : fderiv ℝ (costaPlaneRegularizedLocalLogPotential t) =ᶠ[𝓝 z] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
    exact costaPlaneRegularizedLocalLogPotential_fderiv_zero_outside t y hy
  rw [he.fderiv_eq]
  simp

lemma costaPlaneRegularizedLocalLogPotential_hessian_integrable (t : ℝ) (ht : 0 < t) :
    Integrable (fderiv ℝ (fderiv ℝ (costaPlaneRegularizedLocalLogPotential t))) volume := by
  have hc : Continuous (fderiv ℝ (fderiv ℝ (costaPlaneRegularizedLocalLogPotential t))) :=
    ((costaPlaneRegularizedLocalLogPotential_contDiff t ht).fderiv_right
      (m := 2) (by simp)).continuous_fderiv (by norm_num)
  exact hc.integrable_of_hasCompactSupport
    (((costaPlaneRegularizedLocalLogPotential_hasCompactSupport t).fderiv ℝ).fderiv ℝ)

lemma costaRegularizedLocalLogConvolution_hessian_plane_apply
    (f : C(CostaParameterTorus, ℝ)) (t : ℝ) (ht : 0 < t) (x v w : ℂ) :
    fderiv ℝ (fderiv ℝ (costaRegularizedLocalLogConvolution f t ht ∘ costaTorusProjection)) x v w =
      ∫ z : ℂ, fderiv ℝ (fderiv ℝ (costaPlaneRegularizedLocalLogPotential t)) z v w *
        f (costaTorusProjection x-costaTorusProjection z) := by
  have hd := congrFun (costaTorusKernelConvolution_hessian f (costaRegularizedLocalLogKernel t ht)
    ((costaTorusRegularizedLocalLogPotential_cover_contDiff t ht).of_le (by simp))) x
  change fderiv ℝ (fderiv ℝ (costaTorusKernelConvolution f (costaRegularizedLocalLogKernel t ht) ∘
    costaTorusProjection)) x v w = _
  rw [hd]
  change (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, costaTorusHaarProbability]
    costaRegularizedLocalLogHessianKernel t ht) (costaTorusProjection x) v w = _
  rw [MeasureTheory.convolution_eq_swap]
  have hi : Integrable (fun q ↦ f (costaTorusProjection x-q) • costaRegularizedLocalLogHessianKernel t ht q)
      costaTorusHaarProbability :=
    ((f.continuous.comp (continuous_const.sub continuous_id)).smul
      (costaRegularizedLocalLogHessianKernel t ht).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  change (∫ q, f (costaTorusProjection x-q) • costaRegularizedLocalLogHessianKernel t ht q
    ∂costaTorusHaarProbability) v w = _
  rw [ContinuousLinearMap.integral_apply hi v,
    ContinuousLinearMap.integral_apply (hi.apply_continuousLinearMap v) w]
  calc
    _ = ∫ q, costaTorusPeriodization (fun z ↦
          fderiv ℝ (fderiv ℝ (costaPlaneRegularizedLocalLogPotential t)) z v w) q *
          f (costaTorusProjection x-q) ∂costaTorusHaarProbability := by
      apply integral_congr_ae
      filter_upwards [] with q
      change f (costaTorusProjection x-q) * costaRegularizedLocalLogHessianKernel t ht q v w = _
      rw [costaRegularizedLocalLogHessianKernel_apply, mul_comm]
    _ = _ := costaTorusPeriodization_integral_pair_small_support _
      (fun z hz ↦ by rw [costaPlaneRegularizedLocalLogPotential_hessian_zero_outside t z hz]; rfl)
      (fun q ↦ f (costaTorusProjection x-q))

lemma costaRegularizedLocalLogConvolution_hessian_plane_integrable
    (f : C(CostaParameterTorus, ℝ)) (t : ℝ) (ht : 0 < t) (q : CostaParameterTorus) :
    Integrable (fun z : ℂ ↦ f (q-costaTorusProjection z) •
      fderiv ℝ (fderiv ℝ (costaPlaneRegularizedLocalLogPotential t)) z) volume := by
  have hc : Continuous (fun z : ℂ ↦ f (q-costaTorusProjection z)) :=
    f.continuous.comp (continuous_const.sub
      (QuotientAddGroup.continuous_mk : Continuous costaTorusProjection))
  exact (costaPlaneRegularizedLocalLogPotential_hessian_integrable t ht).bdd_smul ‖f‖
    hc.aestronglyMeasurable (Eventually.of_forall (fun z ↦ f.norm_coe_le_norm _))

lemma costaRegularizedLocalLogConvolution_hessian_plane
    (f : C(CostaParameterTorus, ℝ)) (t : ℝ) (ht : 0 < t) (x : ℂ) :
    fderiv ℝ (fderiv ℝ (costaRegularizedLocalLogConvolution f t ht ∘ costaTorusProjection)) x =
      ∫ z : ℂ, f (costaTorusProjection x-costaTorusProjection z) •
        fderiv ℝ (fderiv ℝ (costaPlaneRegularizedLocalLogPotential t)) z := by
  ext v w
  have hi := costaRegularizedLocalLogConvolution_hessian_plane_integrable f t ht (costaTorusProjection x)
  rw [ContinuousLinearMap.integral_apply hi v,
    ContinuousLinearMap.integral_apply (hi.apply_continuousLinearMap v) w,
    costaRegularizedLocalLogConvolution_hessian_plane_apply]
  apply integral_congr_ae
  filter_upwards [] with z
  change fderiv ℝ (fderiv ℝ (costaPlaneRegularizedLocalLogPotential t)) z v w *
    f (costaTorusProjection x-costaTorusProjection z) =
    f (costaTorusProjection x-costaTorusProjection z) *
      fderiv ℝ (fderiv ℝ (costaPlaneRegularizedLocalLogPotential t)) z v w
  exact mul_comm _ _

lemma costaPlaneRegularizedLocalLogPotential_hessian_product (t : ℝ) (ht : 0 < t) (z v w : ℂ) :
    fderiv ℝ (fderiv ℝ (costaPlaneRegularizedLocalLogPotential t)) z v w =
      costaPlaneLogCutoff z * costaPlaneRegularizedLogHessian t z v w +
        costaPlaneRegularizedLogPotential t z *
          fderiv ℝ (fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ)) z v w +
        fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) z w * costaPlaneRegularizedLogGradient t z v +
        fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) z v * costaPlaneRegularizedLogGradient t z w := by
  have hχ : ContDiff ℝ 2 (costaPlaneLogCutoff : ℂ → ℝ) :=
    (costaPlaneLogCutoff.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)
  have hΦ : ContDiff ℝ 2 (costaPlaneRegularizedLogPotential t) :=
    (costaPlaneRegularizedLogPotential_contDiff t ht).of_le (by simp)
  have h := costaPlane_C2_mixed_product _ _ hχ hΦ z v w
  rw [costaPlane_C2_mixed_eq_hessian _ (hχ.mul hΦ),
    costaPlane_C2_mixed_eq_hessian _ hΦ, costaPlane_C2_mixed_eq_hessian _ hχ,
    costaPlaneRegularizedLogPotential_fderiv t ht] at h
  exact h

end SteklovLean.Costa
