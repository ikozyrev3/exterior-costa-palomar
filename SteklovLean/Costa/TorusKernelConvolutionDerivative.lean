module

public import SteklovLean.Costa.LogGreenConvolutionDecomposition
public import SteklovLean.Costa.PeriodicC4HolderHessian

@[expose] public section

/-! Differentiation of actual Haar convolutions through a C1 periodic kernel. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter Manifold
open scoped Topology ContDiff Convolution

section Generic
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def costaTorusKernelConvolution (f : C(CostaParameterTorus, ℝ)) (g : C(CostaParameterTorus, F)) :
    C(CostaParameterTorus, F) :=
  ⟨f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, costaTorusHaarProbability] g,
    (HasCompactSupport.of_compactSpace g).continuous_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ)
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).locallyIntegrable
      g.continuous⟩


lemma costaTorusKernelConvolution_integrable (f : C(CostaParameterTorus, ℝ))
    (g : C(CostaParameterTorus, F)) (q : CostaParameterTorus) :
    Integrable (fun t ↦ f t • g (q-t)) costaTorusHaarProbability :=
  (f.continuous.smul (g.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma costaTorusKernel_shift_hasFDerivAt (g : C(CostaParameterTorus, F))
    (hg : ContDiff ℝ 1 (g ∘ costaTorusProjection)) (t : CostaParameterTorus) (x : ℂ) :
    HasFDerivAt (fun y : ℂ ↦ g (costaTorusProjection y - t))
      (costaTorusCoverDerivative g hg (costaTorusProjection x - t)) x := by
  have he (y : ℂ) : costaTorusProjection (y - Quotient.out t) = costaTorusProjection y - t := by
    simp only [costaTorusProjection, QuotientAddGroup.mk_sub, Quotient.out_eq]
  have h := (hg.differentiable one_ne_zero (x - Quotient.out t)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const (Quotient.out t))
  rw [← he x, costaTorusCoverDerivative_lift]
  simpa only [Function.comp_def, he, id_eq, ContinuousLinearMap.comp_id] using h

lemma costaTorusKernelConvolution_hasFDerivAt (f : C(CostaParameterTorus, ℝ))
    (g : C(CostaParameterTorus, F)) (hg : ContDiff ℝ 1 (g ∘ costaTorusProjection)) (x : ℂ) :
    HasFDerivAt (costaTorusKernelConvolution f g ∘ costaTorusProjection)
      (costaTorusKernelConvolution f (costaTorusCoverDerivative g hg) (costaTorusProjection x)) x := by
  let D := costaTorusCoverDerivative g hg
  change HasFDerivAt (fun y : ℂ ↦ ∫ t, f t • g (costaTorusProjection y - t) ∂costaTorusHaarProbability)
    (∫ t, f t • D (costaTorusProjection x - t) ∂costaTorusHaarProbability) x
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
    (F' := fun y t ↦ f t • D (costaTorusProjection y - t))
    (bound := fun _ ↦ ‖f‖ * ‖D‖) (Filter.univ_mem)
  · exact Eventually.of_forall (fun y ↦
      (f.continuous.smul (g.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
  · exact costaTorusKernelConvolution_integrable f g (costaTorusProjection x)
  · exact (f.continuous.smul (D.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · filter_upwards [] with t
    intro y hy
    rw [norm_smul]
    exact mul_le_mul (f.norm_coe_le_norm t) (D.norm_coe_le_norm _)
      (norm_nonneg _) (norm_nonneg _)
  · exact integrable_const _
  · filter_upwards [] with t
    intro y hy
    exact (costaTorusKernel_shift_hasFDerivAt g hg t y).const_smul (f t)

lemma costaTorusKernelConvolution_cover_C1 (f : C(CostaParameterTorus, ℝ))
    (g : C(CostaParameterTorus, F)) (hg : ContDiff ℝ 1 (g ∘ costaTorusProjection)) :
    ContDiff ℝ 1 (costaTorusKernelConvolution f g ∘ costaTorusProjection) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨fun x ↦ costaTorusKernelConvolution f (costaTorusCoverDerivative g hg)
    (costaTorusProjection x), ?_, costaTorusKernelConvolution_hasFDerivAt f g hg⟩
  exact (costaTorusKernelConvolution f (costaTorusCoverDerivative g hg)).continuous.comp
    (QuotientAddGroup.continuous_mk : Continuous costaTorusProjection)

lemma costaTorusKernelConvolution_fderiv (f : C(CostaParameterTorus, ℝ))
    (g : C(CostaParameterTorus, F)) (hg : ContDiff ℝ 1 (g ∘ costaTorusProjection)) :
    fderiv ℝ (costaTorusKernelConvolution f g ∘ costaTorusProjection) =
      costaTorusKernelConvolution f (costaTorusCoverDerivative g hg) ∘ costaTorusProjection :=
  funext (fun x ↦ (costaTorusKernelConvolution_hasFDerivAt f g hg x).fderiv)

lemma costaTorusKernelConvolution_cover_C2 (f : C(CostaParameterTorus, ℝ))
    (g : C(CostaParameterTorus, F)) (hg : ContDiff ℝ 2 (g ∘ costaTorusProjection)) :
    ContDiff ℝ 2 (costaTorusKernelConvolution f g ∘ costaTorusProjection) := by
  have hg1 : ContDiff ℝ 1 (g ∘ costaTorusProjection) := hg.of_le (by norm_num)
  have hd : ContDiff ℝ 1 (costaTorusCoverDerivative g hg1 ∘ costaTorusProjection) := by
    have he : costaTorusCoverDerivative g hg1 ∘ costaTorusProjection =
        fderiv ℝ (g ∘ costaTorusProjection) := funext (costaTorusCoverDerivative_lift g hg1)
    rw [he]
    exact hg.fderiv_right (by norm_num)
  apply contDiff_succ_iff_hasFDerivAt.mpr
  exact ⟨costaTorusKernelConvolution f (costaTorusCoverDerivative g hg1) ∘ costaTorusProjection,
    costaTorusKernelConvolution_cover_C1 f _ hd, costaTorusKernelConvolution_hasFDerivAt f g hg1⟩

lemma costaTorusCoverDerivative_cover_C1 (g : C(CostaParameterTorus, F))
    (hg : ContDiff ℝ 2 (g ∘ costaTorusProjection)) :
    ContDiff ℝ 1 (costaTorusCoverDerivative g (hg.of_le (by norm_num)) ∘ costaTorusProjection) := by
  have he : costaTorusCoverDerivative g (hg.of_le (by norm_num)) ∘ costaTorusProjection =
      fderiv ℝ (g ∘ costaTorusProjection) := funext (costaTorusCoverDerivative_lift g _)
  rw [he]
  exact hg.fderiv_right (by norm_num)

def costaTorusCoverSecondDerivative (g : C(CostaParameterTorus, F))
    (hg : ContDiff ℝ 2 (g ∘ costaTorusProjection)) :
    C(CostaParameterTorus, ℂ →L[ℝ] (ℂ →L[ℝ] F)) :=
  costaTorusCoverDerivative (costaTorusCoverDerivative g (hg.of_le (by norm_num)))
    (costaTorusCoverDerivative_cover_C1 g hg)

lemma costaTorusKernelConvolution_hessian (f : C(CostaParameterTorus, ℝ))
    (g : C(CostaParameterTorus, F)) (hg : ContDiff ℝ 2 (g ∘ costaTorusProjection)) :
    fderiv ℝ (fderiv ℝ (costaTorusKernelConvolution f g ∘ costaTorusProjection)) =
      costaTorusKernelConvolution f (costaTorusCoverSecondDerivative g hg) ∘ costaTorusProjection := by
  rw [costaTorusKernelConvolution_fderiv f g (hg.of_le (by norm_num))]
  exact costaTorusKernelConvolution_fderiv f _ (costaTorusCoverDerivative_cover_C1 g hg)

end Generic

def costaLogGreenRegularKernel : C(CostaParameterTorus, ℝ) :=
  ⟨costaLogGreenRegularPart.val, costaLogGreenRegularPart.property.continuous⟩

lemma costaRegularLogConvolution_eq_kernel (f : C(CostaParameterTorus, ℝ)) :
    costaRegularLogConvolution f = costaTorusKernelConvolution f costaLogGreenRegularKernel := by
  ext q
  change (costaLogGreenRegularPart.val ⋆[ContinuousLinearMap.mul ℝ ℝ, costaTorusHaarProbability] f) q = _
  rw [MeasureTheory.convolution_eq_swap]
  change (∫ t, costaLogGreenRegularPart.val (q-t) * f t ∂costaTorusHaarProbability) =
    ∫ t, f t • costaLogGreenRegularPart.val (q-t) ∂costaTorusHaarProbability
  apply integral_congr_ae
  filter_upwards [] with t
  exact mul_comm _ _

lemma costaRegularLogConvolution_cover_C2 (f : C(CostaParameterTorus, ℝ)) :
    ContDiff ℝ 2 (costaRegularLogConvolution f ∘ costaTorusProjection) := by
  rw [costaRegularLogConvolution_eq_kernel]
  exact costaTorusKernelConvolution_cover_C2 f costaLogGreenRegularKernel
    (contDiff_costaCompactC2Cover costaLogGreenRegularPart)


lemma costaRegularLogConvolution_hessian (f : C(CostaParameterTorus, ℝ)) :
    fderiv ℝ (fderiv ℝ (costaRegularLogConvolution f ∘ costaTorusProjection)) =
      costaTorusKernelConvolution f (costaTorusCoverSecondDerivative costaLogGreenRegularKernel
        (contDiff_costaCompactC2Cover costaLogGreenRegularPart)) ∘ costaTorusProjection := by
  rw [costaRegularLogConvolution_eq_kernel]
  exact costaTorusKernelConvolution_hessian f costaLogGreenRegularKernel _

end SteklovLean.Costa
