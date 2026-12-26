module

public import SteklovLean.Costa.LocalizedLogGradientLimit

@[expose] public section

/-! Actual directional derivatives commute with compactly supported lattice periodization. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology ContDiff Convolution

lemma costaPlane_translate_hasFDerivAt (f : ℂ → ℝ) (hf : Differentiable ℝ f)
    (z a : ℂ) : HasFDerivAt (fun w : ℂ ↦ f (w+a)) (fderiv ℝ f (z+a)) z := by
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
    (hf (z+a)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const a)

lemma costaLatticePeriodization_fderiv_apply (f : ℂ → ℝ) (hfc : HasCompactSupport f)
    (hf : Differentiable ℝ f) (z v : ℂ) :
    fderiv ℝ (costaLatticePeriodization f) z v =
      costaLatticePeriodization (fun w ↦ fderiv ℝ f w v) z := by
  obtain ⟨S, hS⟩ := costaLatticePeriodization_local_support f hfc z
  have hzero (l : squareLattice) (hl : l ∉ S) : fderiv ℝ f (z+l) v = 0 := by
    have he : (fun w : ℂ ↦ f (w+l)) =ᶠ[𝓝 z] 0 := by
      filter_upwards [Metric.ball_mem_nhds z zero_lt_one] with w hw
      exact hS w hw l hl
    have hd := (costaPlane_translate_hasFDerivAt f hf z l).fderiv
    rw [he.fderiv_eq] at hd
    simpa using congrArg (fun A : ℂ →L[ℝ] ℝ ↦ A v) hd.symm
  have hd : HasFDerivAt (fun w : ℂ ↦ ∑ l ∈ S, f (w+l))
      (∑ l ∈ S, fderiv ℝ f (z+l)) z :=
    HasFDerivAt.fun_sum (fun (l : squareLattice) _ ↦ costaPlane_translate_hasFDerivAt f hf z l)
  have he : costaLatticePeriodization f =ᶠ[𝓝 z] (fun w : ℂ ↦ ∑ l ∈ S, f (w+l)) := by
    filter_upwards [Metric.ball_mem_nhds z zero_lt_one] with w hw
    exact tsum_eq_sum (hS w hw)
  rw [(hd.congr_of_eventuallyEq he).fderiv]
  change (∑ l ∈ S, fderiv ℝ f (z+l)) v = ∑' l : squareLattice, fderiv ℝ f (z+l) v
  rw [ContinuousLinearMap.sum_apply]
  exact (tsum_eq_sum hzero).symm

lemma costaTorusPeriodization_fderiv_apply (f : ℂ → ℝ) (hfc : HasCompactSupport f)
    (hf : Differentiable ℝ f) (z v : ℂ) :
    fderiv ℝ (costaTorusPeriodization f ∘ costaTorusProjection) z v =
      costaTorusPeriodization (fun w ↦ fderiv ℝ f w v) (costaTorusProjection z) :=
  costaLatticePeriodization_fderiv_apply f hfc hf z v

lemma costaTorusRegularizedLocalLogPotential_fderiv_apply (t : ℝ) (ht : 0 < t) (z v : ℂ) :
    fderiv ℝ (costaTorusRegularizedLocalLogPotential t ∘ costaTorusProjection) z v =
      costaTorusPeriodization (fun w ↦ fderiv ℝ (costaPlaneRegularizedLocalLogPotential t) w v)
        (costaTorusProjection z) :=
  costaTorusPeriodization_fderiv_apply _ (costaPlaneRegularizedLocalLogPotential_hasCompactSupport t)
    ((costaPlaneRegularizedLocalLogPotential_contDiff t ht).differentiable (by simp)) z v

def costaRegularizedLocalLogDerivativeKernel (t : ℝ) (ht : 0 < t) :
    C(CostaParameterTorus, ℂ →L[ℝ] ℝ) :=
  costaTorusCoverDerivative (costaRegularizedLocalLogKernel t ht)
    ((costaTorusRegularizedLocalLogPotential_cover_contDiff t ht).of_le (by simp))

lemma costaRegularizedLocalLogDerivativeKernel_apply (t : ℝ) (ht : 0 < t)
    (q : CostaParameterTorus) (v : ℂ) :
    costaRegularizedLocalLogDerivativeKernel t ht q v =
      costaTorusPeriodization (fun z ↦ fderiv ℝ (costaPlaneRegularizedLocalLogPotential t) z v) q := by
  have h := costaTorusRegularizedLocalLogPotential_fderiv_apply t ht (Quotient.out q) v
  change fderiv ℝ (costaTorusRegularizedLocalLogPotential t ∘ costaTorusProjection)
    (Quotient.out q) v = _
  simpa only [costaTorusProjection, Quotient.out_eq] using h

lemma costaPlaneRegularizedLocalLogPotential_fderiv_zero_outside (t : ℝ)
    (z : ℂ) (hz : 1 / 4 < ‖z‖) : fderiv ℝ (costaPlaneRegularizedLocalLogPotential t) z = 0 := by
  have hz' : z ∉ tsupport (costaPlaneLogCutoff : ℂ → ℝ) := by
    rw [costaPlaneLogCutoff.tsupport_eq]
    simpa only [Metric.mem_closedBall, dist_zero_right, costaPlaneLogCutoff, not_le] using hz
  have he : costaPlaneRegularizedLocalLogPotential t =ᶠ[𝓝 z] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz'] with y hy
    simp [costaPlaneRegularizedLocalLogPotential, show costaPlaneLogCutoff y = 0 from hy]
  rw [he.fderiv_eq]
  simp

lemma costaRegularizedLocalLogConvolution_fderiv_plane_apply
    (f : C(CostaParameterTorus, ℝ)) (t : ℝ) (ht : 0 < t) (x v : ℂ) :
    fderiv ℝ (costaRegularizedLocalLogConvolution f t ht ∘ costaTorusProjection) x v =
      ∫ z : ℂ, fderiv ℝ (costaPlaneRegularizedLocalLogPotential t) z v *
        f (costaTorusProjection x - costaTorusProjection z) := by
  have hd := (costaTorusKernelConvolution_hasFDerivAt f (costaRegularizedLocalLogKernel t ht)
    ((costaTorusRegularizedLocalLogPotential_cover_contDiff t ht).of_le (by simp)) x).fderiv
  change fderiv ℝ (costaTorusKernelConvolution f (costaRegularizedLocalLogKernel t ht) ∘
    costaTorusProjection) x v = _
  rw [hd]
  change (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, costaTorusHaarProbability]
    costaRegularizedLocalLogDerivativeKernel t ht) (costaTorusProjection x) v = _
  rw [MeasureTheory.convolution_eq_swap]
  have hi : Integrable (fun q ↦ f (costaTorusProjection x-q) •
      costaRegularizedLocalLogDerivativeKernel t ht q) costaTorusHaarProbability :=
    ((f.continuous.comp (continuous_const.sub continuous_id)).smul
      (costaRegularizedLocalLogDerivativeKernel t ht).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  change (∫ q, f (costaTorusProjection x-q) •
    costaRegularizedLocalLogDerivativeKernel t ht q ∂costaTorusHaarProbability) v = _
  rw [ContinuousLinearMap.integral_apply hi v]
  calc
    _ = ∫ q, costaTorusPeriodization (fun z ↦
          fderiv ℝ (costaPlaneRegularizedLocalLogPotential t) z v) q *
          f (costaTorusProjection x-q) ∂costaTorusHaarProbability := by
      apply integral_congr_ae
      filter_upwards [] with q
      change f (costaTorusProjection x-q) * costaRegularizedLocalLogDerivativeKernel t ht q v = _
      rw [costaRegularizedLocalLogDerivativeKernel_apply, mul_comm]
    _ = _ := costaTorusPeriodization_integral_pair_small_support _
      (fun z hz ↦ by rw [costaPlaneRegularizedLocalLogPotential_fderiv_zero_outside t z hz]; rfl)
      (fun q ↦ f (costaTorusProjection x-q))

lemma costaRegularizedLocalLogConvolution_fderiv_plane_integrable
    (f : C(CostaParameterTorus, ℝ)) (t : ℝ) (ht : 0 < t) (q : CostaParameterTorus) :
    Integrable (fun z : ℂ ↦ f (q-costaTorusProjection z) •
      fderiv ℝ (costaPlaneRegularizedLocalLogPotential t) z) volume := by
  have hc : Continuous (fun z : ℂ ↦ f (q-costaTorusProjection z)) :=
    f.continuous.comp (continuous_const.sub
      (QuotientAddGroup.continuous_mk : Continuous costaTorusProjection))
  exact (costaPlaneRegularizedLocalLogPotential_fderiv_integrable t ht).bdd_smul ‖f‖
    hc.aestronglyMeasurable (Eventually.of_forall (fun z ↦ f.norm_coe_le_norm _))

lemma costaRegularizedLocalLogConvolution_fderiv_plane
    (f : C(CostaParameterTorus, ℝ)) (t : ℝ) (ht : 0 < t) (x : ℂ) :
    fderiv ℝ (costaRegularizedLocalLogConvolution f t ht ∘ costaTorusProjection) x =
      ∫ z : ℂ, f (costaTorusProjection x-costaTorusProjection z) •
        fderiv ℝ (costaPlaneRegularizedLocalLogPotential t) z := by
  ext v
  rw [ContinuousLinearMap.integral_apply
    (costaRegularizedLocalLogConvolution_fderiv_plane_integrable f t ht (costaTorusProjection x)) v,
    costaRegularizedLocalLogConvolution_fderiv_plane_apply]
  apply integral_congr_ae
  filter_upwards [] with z
  change fderiv ℝ (costaPlaneRegularizedLocalLogPotential t) z v *
    f (costaTorusProjection x-costaTorusProjection z) =
    f (costaTorusProjection x-costaTorusProjection z) * fderiv ℝ (costaPlaneRegularizedLocalLogPotential t) z v
  exact mul_comm _ _

def costaLocalLogGradientConvolution (f : C(CostaParameterTorus, ℝ)) (q : CostaParameterTorus) :
    ℂ →L[ℝ] ℝ := ∫ z : ℂ, f (q-costaTorusProjection z) • costaPlaneLocalizedLogGradient z

lemma costaLocalLogGradientConvolution_integrable (f : C(CostaParameterTorus, ℝ))
    (q : CostaParameterTorus) :
    Integrable (fun z : ℂ ↦ f (q-costaTorusProjection z) • costaPlaneLocalizedLogGradient z) volume := by
  have hc : Continuous (fun z : ℂ ↦ f (q-costaTorusProjection z)) :=
    f.continuous.comp (continuous_const.sub
      (QuotientAddGroup.continuous_mk : Continuous costaTorusProjection))
  exact costaPlaneLocalizedLogGradient_integrable.bdd_smul ‖f‖ hc.aestronglyMeasurable
    (Eventually.of_forall (fun z ↦ f.norm_coe_le_norm _))

lemma costaRegularizedLocalLogConvolution_fderiv_norm_sub_le
    (f : C(CostaParameterTorus, ℝ)) (t : ℝ) (ht : 0 < t) (x : ℂ) :
    ‖fderiv ℝ (costaRegularizedLocalLogConvolution f t ht ∘ costaTorusProjection) x -
      costaLocalLogGradientConvolution f (costaTorusProjection x)‖ ≤
      (∫ z : ℂ, ‖fderiv ℝ (costaPlaneRegularizedLocalLogPotential t) z - costaPlaneLocalizedLogGradient z‖) * ‖f‖ := by
  rw [costaRegularizedLocalLogConvolution_fderiv_plane, costaLocalLogGradientConvolution,
    ← integral_sub (costaRegularizedLocalLogConvolution_fderiv_plane_integrable f t ht (costaTorusProjection x))
      (costaLocalLogGradientConvolution_integrable f (costaTorusProjection x)), ← integral_mul_const]
  apply norm_integral_le_of_norm_le
    (((costaPlaneRegularizedLocalLogPotential_fderiv_integrable t ht).sub
      costaPlaneLocalizedLogGradient_integrable).norm.mul_const ‖f‖)
  filter_upwards [] with z
  rw [← smul_sub, norm_smul]
  calc
    _ ≤ ‖f‖ * ‖fderiv ℝ (costaPlaneRegularizedLocalLogPotential t) z - costaPlaneLocalizedLogGradient z‖ :=
      mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)
    _ = _ := mul_comm _ _

lemma costaRegularizedLocalLogConvolution_fderiv_tendstoUniformly
    {ι : Type*} {l : Filter ι} (f : C(CostaParameterTorus, ℝ)) (t : ι → ℝ)
    (ht : ∀ i, 0 < t i) (hlim : Tendsto t l (𝓝[>] 0)) :
    TendstoUniformly (fun i ↦ fderiv ℝ (costaRegularizedLocalLogConvolution f (t i) (ht i) ∘
      costaTorusProjection)) (costaLocalLogGradientConvolution f ∘ costaTorusProjection) l := by
  have hb := (costaPlaneLocalizedLogGradient_norm_sub_integral_tendsto.comp hlim).mul_const ‖f‖
  simp only [zero_mul] at hb
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [(tendsto_order.mp hb).2 ε hε] with i hi
  intro x
  have h := (costaRegularizedLocalLogConvolution_fderiv_norm_sub_le f (t i) (ht i) x).trans_lt hi
  simpa only [Function.comp_apply, dist_eq_norm, norm_sub_rev] using h

def costaLogRegularizationScale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma costaLogRegularizationScale_pos (n : ℕ) : 0 < costaLogRegularizationScale n := by
  unfold costaLogRegularizationScale
  positivity

lemma costaLogRegularizationScale_tendsto :
    Tendsto costaLogRegularizationScale atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall costaLogRegularizationScale_pos⟩


lemma costaLocalLogConvolution_hasFDerivAt (f : C(CostaParameterTorus, ℝ)) (x : ℂ) :
    HasFDerivAt (costaLocalLogConvolution f ∘ costaTorusProjection)
      (costaLocalLogGradientConvolution f (costaTorusProjection x)) x := by
  apply hasFDerivAt_of_tendstoUniformly
    (costaRegularizedLocalLogConvolution_fderiv_tendstoUniformly f costaLogRegularizationScale
      costaLogRegularizationScale_pos costaLogRegularizationScale_tendsto)
  · intro n y
    exact ((costaRegularizedLocalLogConvolution_cover_C2 f _
      (costaLogRegularizationScale_pos n)).differentiable (by norm_num) y).hasFDerivAt
  · intro y
    have h := costaRegularizedLocalLogConvolution_tendsto f costaLogRegularizationScale
      costaLogRegularizationScale_pos costaLogRegularizationScale_tendsto
    exact (continuous_eval_const (costaTorusProjection y)).tendsto _ |>.comp h


end SteklovLean.Costa
