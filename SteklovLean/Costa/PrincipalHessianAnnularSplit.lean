module

public import SteklovLean.Costa.HolderIntegralConvolution

@[expose] public section

/-! Exact separation of the principal Hessian into a small-disk singular term and an L1 annular kernel. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology ContDiff NNReal Convolution

set_option backward.isDefEq.respectTransparency false in
local instance costaAnnularSplitHessianNormedGroup : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
local instance costaAnnularSplitHessianNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

lemma costaPlaneAnnulus_eq_closedBall_sdiff_ball (ρ R : ℝ) :
    costaPlaneAnnulus ρ R = Metric.closedBall (0 : ℂ) R \ Metric.ball 0 ρ := by
  ext z
  simp only [costaPlaneAnnulus, Set.mem_setOf_eq, Set.mem_diff, Metric.mem_closedBall,
    Metric.mem_ball, dist_zero_right, not_lt]
  exact and_comm

lemma costaPlaneLogHessian_continuousOn_annulus (ρ R : ℝ) (hρ : 0 < ρ) :
    ContinuousOn costaPlaneLogHessian (costaPlaneAnnulus ρ R) := by
  intro z hz
  have hz0 : z ≠ 0 := by
    intro he
    subst z
    have h := hz.1
    simp only [norm_zero] at h
    linarith
  exact (costaPlaneLogHessian_continuousAt hz0).continuousWithinAt

lemma costaPlaneLogHessian_setIntegral_annulus_zero (ρ R : ℝ) (hρ : 0 < ρ) :
    (∫ z in costaPlaneAnnulus ρ R, costaPlaneLogHessian z) = 0 := by
  rw [← integral_indicator (costaPlaneAnnulus_isCompact ρ R).measurableSet]
  exact costaPlaneLogHessian_annulus_integral_zero ρ R hρ

def costaPlaneAnnularLogHessianKernel (z : ℂ) : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (costaPlaneAnnulus (1/8) 1).indicator (fun z ↦ costaPlaneLogCutoff z • costaPlaneLogHessian z) z

lemma costaPlaneAnnularLogHessianKernel_integrable : Integrable costaPlaneAnnularLogHessianKernel volume := by
  apply (integrable_indicator_iff (costaPlaneAnnulus_isCompact (1/8) 1).measurableSet).mpr
  exact (((costaPlaneLogCutoff.contDiff (n := 2)).continuous.continuousOn).smul
    (costaPlaneLogHessian_continuousOn_annulus (1/8) 1 (by norm_num))).integrableOn_compact
      (costaPlaneAnnulus_isCompact (1/8) 1)

def costaTorusAnnularLogHessianConvolution (f : C(CostaParameterTorus, ℝ)) :
    CostaParameterTorus → (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) :=
  costaShiftKernelIntegral volume costaTorusProjection costaPlaneAnnularLogHessianKernel f

lemma costaTorusAnnularLogHessianConvolution_holderWith (f : C(CostaParameterTorus, ℝ))
    (α C : ℝ≥0) (hf : HolderWith C α f) :
    HolderWith (Real.toNNReal (∫ z : ℂ, ‖costaPlaneAnnularLogHessianKernel z‖) * C) α
      (costaTorusAnnularLogHessianConvolution f) :=
  costaShiftKernelIntegral_holderWith volume costaTorusProjection
    (QuotientAddGroup.continuous_mk : Continuous costaTorusProjection).measurable _
      costaPlaneAnnularLogHessianKernel_integrable f α C hf

lemma costaTorusAnnularLogHessianConvolution_plane_integral (f : C(CostaParameterTorus, ℝ)) (x : ℂ) :
    costaTorusAnnularLogHessianConvolution f (costaTorusProjection x) =
      ∫ z in costaPlaneAnnulus (1/8) 1,
        (costaPlaneLogCutoff z * f (costaTorusProjection (x-z))) • costaPlaneLogHessian z := by
  unfold costaTorusAnnularLogHessianConvolution costaShiftKernelIntegral costaPlaneAnnularLogHessianKernel
  have he : (fun z : ℂ ↦ f (costaTorusProjection x-costaTorusProjection z) •
      (costaPlaneAnnulus (1/8) 1).indicator (fun z ↦ costaPlaneLogCutoff z • costaPlaneLogHessian z) z) =
      (costaPlaneAnnulus (1/8) 1).indicator (fun z ↦
        (costaPlaneLogCutoff z * f (costaTorusProjection (x-z))) • costaPlaneLogHessian z) := by
    funext z
    by_cases hz : z ∈ costaPlaneAnnulus (1/8) 1
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, smul_smul]
      simp only [costaTorusProjection, QuotientAddGroup.mk_sub, mul_comm]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, smul_zero]
  rw [he, integral_indicator (costaPlaneAnnulus_isCompact (1/8) 1).measurableSet]

lemma costaPrincipalHessian_smallDisk_annular_split (f : C(CostaParameterTorus, ℝ))
    (α C : ℝ≥0) (hα : 0 < α) (hf : HolderWith C α f) (x : ℂ) :
    (∫ z in Metric.closedBall (0 : ℂ) 1,
      (costaPlaneLogCutoff z * f (costaTorusProjection (x-z))-f (costaTorusProjection x)) • costaPlaneLogHessian z) =
      costaPlaneLogHessianNearField (f ∘ costaTorusProjection) x (1/8) +
        costaTorusAnnularLogHessianConvolution f (costaTorusProjection x) := by
  let a : ℂ → ℝ := fun z ↦ costaPlaneLogCutoff z * f (costaTorusProjection (x-z))-f (costaTorusProjection x)
  let G : ℂ → (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := fun z ↦ a z • costaPlaneLogHessian z
  let D : ℝ := (C : ℝ) + ((1/8 : ℝ) ^ (α : ℝ))⁻¹ * ‖f‖
  have hcov : Continuous (f ∘ costaTorusProjection) :=
    f.continuous.comp (QuotientAddGroup.continuous_mk : Continuous costaTorusProjection)
  have hc : Continuous (fun z : ℂ ↦ costaPlaneLogCutoff z * f (costaTorusProjection (x-z))) :=
    (costaPlaneLogCutoff.contDiff (n := 2)).continuous.mul
      (hcov.comp (continuous_const.sub continuous_id))
  have ha : Continuous a := hc.sub continuous_const
  have halpha : 0 < (α : ℝ) := by exact_mod_cast hα
  have hbound (z : ℂ) : |a z| ≤ D * ‖z‖ ^ (α : ℝ) :=
    costaPlaneLogCutoff_holder_compensation_bound (f ∘ costaTorusProjection) α C hα
      (costaTorusHolder_cover f α C hf) ‖f‖ (norm_nonneg _)
      (fun y ↦ by simpa only [Function.comp_apply, ← Real.norm_eq_abs] using f.norm_coe_le_norm (costaTorusProjection y)) x z
  have hG : IntegrableOn G (Metric.closedBall (0 : ℂ) 1) volume :=
    costaPlaneGrowthCompensatedHessian_integrable a ha α D 1 halpha (by dsimp [D]; positivity) hbound
  have hH := costaPlaneLogHessian_continuousOn_annulus (1/8) 1 (by norm_num)
  have hi : IntegrableOn (fun z : ℂ ↦ (costaPlaneLogCutoff z * f (costaTorusProjection (x-z))) •
      costaPlaneLogHessian z) (costaPlaneAnnulus (1/8) 1) volume :=
    (hc.continuousOn.smul hH).integrableOn_compact (costaPlaneAnnulus_isCompact (1/8) 1)
  have hHInt : IntegrableOn costaPlaneLogHessian (costaPlaneAnnulus (1/8) 1) volume :=
    hH.integrableOn_compact (costaPlaneAnnulus_isCompact (1/8) 1)
  have hj : IntegrableOn (fun z : ℂ ↦ f (costaTorusProjection x) • costaPlaneLogHessian z)
      (costaPlaneAnnulus (1/8) 1) volume := hHInt.smul (f (costaTorusProjection x))
  have hFar : (∫ z in costaPlaneAnnulus (1/8) 1, G z) =
      ∫ z in costaPlaneAnnulus (1/8) 1,
        (costaPlaneLogCutoff z * f (costaTorusProjection (x-z))) • costaPlaneLogHessian z := by
    have he : G = (fun z : ℂ ↦ (costaPlaneLogCutoff z * f (costaTorusProjection (x-z))) •
        costaPlaneLogHessian z - f (costaTorusProjection x) • costaPlaneLogHessian z) := by
      funext z
      exact sub_smul _ _ _
    rw [he, integral_sub hi hj, integral_smul,
      costaPlaneLogHessian_setIntegral_annulus_zero (1/8) 1 (by norm_num), smul_zero, sub_zero]
  have hNear : (∫ z in Metric.ball (0 : ℂ) (1/8), G z) =
      costaPlaneLogHessianNearField (f ∘ costaTorusProjection) x (1/8) := by
    unfold costaPlaneLogHessianNearField
    apply setIntegral_congr_fun measurableSet_ball
    intro z hz
    have hχ : costaPlaneLogCutoff z = 1 := costaPlaneLogCutoff.one_of_mem_closedBall (by
      exact Metric.ball_subset_closedBall hz)
    simp only [G, a, hχ, one_mul, costaPlaneLogCompensatedHessian, Function.comp_apply]
  have hsubset : Metric.ball (0 : ℂ) (1/8) ⊆ Metric.closedBall 0 1 :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  have hs := setIntegral_sdiff measurableSet_ball hG hsubset
  rw [← costaPlaneAnnulus_eq_closedBall_sdiff_ball, hFar, hNear] at hs
  change (∫ z in Metric.closedBall (0 : ℂ) 1, G z) = _
  rw [costaTorusAnnularLogHessianConvolution_plane_integral]
  exact ((eq_sub_iff_add_eq).mp hs).symm.trans (add_comm _ _)

def costaPoissonNonsingularHessianPart (f : C(CostaParameterTorus, ℝ)) (q : CostaParameterTorus) :
    ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  costaTorusAnnularLogHessianConvolution f q + costaIsotropicHessianMap (f q) +
    costaTorusCutoffRemainderConvolution f q +
    costaTorusKernelConvolution f (costaTorusCoverSecondDerivative costaLogGreenRegularKernel
      (contDiff_costaCompactC2Cover costaLogGreenRegularPart)) q

def costaPoissonNonsingularHessianConstant : ℝ≥0 :=
  Real.toNNReal (∫ z : ℂ, ‖costaPlaneAnnularLogHessianKernel z‖) + ‖costaIsotropicHessianMap‖₊ +
    Real.toNNReal (∫ z : ℂ, ‖costaPlaneLogHessianCutoffRemainder z‖) +
    Real.toNNReal (∫ q, ‖costaTorusCoverSecondDerivative costaLogGreenRegularKernel
      (contDiff_costaCompactC2Cover costaLogGreenRegularPart) q‖ ∂costaTorusHaarProbability)

lemma costaPoissonNonsingularHessianPart_holderWith (f : C(CostaParameterTorus, ℝ))
    (α C : ℝ≥0) (hf : HolderWith C α f) :
    HolderWith (costaPoissonNonsingularHessianConstant * C) α (costaPoissonNonsingularHessianPart f) := by
  have hA := costaTorusAnnularLogHessianConvolution_holderWith f α C hf
  have hI := costaIsotropicHessianPart_holderWith f α C hf
  have hR := costaTorusCutoffRemainderConvolution_holderWith f α C hf
  have hG := costaTorusKernelConvolution_forcing_holderWith f
    (costaTorusCoverSecondDerivative costaLogGreenRegularKernel
      (contDiff_costaCompactC2Cover costaLogGreenRegularPart)) α C hf
  have h := ((hA.add hI).add hR).add hG
  have he : costaPoissonNonsingularHessianPart f =
      ((costaTorusAnnularLogHessianConvolution f + (fun q ↦ (f q / 2) • costaPlaneLogEuclideanForm)) +
        costaTorusCutoffRemainderConvolution f) +
        (fun q ↦ costaTorusKernelConvolution f (costaTorusCoverSecondDerivative costaLogGreenRegularKernel
          (contDiff_costaCompactC2Cover costaLogGreenRegularPart)) q) := by
    funext q
    simp only [costaPoissonNonsingularHessianPart, Pi.add_apply, costaIsotropicHessianMap_apply]
  rw [he]
  simpa only [costaPoissonNonsingularHessianConstant, add_mul] using h

lemma costaRealGreenConvolution_hessian_smallDisk_split
    (f : C(CostaParameterTorus, ℝ)) (α C : ℝ≥0) (hα : 0 < α) (hf : HolderWith C α f) (x : ℂ) :
    fderiv ℝ (fderiv ℝ (costaRealGreenConvolution f ∘ costaTorusProjection)) x =
      costaPlaneLogHessianNearField (f ∘ costaTorusProjection) x (1/8) +
        costaPoissonNonsingularHessianPart f (costaTorusProjection x) := by
  rw [costaRealGreenConvolution_hessian_formula f α C hα hf x]
  unfold costaLocalLogHessianConvolution
  rw [costaPrincipalHessian_smallDisk_annular_split f α C hα hf x]
  rw [← costaTorusCutoffRemainderConvolution_lift f x]
  unfold costaPoissonNonsingularHessianPart
  rw [costaIsotropicHessianMap_apply]
  abel

lemma costaRealGreenConvolution_hessian_minus_smallDisk_holderWith
    (f : C(CostaParameterTorus, ℝ)) (α C : ℝ≥0) (hα : 0 < α) (hf : HolderWith C α f) :
    HolderWith (costaPoissonNonsingularHessianConstant * C) α
      (fun x : ℂ ↦ fderiv ℝ (fderiv ℝ (costaRealGreenConvolution f ∘ costaTorusProjection)) x -
        costaPlaneLogHessianNearField (f ∘ costaTorusProjection) x (1/8)) := by
  have hcov := (costaPoissonNonsingularHessianPart_holderWith f α C hf).comp
    costaTorusProjection_lipschitz.holderWith
  have h : HolderWith (costaPoissonNonsingularHessianConstant * C) α
      (costaPoissonNonsingularHessianPart f ∘ costaTorusProjection) := by
    simpa only [NNReal.one_rpow, mul_one] using! hcov
  have he : (fun x : ℂ ↦ fderiv ℝ (fderiv ℝ (costaRealGreenConvolution f ∘ costaTorusProjection)) x -
      costaPlaneLogHessianNearField (f ∘ costaTorusProjection) x (1/8)) =
      costaPoissonNonsingularHessianPart f ∘ costaTorusProjection := by
    funext x
    rw [costaRealGreenConvolution_hessian_smallDisk_split f α C hα hf x]
    simp only [add_sub_cancel_left, Function.comp_apply]
  rw [he]
  exact h


end SteklovLean.Costa
