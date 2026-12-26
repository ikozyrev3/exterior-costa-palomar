module

public import SteklovLean.Costa.PlaneLogRegularization

@[expose] public section

/-! Genuine plane integration by parts for C2 compactly supported tests. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory InnerProductSpace Laplacian

lemma costaPlane_continuous_mul_test_integrable (u f : ℂ → ℝ)
    (hu : Continuous u) (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun z ↦ u z * f z) volume := by
  simpa only [smul_eq_mul] using
    hu.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hf hfc

lemma costaPlane_C1_integration_by_parts (u f : ℂ → ℝ)
    (hu : ContDiff ℝ 1 u) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (v : ℂ) :
    (∫ z : ℂ, u z * fderiv ℝ f z v) = - ∫ z : ℂ, fderiv ℝ u z v * f z := by
  have hDu : Continuous (fun z : ℂ ↦ fderiv ℝ u z v) :=
    (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDf : Continuous (fun z : ℂ ↦ fderiv ℝ f z v) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact costaPlane_continuous_mul_test_integrable _ _ hDu hf.continuous hfc
  · exact costaPlane_continuous_mul_test_integrable _ _ hu.continuous hDf
      (hfc.fderiv_apply ℝ v)
  · exact costaPlane_continuous_mul_test_integrable _ _ hu.continuous hf.continuous hfc
  · exact fun z _ ↦ hu.differentiable one_ne_zero z
  · exact fun z _ ↦ hf.differentiable one_ne_zero z

lemma costaPlane_C2_direction_integration_by_parts (u f : ℂ → ℝ)
    (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (v : ℂ) :
    (∫ z : ℂ, u z * fderiv ℝ (fun y ↦ fderiv ℝ f y v) z v) =
      ∫ z : ℂ, fderiv ℝ (fun y ↦ fderiv ℝ u y v) z v * f z := by
  have hDu : ContDiff ℝ 1 (fun z : ℂ ↦ fderiv ℝ u z v) :=
    (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hDf : ContDiff ℝ 1 (fun z : ℂ ↦ fderiv ℝ f z v) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  rw [costaPlane_C1_integration_by_parts u _ (hu.of_le (by norm_num)) hDf
    (hfc.fderiv_apply ℝ v) v]
  rw [costaPlane_C1_integration_by_parts _ f hDu (hf.of_le (by norm_num)) hfc v, neg_neg]

lemma costaPlane_C2_laplacian_direction_trace (u : ℂ → ℝ) (hu : ContDiff ℝ 2 u) :
    laplacian u = fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y 1) z 1 +
      fderiv ℝ (fun y ↦ fderiv ℝ u y Complex.I) z Complex.I := by
  funext z
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have hr (v : ℂ) : fderiv ℝ (fun y ↦ fderiv ℝ u y v) z v =
      fderiv ℝ (fderiv ℝ u) z v v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [hr, hr, laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo,
    ContinuousLinearMap.toLinearMap₁₂_apply]
  rfl

lemma costaPlane_C2_second_direction_mul_test_integrable (u f : ℂ → ℝ)
    (hu : Continuous u) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (v : ℂ) :
    Integrable (fun z ↦ u z * fderiv ℝ (fun y ↦ fderiv ℝ f y v) z v) volume := by
  have hDf : ContDiff ℝ 1 (fun z : ℂ ↦ fderiv ℝ f z v) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hc : Continuous (fun z : ℂ ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y v) z v) :=
    (hDf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact costaPlane_continuous_mul_test_integrable _ _ hu hc
    ((hfc.fderiv_apply ℝ v).fderiv_apply ℝ v)

lemma costaPlane_C2_second_direction_test_mul_integrable (u f : ℂ → ℝ)
    (hu : ContDiff ℝ 2 u) (hf : Continuous f) (hfc : HasCompactSupport f) (v : ℂ) :
    Integrable (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y v) z v * f z) volume := by
  have hDu : ContDiff ℝ 1 (fun z : ℂ ↦ fderiv ℝ u z v) :=
    (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hc : Continuous (fun z : ℂ ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y v) z v) :=
    (hDu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact costaPlane_continuous_mul_test_integrable _ _ hc hf hfc

lemma costaPlane_C2_green_identity (u f : ℂ → ℝ)
    (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    (∫ z : ℂ, u z * laplacian f z) = ∫ z : ℂ, laplacian u z * f z := by
  rw [costaPlane_C2_laplacian_direction_trace f hf, costaPlane_C2_laplacian_direction_trace u hu]
  simp_rw [mul_add, add_mul]
  rw [integral_add (costaPlane_C2_second_direction_mul_test_integrable u f hu.continuous hf hfc 1)
      (costaPlane_C2_second_direction_mul_test_integrable u f hu.continuous hf hfc Complex.I),
    integral_add (costaPlane_C2_second_direction_test_mul_integrable u f hu hf.continuous hfc 1)
      (costaPlane_C2_second_direction_test_mul_integrable u f hu hf.continuous hfc Complex.I)]
  rw [costaPlane_C2_direction_integration_by_parts u f hu hf hfc 1,
    costaPlane_C2_direction_integration_by_parts u f hu hf hfc Complex.I]

lemma costaPlaneRegularizedLogPotential_green_identity (t : ℝ) (ht : 0 < t)
    (f : ℂ → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    (∫ z : ℂ, costaPlaneRegularizedLogPotential t z * laplacian f z) =
      ∫ z : ℂ, (Real.pi⁻¹ * t / (t + ‖z‖ ^ 2) ^ 2) * f z := by
  rw [costaPlane_C2_green_identity _ f
    ((costaPlaneRegularizedLogPotential_contDiff t ht).of_le (by simp)) hf hfc]
  congr 1
  funext z
  rw [costaPlaneRegularizedLogPotential_laplacian t ht z]

lemma costaPlaneRegularizedLogDensity_integral_test_tendsto (f : ℂ → ℝ)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    Filter.Tendsto (fun t : ℝ ↦ ∫ z : ℂ, (Real.pi⁻¹ * t / (t + ‖z‖ ^ 2) ^ 2) * f z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ z : ℂ, costaPlaneLogPotential z * laplacian f z)) := by
  apply (costaPlaneRegularizedLogPotential_integral_laplacian_test_tendsto f hf hfc).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact costaPlaneRegularizedLogPotential_green_identity t ht f hf hfc

end SteklovLean.Costa
