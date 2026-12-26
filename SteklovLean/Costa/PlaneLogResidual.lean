module

public import SteklovLean.Costa.PlaneLogCutoffCoefficients

@[expose] public section

/-! A smooth test-independent residual for the localized logarithmic potential. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory InnerProductSpace Laplacian Filter
open scoped Topology ContDiff

def costaPlaneLogResidual (z : ℂ) : ℝ :=
  2 * (fderiv ℝ (costaPlaneLogCutoffDirectionCoefficient 1) z 1 +
    fderiv ℝ (costaPlaneLogCutoffDirectionCoefficient Complex.I) z Complex.I) -
      costaPlaneLogCutoffLaplacianCoefficient z

lemma costaPlaneLogResidual_contDiff : ContDiff ℝ ∞ costaPlaneLogResidual := by
  have h1 := ((costaPlaneLogCutoffDirectionCoefficient_contDiff 1).fderiv_right
    (m := ∞) (by simp)).clm_apply (contDiff_const (c := (1 : ℂ)))
  have hI := ((costaPlaneLogCutoffDirectionCoefficient_contDiff Complex.I).fderiv_right
    (m := ∞) (by simp)).clm_apply (contDiff_const (c := Complex.I))
  exact ((h1.add hI).const_smul (2 : ℝ)).sub costaPlaneLogCutoffLaplacianCoefficient_contDiff

lemma costaPlaneLogResidual_hasCompactSupport : HasCompactSupport costaPlaneLogResidual := by
  have h1 := (costaPlaneLogCutoffDirectionCoefficient_hasCompactSupport 1).fderiv_apply ℝ (1 : ℂ)
  have hI := (costaPlaneLogCutoffDirectionCoefficient_hasCompactSupport Complex.I).fderiv_apply ℝ Complex.I
  exact ((h1.add hI).mul_left (f := fun _ ↦ (2 : ℝ))).sub
    costaPlaneLogCutoffLaplacianCoefficient_hasCompactSupport

lemma costaPlaneLogResidual_integrable : Integrable costaPlaneLogResidual volume :=
  costaPlaneLogResidual_contDiff.continuous.integrable_of_hasCompactSupport
    costaPlaneLogResidual_hasCompactSupport

lemma costaPlaneLog_localization_error_integral (f : ℂ → ℝ)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    (∫ z : ℂ, costaPlaneLogPotential z * costaPlaneLogLocalizationError costaPlaneLogCutoff f z) =
      - ∫ z : ℂ, costaPlaneLogResidual z * f z := by
  let a := costaPlaneLogCutoffDirectionCoefficient
  let b := costaPlaneLogCutoffLaplacianCoefficient
  have hDa (v : ℂ) : Continuous (fun z ↦ fderiv ℝ (a v) z v) :=
    ((costaPlaneLogCutoffDirectionCoefficient_contDiff v).continuous_fderiv (by simp)).clm_apply continuous_const
  have hDf (v : ℂ) : Continuous (fun z ↦ fderiv ℝ f z v) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hiA (v : ℂ) : Integrable (fun z ↦ a v z * fderiv ℝ f z v) volume :=
    costaPlane_continuous_mul_test_integrable _ _
      (costaPlaneLogCutoffDirectionCoefficient_contDiff v).continuous (hDf v) (hfc.fderiv_apply ℝ v)
  have hiD (v : ℂ) : Integrable (fun z ↦ fderiv ℝ (a v) z v * f z) volume :=
    costaPlane_continuous_mul_test_integrable _ _ (hDa v) hf.continuous hfc
  have hiB : Integrable (fun z ↦ b z * f z) volume :=
    costaPlane_continuous_mul_test_integrable _ _
      costaPlaneLogCutoffLaplacianCoefficient_contDiff.continuous hf.continuous hfc
  have hibp (v : ℂ) : (∫ z : ℂ, a v z * fderiv ℝ f z v) =
      - ∫ z : ℂ, fderiv ℝ (a v) z v * f z :=
    costaPlane_C1_integration_by_parts _ f
      ((costaPlaneLogCutoffDirectionCoefficient_contDiff v).of_le (by simp))
      (hf.of_le (by norm_num)) hfc v
  have hE : (∫ z : ℂ, costaPlaneLogPotential z * costaPlaneLogLocalizationError costaPlaneLogCutoff f z) =
      (∫ z : ℂ, b z * f z) +
        2 * ((∫ z : ℂ, a 1 z * fderiv ℝ f z 1) +
          (∫ z : ℂ, a Complex.I z * fderiv ℝ f z Complex.I)) := by
    calc
      _ = ∫ z : ℂ, b z * f z + 2 * (a 1 z * fderiv ℝ f z 1 +
          a Complex.I z * fderiv ℝ f z Complex.I) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun z ↦ by
          dsimp [a, b, costaPlaneLogLocalizationError, costaPlaneDerivativePair,
            costaPlaneLogCutoffDirectionCoefficient, costaPlaneLogCutoffLaplacianCoefficient]
          ring)
      _ = _ := by
        erw [integral_add hiB (((hiA 1).add (hiA Complex.I)).const_mul 2),
          integral_const_mul, integral_add (hiA 1) (hiA Complex.I)]
  have hR : (∫ z : ℂ, costaPlaneLogResidual z * f z) =
      2 * ((∫ z : ℂ, fderiv ℝ (a 1) z 1 * f z) +
        (∫ z : ℂ, fderiv ℝ (a Complex.I) z Complex.I * f z)) - ∫ z : ℂ, b z * f z := by
    calc
      _ = ∫ z : ℂ, 2 * (fderiv ℝ (a 1) z 1 * f z +
          fderiv ℝ (a Complex.I) z Complex.I * f z) - b z * f z := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun z ↦ by dsimp [costaPlaneLogResidual, a, b]; ring)
      _ = _ := by
        erw [integral_sub (((hiD 1).add (hiD Complex.I)).const_mul 2) hiB,
          integral_const_mul, integral_add (hiD 1) (hiD Complex.I)]
  rw [hE, hR, hibp 1, hibp Complex.I]
  ring

lemma costaPlaneLocalizedLogPotential_distributional_laplacian (f : ℂ → ℝ)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    (∫ z : ℂ, costaPlaneLocalizedLogPotential z * laplacian f z) =
      f 0 + ∫ z : ℂ, costaPlaneLogResidual z * f z := by
  have h := costaPlaneLocalizedLogPotential_weak_identity f hf hfc
  rw [costaPlaneLog_localization_error_integral f hf hfc] at h
  linarith

lemma costaPlaneLogResidual_zero_of_cutoff_locally_constant (z : ℂ) (c : ℝ)
    (hχ : (costaPlaneLogCutoff : ℂ → ℝ) =ᶠ[𝓝 z] fun _ ↦ c) :
    costaPlaneLogResidual z = 0 := by
  have hA (v : ℂ) : costaPlaneLogCutoffDirectionCoefficient v =ᶠ[𝓝 z] 0 := by
    filter_upwards [hχ.eventuallyEq_nhds] with w hw
    have hD : fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) w = 0 := by
      rw [hw.fderiv_eq]
      simp
    simp [costaPlaneLogCutoffDirectionCoefficient, hD]
  have hD (v : ℂ) : fderiv ℝ (costaPlaneLogCutoffDirectionCoefficient v) z = 0 := by
    rw [(hA v).fderiv_eq]
    simp
  have hL : laplacian (costaPlaneLogCutoff : ℂ → ℝ) z = 0 := by
    have h := laplacian_congr_nhds hχ
    simpa only [laplacian_const, Pi.zero_apply] using h.eq_of_nhds
  simp [costaPlaneLogResidual, hD, costaPlaneLogCutoffLaplacianCoefficient, hL]

lemma costaPlaneLogResidual_zero_near_pole (z : ℂ) (hz : ‖z‖ < 1 / 8) :
    costaPlaneLogResidual z = 0 := by
  apply costaPlaneLogResidual_zero_of_cutoff_locally_constant z 1
  apply costaPlaneLogCutoff.eventuallyEq_one_of_mem_ball
  simpa only [Metric.mem_ball, dist_zero_right, costaPlaneLogCutoff] using hz

lemma costaPlaneLogResidual_zero_outside (z : ℂ) (hz : 1 / 4 < ‖z‖) :
    costaPlaneLogResidual z = 0 := by
  apply costaPlaneLogResidual_zero_of_cutoff_locally_constant z 0
  have hz' : z ∉ tsupport (costaPlaneLogCutoff : ℂ → ℝ) := by
    rw [costaPlaneLogCutoff.tsupport_eq]
    simpa only [Metric.mem_closedBall, dist_zero_right, costaPlaneLogCutoff, not_le] using hz
  exact notMem_tsupport_iff_eventuallyEq.mp hz'


lemma costaPlaneLogResidual_formula {z : ℂ} (hz : z ≠ 0) :
    costaPlaneLogResidual z = costaPlaneLogPotential z * laplacian (costaPlaneLogCutoff : ℂ → ℝ) z +
      2 * (costaPlaneLogGradient z 1 * fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) z 1 +
        costaPlaneLogGradient z Complex.I * fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) z Complex.I) := by
  have hA (v : ℂ) : fderiv ℝ (costaPlaneLogCutoffDirectionCoefficient v) z v =
      costaPlaneLogPotential z * fderiv ℝ (fun y ↦ fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) y v) z v +
        fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) z v * costaPlaneLogGradient z v := by
    unfold costaPlaneLogCutoffDirectionCoefficient
    rw [fderiv_fun_mul (costaPlaneLogPotential_hasFDerivAt hz).differentiableAt
      ((costaPlaneLogCutoff_direction_contDiff v).differentiable (by simp) z)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      costaPlaneLogPotential_fderiv hz]
  have hL := congrFun (costaPlane_C2_laplacian_direction_trace (costaPlaneLogCutoff : ℂ → ℝ)
    costaPlaneLogCutoff.contDiff) z
  unfold costaPlaneLogResidual costaPlaneLogCutoffLaplacianCoefficient
  rw [hA 1, hA Complex.I, hL]
  ring

lemma costaPlaneLogResidual_integral : (∫ z : ℂ, costaPlaneLogResidual z) = -1 := by
  let b : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb0 : b (0 : ℂ) = 1 := b.one_of_mem_closedBall (by
    simp only [Metric.mem_closedBall, dist_self]
    exact b.rIn_pos.le)
  have hb1 (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) : b z = 1 := by
    apply b.one_of_mem_closedBall
    simp only [Metric.mem_closedBall, dist_zero_right]
    change ‖z‖ ≤ 1 / 2
    linarith
  have hLb (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) : laplacian (b : ℂ → ℝ) z = 0 := by
    have he := b.eventuallyEq_one_of_mem_ball (x := z) (by
      simp only [Metric.mem_ball, dist_zero_right]
      change ‖z‖ < 1 / 2
      linarith)
    have h := laplacian_congr_nhds he
    change laplacian (b : ℂ → ℝ) =ᶠ[𝓝 z] laplacian (fun _ : ℂ ↦ (1 : ℝ)) at h
    simpa only [laplacian_const, Pi.zero_apply] using h.eq_of_nhds
  have hLeft : (∫ z : ℂ, costaPlaneLocalizedLogPotential z * laplacian (b : ℂ → ℝ) z) = 0 := by
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall (fun z ↦ by
      dsimp only [Pi.zero_apply]
      by_cases hz : ‖z‖ ≤ 1 / 4
      · rw [hLb z hz, mul_zero]
      · rw [costaPlaneLocalizedLogPotential_zero_outside z (lt_of_not_ge hz).le, zero_mul])
  have hRight : (∫ z : ℂ, costaPlaneLogResidual z * b z) = ∫ z : ℂ, costaPlaneLogResidual z := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun z ↦ by
      dsimp only
      by_cases hz : ‖z‖ ≤ 1 / 4
      · rw [hb1 z hz, mul_one]
      · rw [costaPlaneLogResidual_zero_outside z (lt_of_not_ge hz), zero_mul])
  have h := costaPlaneLocalizedLogPotential_distributional_laplacian (b : ℂ → ℝ)
    b.contDiff b.hasCompactSupport
  rw [hLeft, hRight, hb0] at h
  linarith

end SteklovLean.Costa
