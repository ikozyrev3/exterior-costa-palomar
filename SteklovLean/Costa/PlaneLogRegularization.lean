module

public import SteklovLean.Costa.PlaneLogIntegrability

@[expose] public section

/-! Smooth regularizations of the actual plane logarithmic potential.
The distributional limit identity is a separate integration argument. -/
noncomputable section
namespace SteklovLean.Costa
open InnerProductSpace Laplacian Filter MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff

def costaPlaneRegularizedLogPotential (t : ℝ) (z : ℂ) : ℝ :=
  (4 * Real.pi)⁻¹ * Real.log (t + ‖z‖ ^ 2)

def costaPlaneRegularizedLogGradient (t : ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (2 * Real.pi)⁻¹ • ((t + ‖z‖ ^ 2)⁻¹ • innerSL ℝ z)

lemma costaPlaneRegularizedLogPotential_contDiff (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ ∞ (costaPlaneRegularizedLogPotential t) := by
  have h : ContDiff ℝ ∞ (fun z : ℂ ↦ t + ‖z‖ ^ 2) :=
    contDiff_const.add (contDiff_id.norm_sq ℝ)
  exact (h.log (fun z ↦ ne_of_gt (add_pos_of_pos_of_nonneg ht (sq_nonneg ‖z‖)))).const_smul ((4 * Real.pi)⁻¹)

lemma costaPlaneRegularizedLogPotential_hasFDerivAt (t : ℝ) (ht : 0 < t) (z : ℂ) :
    HasFDerivAt (costaPlaneRegularizedLogPotential t) (costaPlaneRegularizedLogGradient t z) z := by
  have hs : t + ‖z‖ ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg ht (sq_nonneg ‖z‖))
  have h := (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add t).log hs).const_smul
    ((4 * Real.pi)⁻¹)
  convert! h using 1
  ext v
  simp [costaPlaneRegularizedLogGradient, smul_eq_mul, innerSL_apply_apply]
  field_simp <;> ring

lemma costaPlaneRegularizedLogPotential_fderiv (t : ℝ) (ht : 0 < t) :
    fderiv ℝ (costaPlaneRegularizedLogPotential t) = costaPlaneRegularizedLogGradient t :=
  funext (fun z ↦ (costaPlaneRegularizedLogPotential_hasFDerivAt t ht z).fderiv)

set_option synthInstance.maxHeartbeats 120000 in
lemma costaPlaneRegularizedLogHessian_apply (t : ℝ) (ht : 0 < t) (z v w : ℂ) :
    fderiv ℝ (costaPlaneRegularizedLogGradient t) z v w = (2 * Real.pi)⁻¹ *
      ((t + ‖z‖ ^ 2)⁻¹ * inner ℝ v w -
        2 * (t + ‖z‖ ^ 2)⁻¹ ^ 2 * inner ℝ z v * inner ℝ z w) := by
  have hs : t + ‖z‖ ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg ht (sq_nonneg ‖z‖))
  have hg := (hasDerivAt_inv hs).comp_hasFDerivAt z
    ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add t)
  have h := (hg.smul (innerSL ℝ).hasFDerivAt).const_smul ((2 * Real.pi)⁻¹)
  have he := congrArg (fun D : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) ↦ D v w) h.fderiv
  change fderiv ℝ (costaPlaneRegularizedLogGradient t) z v w = _ at he
  rw [he]
  simp [innerSL, ContinuousLinearMap.smulRight_apply, smul_eq_mul, inv_pow]
  ring

lemma costaPlaneRegularizedLogPotential_laplacian (t : ℝ) (ht : 0 < t) (z : ℂ) :
    laplacian (costaPlaneRegularizedLogPotential t) z =
      Real.pi⁻¹ * t / (t + ‖z‖ ^ 2) ^ 2 := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv,
    bilinearIteratedFDerivTwo, ContinuousLinearMap.toLinearMap₁₂_apply]
  rw [costaPlaneRegularizedLogPotential_fderiv t ht]
  change fderiv ℝ (costaPlaneRegularizedLogGradient t) z 1 1 +
    fderiv ℝ (costaPlaneRegularizedLogGradient t) z Complex.I Complex.I = _
  rw [costaPlaneRegularizedLogHessian_apply t ht, costaPlaneRegularizedLogHessian_apply t ht]
  have hs : t + ‖z‖ ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg ht (sq_nonneg ‖z‖))
  simp [Complex.inner, Complex.sq_norm, Complex.normSq_apply]
  field_simp <;> ring

lemma costaPlaneRegularizedLogPotential_tendsto {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun t : ℝ ↦ costaPlaneRegularizedLogPotential t z) (𝓝[>] 0)
      (𝓝 (costaPlaneLogPotential z)) := by
  have hs : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hc : ContinuousAt (fun t : ℝ ↦ t + ‖z‖ ^ 2) 0 :=
    continuousAt_id.add continuousAt_const
  have h := (hc.log (by simpa only [zero_add] using hs)).const_mul ((4 * Real.pi)⁻¹)
  simpa only [costaPlaneRegularizedLogPotential, costaPlaneLogPotential, zero_add] using
    h.tendsto.mono_left nhdsWithin_le_nhds

lemma costaPlaneRegularizedLogPotential_norm_bound (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    {z : ℂ} (hz : z ≠ 0) :
    ‖costaPlaneRegularizedLogPotential t z‖ ≤
      ‖costaPlaneLogPotential z‖ + (4 * Real.pi)⁻¹ * (1 + ‖z‖ ^ 2) := by
  have hc : 0 ≤ (4 * Real.pi)⁻¹ := (inv_pos.mpr (by positivity)).le
  have hs : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hlo : costaPlaneLogPotential z ≤ costaPlaneRegularizedLogPotential t z := by
    apply mul_le_mul_of_nonneg_left _ hc
    exact Real.log_le_log hs (by linarith)
  have hhi : costaPlaneRegularizedLogPotential t z ≤ (4 * Real.pi)⁻¹ * (1 + ‖z‖ ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hc
    exact (Real.log_le_self (by positivity)).trans (by linarith)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [(show -‖costaPlaneLogPotential z‖ ≤ costaPlaneLogPotential z from by
      simpa only [Real.norm_eq_abs] using neg_abs_le (costaPlaneLogPotential z)), mul_nonneg hc
      (show 0 ≤ 1 + ‖z‖ ^ 2 by positivity)]
  · linarith [norm_nonneg (costaPlaneLogPotential z)]

lemma costaPlaneRegularizedLogPotential_integral_test_tendsto (f : ℂ → ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (fun t : ℝ ↦ ∫ z : ℂ, costaPlaneRegularizedLogPotential t z * f z)
      (𝓝[>] 0) (𝓝 (∫ z : ℂ, costaPlaneLogPotential z * f z)) := by
  have hb : LocallyIntegrable (fun z : ℂ ↦ ‖costaPlaneLogPotential z‖ +
      (4 * Real.pi)⁻¹ * (1 + ‖z‖ ^ 2)) volume := by
    have hn : LocallyIntegrable (fun z : ℂ ↦ ‖costaPlaneLogPotential z‖) volume := by
      rw [← locallyIntegrableOn_univ]
      exact (costaPlaneLogPotential_locallyIntegrable.locallyIntegrableOn Set.univ).norm
    apply hn.add
    apply Continuous.locallyIntegrable
    fun_prop
  have hbi := hb.integrable_smul_right_of_hasCompactSupport hf.norm hfc.norm
  have hne : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by simp [ae_iff, measure_singleton]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z : ℂ ↦ (‖costaPlaneLogPotential z‖ + (4 * Real.pi)⁻¹ * (1 + ‖z‖ ^ 2)) * ‖f z‖)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((costaPlaneRegularizedLogPotential_contDiff t ht).continuous.mul hf).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht ht1
    filter_upwards [hne] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (costaPlaneRegularizedLogPotential_norm_bound t ht ht1.le hz)
      (norm_nonneg (f z))
  · simpa only [smul_eq_mul] using hbi
  · filter_upwards [hne] with z hz
    exact (costaPlaneRegularizedLogPotential_tendsto hz).mul_const (f z)

lemma costaPlaneRegularizedLogPotential_integral_laplacian_test_tendsto (f : ℂ → ℝ)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    Tendsto (fun t : ℝ ↦ ∫ z : ℂ, costaPlaneRegularizedLogPotential t z * laplacian f z)
      (𝓝[>] 0) (𝓝 (∫ z : ℂ, costaPlaneLogPotential z * laplacian f z)) :=
  costaPlaneRegularizedLogPotential_integral_test_tendsto (laplacian f)
    (costaPlane_C2_laplacian_continuous f hf) (costaPlane_laplacian_hasCompactSupport f hfc)

end SteklovLean.Costa
