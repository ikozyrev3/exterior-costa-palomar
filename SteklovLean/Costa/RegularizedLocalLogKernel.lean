module

public import SteklovLean.Costa.TorusKernelConvolutionDerivative

@[expose] public section

/-! Genuine smooth local logarithmic kernels and their periodic convolutions. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter Manifold
open scoped Topology ContDiff Convolution

def costaPlaneRegularizedLocalLogPotential (t : ℝ) (z : ℂ) : ℝ :=
  costaPlaneLogCutoff z * costaPlaneRegularizedLogPotential t z

lemma costaPlaneRegularizedLocalLogPotential_contDiff (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ ∞ (costaPlaneRegularizedLocalLogPotential t) :=
  (costaPlaneLogCutoff.contDiff (n := (⊤ : ℕ∞))).mul (costaPlaneRegularizedLogPotential_contDiff t ht)

lemma costaPlaneRegularizedLocalLogPotential_hasCompactSupport (t : ℝ) :
    HasCompactSupport (costaPlaneRegularizedLocalLogPotential t) := costaPlaneLogCutoff.hasCompactSupport.mul_right

lemma costaPlaneRegularizedLocalLogPotential_zero_outside (t : ℝ) (z : ℂ) (hz : 1 / 4 < ‖z‖) :
    costaPlaneRegularizedLocalLogPotential t z = 0 := by
  have hχ : costaPlaneLogCutoff z = 0 := costaPlaneLogCutoff.zero_of_le_dist (by
    simpa only [costaPlaneLogCutoff, dist_zero_right] using hz.le)
  simp [costaPlaneRegularizedLocalLogPotential, hχ]

lemma costaPlaneRegularizedLocalLogPotential_integrable (t : ℝ) (ht : 0 < t) :
    Integrable (costaPlaneRegularizedLocalLogPotential t) volume :=
  (costaPlaneRegularizedLocalLogPotential_contDiff t ht).continuous.integrable_of_hasCompactSupport
    (costaPlaneRegularizedLocalLogPotential_hasCompactSupport t)

def costaTorusRegularizedLocalLogPotential (t : ℝ) : CostaParameterTorus → ℝ :=
  costaTorusPeriodization (costaPlaneRegularizedLocalLogPotential t)

lemma costaTorusRegularizedLocalLogPotential_continuous (t : ℝ) (ht : 0 < t) :
    Continuous (costaTorusRegularizedLocalLogPotential t) :=
  costaTorusPeriodization_continuous _ (costaPlaneRegularizedLocalLogPotential_hasCompactSupport t)
    (costaPlaneRegularizedLocalLogPotential_contDiff t ht)

lemma costaTorusRegularizedLocalLogPotential_cover_contDiff (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ ∞ (costaTorusRegularizedLocalLogPotential t ∘ costaTorusProjection) :=
  costaLatticePeriodization_contDiff _ (costaPlaneRegularizedLocalLogPotential_hasCompactSupport t)
    (costaPlaneRegularizedLocalLogPotential_contDiff t ht)

def costaRegularizedLocalLogKernel (t : ℝ) (ht : 0 < t) : C(CostaParameterTorus, ℝ) :=
  ⟨costaTorusRegularizedLocalLogPotential t, costaTorusRegularizedLocalLogPotential_continuous t ht⟩

def costaRegularizedLocalLogConvolution (f : C(CostaParameterTorus, ℝ)) (t : ℝ) (ht : 0 < t) :
    C(CostaParameterTorus, ℝ) := costaTorusKernelConvolution f (costaRegularizedLocalLogKernel t ht)

lemma costaRegularizedLocalLogConvolution_cover_C2 (f : C(CostaParameterTorus, ℝ))
    (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ 2 (costaRegularizedLocalLogConvolution f t ht ∘ costaTorusProjection) :=
  costaTorusKernelConvolution_cover_C2 f (costaRegularizedLocalLogKernel t ht)
    ((costaTorusRegularizedLocalLogPotential_cover_contDiff t ht).of_le (by simp))

lemma costaRegularizedLocalLogConvolution_plane_integral (f : C(CostaParameterTorus, ℝ))
    (t : ℝ) (ht : 0 < t) (q : CostaParameterTorus) :
    costaRegularizedLocalLogConvolution f t ht q =
      ∫ z : ℂ, costaPlaneRegularizedLocalLogPotential t z * f (q-costaTorusProjection z) := by
  change (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, costaTorusHaarProbability]
    costaRegularizedLocalLogKernel t ht) q = _
  rw [MeasureTheory.convolution_eq_swap]
  have he : (∫ s, f (q-s) • costaTorusRegularizedLocalLogPotential t s ∂costaTorusHaarProbability) =
      ∫ s, costaTorusRegularizedLocalLogPotential t s * f (q-s) ∂costaTorusHaarProbability := by
    apply integral_congr_ae
    filter_upwards [] with s
    exact mul_comm _ _
  change (∫ s, f (q-s) • costaTorusRegularizedLocalLogPotential t s ∂costaTorusHaarProbability) = _
  rw [he]
  exact costaTorusPeriodization_integral_pair_small_support _
    (costaPlaneRegularizedLocalLogPotential_zero_outside t) (fun s ↦ f (q-s))

lemma costaPlaneRegularizedLocalLogPotential_norm_sub_integral_tendsto :
    Tendsto (fun t : ℝ ↦ ∫ z : ℂ,
      ‖costaPlaneRegularizedLocalLogPotential t z - costaPlaneLocalizedLogPotential z‖)
      (𝓝[>] 0) (𝓝 0) := by
  have hn : LocallyIntegrable (fun z : ℂ ↦ ‖costaPlaneLogPotential z‖) volume := by
    rw [← locallyIntegrableOn_univ]
    exact (costaPlaneLogPotential_locallyIntegrable.locallyIntegrableOn Set.univ).norm
  have hc : Continuous (fun z : ℂ ↦ (4 * Real.pi)⁻¹ * (1 + ‖z‖ ^ 2)) := by fun_prop
  have hb := (hn.add hn).add hc.locallyIntegrable
  have hχ : Continuous (costaPlaneLogCutoff : ℂ → ℝ) :=
    (costaPlaneLogCutoff.contDiff (n := (⊤ : ℕ∞))).continuous
  have hbi := hb.integrable_smul_right_of_hasCompactSupport hχ.norm costaPlaneLogCutoff.hasCompactSupport.norm
  have hne : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by simp [ae_iff, measure_singleton]
  have hlim : Tendsto (fun t : ℝ ↦ ∫ z : ℂ,
      ‖costaPlaneRegularizedLocalLogPotential t z - costaPlaneLocalizedLogPotential z‖)
      (𝓝[>] 0) (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z : ℂ ↦ (‖costaPlaneLogPotential z‖ + ‖costaPlaneLogPotential z‖ +
        (4 * Real.pi)⁻¹ * (1 + ‖z‖ ^ 2)) * ‖costaPlaneLogCutoff z‖)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ((costaPlaneRegularizedLocalLogPotential_integrable t ht).sub
        costaPlaneLocalizedLogPotential_integrable).norm.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht ht1
      filter_upwards [hne] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have he : costaPlaneRegularizedLocalLogPotential t z - costaPlaneLocalizedLogPotential z =
          costaPlaneLogCutoff z * (costaPlaneRegularizedLogPotential t z - costaPlaneLogPotential z) := by
        unfold costaPlaneRegularizedLocalLogPotential costaPlaneLocalizedLogPotential
        ring
      rw [he, norm_mul]
      calc
        _ ≤ ‖costaPlaneLogCutoff z‖ *
            (‖costaPlaneRegularizedLogPotential t z‖ + ‖costaPlaneLogPotential z‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ _ := by
          have h := costaPlaneRegularizedLogPotential_norm_bound t ht ht1.le hz
          nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg (costaPlaneLogCutoff z))]
    · simpa only [smul_eq_mul, Pi.add_apply] using hbi
    · filter_upwards [hne] with z hz
      have hl : Tendsto (fun t : ℝ ↦ costaPlaneRegularizedLocalLogPotential t z)
          (𝓝[>] 0) (𝓝 (costaPlaneLocalizedLogPotential z)) :=
        tendsto_const_nhds.mul (costaPlaneRegularizedLogPotential_tendsto hz)
      simpa only [sub_self, norm_zero] using (hl.sub_const (costaPlaneLocalizedLogPotential z)).norm
  simpa only [integral_zero] using hlim

lemma costaRegularizedLocalLogConvolution_norm_sub_le (f : C(CostaParameterTorus, ℝ))
    (t : ℝ) (ht : 0 < t) :
    ‖costaRegularizedLocalLogConvolution f t ht - costaLocalLogConvolution f‖ ≤
      (∫ z : ℂ, ‖costaPlaneRegularizedLocalLogPotential t z - costaPlaneLocalizedLogPotential z‖) * ‖f‖ := by
  have hi := ((costaPlaneRegularizedLocalLogPotential_integrable t ht).sub
    costaPlaneLocalizedLogPotential_integrable).norm
  apply (ContinuousMap.norm_le _ (mul_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))
    (norm_nonneg f))).mpr
  intro q
  change ‖costaRegularizedLocalLogConvolution f t ht q - costaLocalLogConvolution f q‖ ≤ _
  rw [costaRegularizedLocalLogConvolution_plane_integral, costaLocalLogConvolution_plane_integral]
  have hreg : Integrable (fun z : ℂ ↦ costaPlaneRegularizedLocalLogPotential t z *
      f (q-costaTorusProjection z)) volume :=
    ((costaPlaneRegularizedLocalLogPotential_contDiff t ht).continuous.mul
      (f.continuous.comp (continuous_const.sub
        (QuotientAddGroup.continuous_mk : Continuous costaTorusProjection)))).integrable_of_hasCompactSupport
      (costaPlaneRegularizedLocalLogPotential_hasCompactSupport t).mul_right
  rw [← integral_sub hreg (costaLocalLogConvolution_plane_integrand_integrable f q), ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.mul_const ‖f‖)
  filter_upwards [] with z
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

lemma costaRegularizedLocalLogConvolution_tendsto {ι : Type*} {l : Filter ι}
    (f : C(CostaParameterTorus, ℝ)) (t : ι → ℝ) (ht : ∀ i, 0 < t i)
    (hlim : Tendsto t l (𝓝[>] 0)) :
    Tendsto (fun i ↦ costaRegularizedLocalLogConvolution f (t i) (ht i)) l
      (𝓝 (costaLocalLogConvolution f)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun i ↦ norm_nonneg _)
    (fun i ↦ costaRegularizedLocalLogConvolution_norm_sub_le f (t i) (ht i))
  simpa only [zero_mul, Function.comp_apply] using
    (costaPlaneRegularizedLocalLogPotential_norm_sub_integral_tendsto.comp hlim).mul_const ‖f‖


end SteklovLean.Costa
