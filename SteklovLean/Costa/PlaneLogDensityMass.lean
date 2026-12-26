module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Costa.PlaneGreenIntegration

@[expose] public section

/-! Exact Lebesgue mass, approximate identity, and the plane distributional logarithmic Laplacian. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter Set
open scoped Topology

def costaPlaneLogDensity (t : ℝ) (z : ℂ) : ℝ :=
  Real.pi⁻¹ * t / (t + ‖z‖ ^ 2) ^ 2

def costaPlaneLogRadialPrimitive (t r : ℝ) : ℝ :=
  -(Real.pi⁻¹ * t / 2) * (t + r ^ 2)⁻¹

lemma costaPlaneLogDensity_nonneg (t : ℝ) (ht : 0 ≤ t) (z : ℂ) :
    0 ≤ costaPlaneLogDensity t z := by
  unfold costaPlaneLogDensity
  positivity


lemma costaPlaneLogRadialPrimitive_hasDerivAt (t : ℝ) (ht : 0 < t) (r : ℝ) :
    HasDerivAt (costaPlaneLogRadialPrimitive t)
      (r * (Real.pi⁻¹ * t / (t + r ^ 2) ^ 2)) r := by
  have hs : t + r ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg ht (sq_nonneg r))
  have h := (((hasDerivAt_id r).pow 2).const_add t).inv hs
  convert! h.const_mul (-(Real.pi⁻¹ * t / 2)) using 1
  simp only [Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, mul_one]
  field_simp <;> ring

lemma costaPlaneLogRadialPrimitive_tendsto (t : ℝ) :
    Tendsto (costaPlaneLogRadialPrimitive t) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ ↦ (t + r ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop t (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)))
  simpa only [costaPlaneLogRadialPrimitive, mul_zero] using! h.const_mul (-(Real.pi⁻¹ * t / 2))

lemma costaPlaneLogDensity_radial_integrable (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun r : ℝ ↦ r * (Real.pi⁻¹ * t / (t + r ^ 2) ^ 2)) (Ioi 0) := by
  apply integrableOn_Ioi_deriv_of_nonneg'
    (fun r _ ↦ costaPlaneLogRadialPrimitive_hasDerivAt t ht r)
    (fun r hr ↦ mul_nonneg hr.le (by positivity)) (costaPlaneLogRadialPrimitive_tendsto t)

lemma costaPlaneLogDensity_radial_integral (t : ℝ) (ht : 0 < t) :
    (∫ r : ℝ in Ioi 0, r * (Real.pi⁻¹ * t / (t + r ^ 2) ^ 2)) = Real.pi⁻¹ / 2 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun r _ ↦ costaPlaneLogRadialPrimitive_hasDerivAt t ht r)
    (fun r hr ↦ mul_nonneg hr.le (by positivity)) (costaPlaneLogRadialPrimitive_tendsto t)]
  simp only [costaPlaneLogRadialPrimitive, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_sub]
  field_simp

lemma costaPlaneLogDensity_integrable (t : ℝ) (ht : 0 < t) :
    Integrable (costaPlaneLogDensity t) volume := by
  change Integrable (fun z : ℂ ↦ (fun r : ℝ ↦ Real.pi⁻¹ * t / (t + r ^ 2) ^ 2) ‖z‖) volume
  apply (integrable_fun_norm_addHaar (E := ℂ) volume
    (f := fun r : ℝ ↦ Real.pi⁻¹ * t / (t + r ^ 2) ^ 2)).mpr
  simpa only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul] using
    costaPlaneLogDensity_radial_integrable t ht

lemma costaPlaneLogDensity_integral (t : ℝ) (ht : 0 < t) :
    (∫ z : ℂ, costaPlaneLogDensity t z) = 1 := by
  rw [show costaPlaneLogDensity t = (fun z : ℂ ↦
    (fun r : ℝ ↦ Real.pi⁻¹ * t / (t + r ^ 2) ^ 2) ‖z‖) from rfl,
    integral_fun_norm_addHaar volume]
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
  rw [costaPlaneLogDensity_radial_integral t ht]
  simp [Measure.real, Complex.volume_ball]
  field_simp

lemma costaPlaneLogDensity_scaling (s : ℝ) (hs : s ≠ 0) (z : ℂ) :
    s ^ 2 * costaPlaneLogDensity (s ^ 2) (s • z) = costaPlaneLogDensity 1 z := by
  have hd : 1 + ‖z‖ ^ 2 ≠ 0 := ne_of_gt (by positivity)
  unfold costaPlaneLogDensity
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp

lemma costaPlaneLogDensity_integral_scaling (s : ℝ) (hs : 0 < s) (f : ℂ → ℝ) :
    (∫ z : ℂ, costaPlaneLogDensity (s ^ 2) z * f z) =
      ∫ z : ℂ, costaPlaneLogDensity 1 z * f (s • z) := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
    (fun z ↦ costaPlaneLogDensity (s ^ 2) z * f z) s (hR := hs.le)
  simp only [Complex.finrank_real_complex, smul_eq_mul] at h
  calc
    _ = s ^ 2 * (∫ z : ℂ, costaPlaneLogDensity (s ^ 2) (s • z) * f (s • z)) := by
      rw [h]
      field_simp
    _ = ∫ z : ℂ, s ^ 2 * (costaPlaneLogDensity (s ^ 2) (s • z) * f (s • z)) :=
      (integral_const_mul _ _).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun z ↦ by
        change s ^ 2 * (costaPlaneLogDensity (s ^ 2) (s • z) * f (s • z)) = _
        rw [← mul_assoc, costaPlaneLogDensity_scaling s hs.ne' z])

lemma costaPlaneLogDensity_integral_test_squared_tendsto (f : ℂ → ℝ)
    (hf : Continuous f) (M : ℝ) (hM : ∀ z, ‖f z‖ ≤ M) :
    Tendsto (fun s : ℝ ↦ ∫ z : ℂ, costaPlaneLogDensity (s ^ 2) z * f z)
      (𝓝[>] 0) (𝓝 (f 0)) := by
  have hd := costaPlaneLogDensity_integrable 1 zero_lt_one
  have hlim : Tendsto (fun s : ℝ ↦ ∫ z : ℂ, costaPlaneLogDensity 1 z * f (s • z))
      (𝓝[>] 0) (𝓝 (∫ z : ℂ, costaPlaneLogDensity 1 z * f 0)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z ↦ costaPlaneLogDensity 1 z * M)
    · apply Eventually.of_forall
      intro s
      have hc : Continuous (fun z : ℂ ↦ f (s • z)) := hf.comp (continuous_id.const_smul s)
      exact hd.aestronglyMeasurable.mul hc.aestronglyMeasurable
    · exact Eventually.of_forall (fun s ↦ Eventually.of_forall (fun z ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (costaPlaneLogDensity_nonneg 1 zero_le_one z)]
        exact mul_le_mul_of_nonneg_left (hM (s • z)) (costaPlaneLogDensity_nonneg 1 zero_le_one z)))
    · exact hd.mul_const M
    · apply Eventually.of_forall
      intro z
      have hs : Tendsto (fun s : ℝ ↦ s • z) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
        have hc : Continuous (fun s : ℝ ↦ s • z) := continuous_id.smul continuous_const
        simpa only [zero_smul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.mul (hf.continuousAt.tendsto.comp hs)
  have heq : (∫ z : ℂ, costaPlaneLogDensity 1 z * f 0) = f 0 := by
    rw [integral_mul_const, costaPlaneLogDensity_integral 1 zero_lt_one, one_mul]
  rw [heq] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (costaPlaneLogDensity_integral_scaling s hs f).symm

lemma costaPlaneLogDensity_integral_bounded_test_tendsto (f : ℂ → ℝ)
    (hf : Continuous f) (M : ℝ) (hM : ∀ z, ‖f z‖ ≤ M) :
    Tendsto (fun t : ℝ ↦ ∫ z : ℂ, costaPlaneLogDensity t z * f z)
      (𝓝[>] 0) (𝓝 (f 0)) := by
  have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.sqrt_pos.mpr ht
  have h := (costaPlaneLogDensity_integral_test_squared_tendsto f hf M hM).comp hs
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (∫ z : ℂ, costaPlaneLogDensity ((Real.sqrt t) ^ 2) z * f z) = _
  rw [Real.sq_sqrt ht.le]

lemma costaPlaneLogDensity_integral_compact_test_tendsto (f : ℂ → ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (fun t : ℝ ↦ ∫ z : ℂ, costaPlaneLogDensity t z * f z)
      (𝓝[>] 0) (𝓝 (f 0)) := by
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuousOn hf.continuousOn
  apply costaPlaneLogDensity_integral_bounded_test_tendsto f hf |M|
  intro z
  by_cases hz : z ∈ tsupport f
  · exact (hM z hz).trans (le_abs_self M)
  · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
    exact abs_nonneg M

lemma costaPlaneLogPotential_distributional_laplacian (f : ℂ → ℝ)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    (∫ z : ℂ, costaPlaneLogPotential z * Laplacian.laplacian f z) = f 0 := by
  have h1 := costaPlaneRegularizedLogDensity_integral_test_tendsto f hf hfc
  have h2 := costaPlaneLogDensity_integral_compact_test_tendsto f hf.continuous hfc
  exact tendsto_nhds_unique h1 h2

end SteklovLean.Costa
