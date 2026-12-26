module

public import SteklovLean.Costa.CutoffCompensatedHessianLimit
public import SteklovLean.Costa.HolderHessianNearField

@[expose] public section

/-! A genuine uniform logarithmic density approximate identity for bounded Holder data. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology ContDiff NNReal

set_option backward.isDefEq.respectTransparency false in
local instance costaUniformDensityHessianNormedGroup : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
local instance costaUniformDensityHessianNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

def costaPlaneLogDensityModulus (α D B : ℝ) (z : ℂ) : ℝ := min (D * ‖z‖ ^ α) B

lemma costaPlaneLogDensityModulus_continuous (α D B : ℝ) (hα : 0 < α) :
    Continuous (costaPlaneLogDensityModulus α D B) :=
  (continuous_const.mul ((Real.continuous_rpow_const hα.le).comp continuous_norm)).min continuous_const

lemma costaPlaneLogDensityModulus_norm_bound (α D B : ℝ) (hD : 0 ≤ D) (hB : 0 ≤ B) (z : ℂ) :
    ‖costaPlaneLogDensityModulus α D B z‖ ≤ B := by
  have hn : 0 ≤ costaPlaneLogDensityModulus α D B z := by
    unfold costaPlaneLogDensityModulus
    exact le_min (by positivity) hB
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact min_le_right _ _

def costaPlaneLogDensityModulusError (α D B t : ℝ) : ℝ :=
  ∫ z : ℂ, costaPlaneLogDensity t z * costaPlaneLogDensityModulus α D B z

lemma costaPlaneLogDensityModulusError_tendsto (α D B : ℝ)
    (hα : 0 < α) (hD : 0 ≤ D) (hB : 0 ≤ B) :
    Tendsto (fun t : ℝ ↦ costaPlaneLogDensityModulusError α D B t) (𝓝[>] 0) (𝓝 0) := by
  have h := costaPlaneLogDensity_integral_bounded_test_tendsto _
    (costaPlaneLogDensityModulus_continuous α D B hα) B
    (costaPlaneLogDensityModulus_norm_bound α D B hD hB)
  simpa only [costaPlaneLogDensityModulusError, costaPlaneLogDensityModulus, norm_zero,
    Real.zero_rpow hα.ne', mul_zero, min_eq_left hB] using h

lemma costaPlaneLogCutoff_function_bound (f : ℂ → ℝ) (M : ℝ) (hMf : ∀ x, |f x| ≤ M) (x z : ℂ) :
    |costaPlaneLogCutoff z * f (x-z)| ≤ M := by
  rw [abs_mul]
  calc
    _ ≤ 1 * |f (x-z)| := mul_le_mul_of_nonneg_right
      (by simpa only [← Real.norm_eq_abs] using costaPlaneLogCutoff_norm_le_one z) (abs_nonneg _)
    _ ≤ M := by simpa only [one_mul] using hMf (x-z)

lemma costaPlaneLogCutoff_density_test_integrable (f : ℂ → ℝ) (hf : Continuous f)
    (M : ℝ) (hMf : ∀ x, |f x| ≤ M) (x : ℂ) (t : ℝ) (ht : 0 < t) :
    Integrable (fun z : ℂ ↦ costaPlaneLogDensity t z * (costaPlaneLogCutoff z * f (x-z))) volume := by
  have hc : Continuous (fun z : ℂ ↦ costaPlaneLogCutoff z * f (x-z)) :=
    (costaPlaneLogCutoff.contDiff (n := 2)).continuous.mul (hf.comp (continuous_const.sub continuous_id))
  exact (costaPlaneLogDensity_integrable t ht).mul_bdd hc.aestronglyMeasurable
    (Eventually.of_forall (fun z ↦ by simpa only [Real.norm_eq_abs] using
      costaPlaneLogCutoff_function_bound f M hMf x z))

lemma costaPlaneLogCutoff_density_norm_sub_le (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα : 0 < α) (hf : HolderWith C α f) (M : ℝ) (hM : 0 ≤ M) (hMf : ∀ x, |f x| ≤ M)
    (x : ℂ) (t : ℝ) (ht : 0 < t) :
    ‖(∫ z : ℂ, costaPlaneLogDensity t z * (costaPlaneLogCutoff z * f (x-z))) - f x‖ ≤
      costaPlaneLogDensityModulusError α ((C : ℝ) + ((1/8 : ℝ) ^ (α : ℝ))⁻¹ * M) (2*M) t := by
  let D := (C : ℝ) + ((1/8 : ℝ) ^ (α : ℝ))⁻¹ * M
  have ha : 0 < (α : ℝ) := by exact_mod_cast hα
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hi := costaPlaneLogCutoff_density_test_integrable f (hf.continuous hα) M hMf x t ht
  have hj := (costaPlaneLogDensity_integrable t ht).mul_const (f x)
  have hm := (costaPlaneLogDensity_integrable t ht).mul_bdd
    (costaPlaneLogDensityModulus_continuous α D (2*M) ha).aestronglyMeasurable
    (Eventually.of_forall (costaPlaneLogDensityModulus_norm_bound α D (2*M) hD (by positivity)))
  have he : f x = ∫ z : ℂ, costaPlaneLogDensity t z * f x := by
    rw [integral_mul_const, costaPlaneLogDensity_integral t ht, one_mul]
  conv_lhs => rw [he]
  rw [← integral_sub hi hj]
  apply norm_integral_le_of_norm_le hm
  filter_upwards [] with z
  rw [← mul_sub, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (costaPlaneLogDensity_nonneg t ht.le z)]
  apply mul_le_mul_of_nonneg_left _ (costaPlaneLogDensity_nonneg t ht.le z)
  apply le_min
  · exact costaPlaneLogCutoff_holder_compensation_bound f α C hα hf M hM hMf x z
  · change |costaPlaneLogCutoff z * f (x-z)-f x| ≤ 2*M
    have h := abs_sub_le (costaPlaneLogCutoff z * f (x-z)) 0 (f x)
    simp only [sub_zero, zero_sub, abs_neg] at h
    linarith [costaPlaneLogCutoff_function_bound f M hMf x z, hMf x]

lemma costaPlaneLogCutoff_density_tendstoUniformly (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα : 0 < α) (hf : HolderWith C α f) (M : ℝ) (hM : 0 ≤ M) (hMf : ∀ x, |f x| ≤ M) :
    TendstoUniformly (fun t : ℝ ↦ fun x : ℂ ↦ ∫ z : ℂ,
      costaPlaneLogDensity t z * (costaPlaneLogCutoff z * f (x-z))) f (𝓝[>] 0) := by
  have ha : 0 < (α : ℝ) := by exact_mod_cast hα
  have h := costaPlaneLogDensityModulusError_tendsto α
    ((C : ℝ) + ((1/8 : ℝ) ^ (α : ℝ))⁻¹ * M) (2*M) ha (by positivity) (by positivity)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp h).2 ε hε] with t ht hb
  intro x
  have hh := (costaPlaneLogCutoff_density_norm_sub_le f α C hα hf M hM hMf x t ht).trans_lt hb
  simpa only [dist_eq_norm, norm_sub_rev] using hh

set_option backward.isDefEq.respectTransparency false in
def costaPlaneLogEuclideanForm : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) := innerSL ℝ

lemma costaPlaneLogCutoff_isotropic_integral_eq (f : ℂ → ℝ) (x : ℂ) (t : ℝ) :
    (∫ z : ℂ, (costaPlaneLogCutoff z * f (x-z)) •
      (costaPlaneRegularizedLogHessian t z - costaPlaneRegularizedLogTracelessHessian t z)) =
      ((∫ z : ℂ, costaPlaneLogDensity t z * (costaPlaneLogCutoff z * f (x-z))) / 2) •
        costaPlaneLogEuclideanForm := by
  have he : (fun z : ℂ ↦ (costaPlaneLogCutoff z * f (x-z)) •
      (costaPlaneRegularizedLogHessian t z - costaPlaneRegularizedLogTracelessHessian t z)) =
      (fun z : ℂ ↦ (costaPlaneLogDensity t z * (costaPlaneLogCutoff z * f (x-z)) / 2) •
        costaPlaneLogEuclideanForm) := by
    funext z
    unfold costaPlaneRegularizedLogTracelessHessian costaPlaneLogEuclideanForm
    rw [sub_sub_cancel, smul_smul]
    congr 1
    ring
  rw [he, integral_smul_const, integral_div]

lemma costaPlaneLogCutoff_isotropic_tendstoUniformly (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα : 0 < α) (hf : HolderWith C α f) (M : ℝ) (hM : 0 ≤ M) (hMf : ∀ x, |f x| ≤ M) :
    TendstoUniformly (fun t : ℝ ↦ fun x : ℂ ↦ ∫ z : ℂ,
      (costaPlaneLogCutoff z * f (x-z)) •
        (costaPlaneRegularizedLogHessian t z - costaPlaneRegularizedLogTracelessHessian t z))
      (fun x : ℂ ↦ (f x / 2) • costaPlaneLogEuclideanForm) (𝓝[>] 0) := by
  let L : ℝ →L[ℝ] (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) :=
    (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ ℝ).smulRight costaPlaneLogEuclideanForm
  have hL (a : ℝ) : L a = (a / 2) • costaPlaneLogEuclideanForm := by
    simp [L, ContinuousLinearMap.smulRight_apply, smul_smul, div_eq_mul_inv, mul_comm]
  have h := L.uniformContinuous.comp_tendstoUniformly
    (costaPlaneLogCutoff_density_tendstoUniformly f α C hα hf M hM hMf)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformly_iff.mp h) ε hε] with t ht
  intro x
  rw [costaPlaneLogCutoff_isotropic_integral_eq]
  simpa only [Function.comp_apply, hL] using ht x

lemma costaTorusLogCutoff_isotropic_tendstoUniformly
    (f : C(CostaParameterTorus, ℝ)) (α C : ℝ≥0) (hα : 0 < α) (hf : HolderWith C α f) :
    TendstoUniformly (fun t : ℝ ↦ fun x : ℂ ↦ ∫ z : ℂ,
      (costaPlaneLogCutoff z * f (costaTorusProjection (x-z))) •
        (costaPlaneRegularizedLogHessian t z - costaPlaneRegularizedLogTracelessHessian t z))
      (fun x : ℂ ↦ (f (costaTorusProjection x) / 2) • costaPlaneLogEuclideanForm) (𝓝[>] 0) := by
  exact costaPlaneLogCutoff_isotropic_tendstoUniformly (f ∘ costaTorusProjection) α C hα
    (costaTorusHolder_cover f α C hf) ‖f‖ (norm_nonneg _)
    (fun x ↦ by simpa only [Function.comp_apply, ← Real.norm_eq_abs] using f.norm_coe_le_norm (costaTorusProjection x))


lemma costaPlaneLogCutoff_isotropic_integrable (f : ℂ → ℝ) (hf : Continuous f)
    (M : ℝ) (hMf : ∀ x, |f x| ≤ M) (x : ℂ) (t : ℝ) (ht : 0 < t) :
    Integrable (fun z : ℂ ↦ (costaPlaneLogCutoff z * f (x-z)) •
      (costaPlaneRegularizedLogHessian t z - costaPlaneRegularizedLogTracelessHessian t z)) volume := by
  have hi := ((costaPlaneLogCutoff_density_test_integrable f hf M hMf x t ht).div_const 2).smul_const
    costaPlaneLogEuclideanForm
  apply hi.congr
  filter_upwards [] with z
  symm
  unfold costaPlaneRegularizedLogTracelessHessian costaPlaneLogEuclideanForm
  rw [sub_sub_cancel, smul_smul]
  congr 1
  ring

end SteklovLean.Costa
