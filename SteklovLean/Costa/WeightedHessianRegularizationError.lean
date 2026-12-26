module

public import SteklovLean.Costa.PlaneLogCompensatedHessian
public import SteklovLean.Costa.PlaneRadialPowerIntegral
public import SteklovLean.Costa.RegularizedLogHessian

@[expose] public section

/-! Weighted L1 control for genuine trace-free logarithmic Hessian regularization errors. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology ContDiff NNReal

set_option backward.isDefEq.respectTransparency false in
local instance costaWeightedHessianNormedGroup : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
local instance costaWeightedHessianNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

lemma costaPlaneRegularizedLogTracelessHessian_sub_norm_le
    (t : ℝ) (ht : 0 < t) {z : ℂ} (hz : z ≠ 0) :
    ‖costaPlaneRegularizedLogTracelessHessian t z - costaPlaneLogHessian z‖ ≤ ‖costaPlaneLogHessian z‖ := by
  let a := ‖z‖ ^ 4 / (t + ‖z‖ ^ 2) ^ 2
  have ha := costaPlaneRegularizedLogTracelessHessian_factor_bounds t ht z
  rw [costaPlaneRegularizedLogTracelessHessian_radial_factor t ht hz]
  have he : a • costaPlaneLogHessian z - costaPlaneLogHessian z = (a-1) • costaPlaneLogHessian z := by
    rw [sub_smul, one_smul]
  change ‖a • costaPlaneLogHessian z - costaPlaneLogHessian z‖ ≤ _
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ha.2)]
  have h := mul_nonneg ha.1 (norm_nonneg (costaPlaneLogHessian z))
  dsimp only [a] at *
  nlinarith

def costaPlaneWeightedHessianErrorIntegrand (α t : ℝ) (z : ℂ) : ℝ :=
  ‖z‖ ^ α * ‖costaPlaneRegularizedLogTracelessHessian t z - costaPlaneLogHessian z‖

lemma costaPlaneWeightedHessianErrorIntegrand_nonneg (α t : ℝ) (z : ℂ) :
    0 ≤ costaPlaneWeightedHessianErrorIntegrand α t z := by
  unfold costaPlaneWeightedHessianErrorIntegrand
  positivity

lemma costaPlaneWeightedHessianErrorIntegrand_bound (α t : ℝ) (ht : 0 < t)
    {z : ℂ} (hz : z ≠ 0) :
    costaPlaneWeightedHessianErrorIntegrand α t z ≤ 3 * (2 * Real.pi)⁻¹ * ‖z‖ ^ (α-2) := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  calc
    _ ≤ ‖z‖ ^ α * (3 * (2 * Real.pi)⁻¹ * (‖z‖ ^ 2)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (norm_nonneg z) _)
      exact (costaPlaneRegularizedLogTracelessHessian_sub_norm_le t ht hz).trans (costaPlaneLogHessian_norm_le hz)
    _ = _ := by
      rw [Real.rpow_sub hp, Real.rpow_two]
      ring

lemma costaPlaneWeightedHessianErrorIntegrand_aestronglyMeasurable
    (α t : ℝ) (hα : 0 < α) (ht : 0 < t) :
    AEStronglyMeasurable (costaPlaneWeightedHessianErrorIntegrand α t) volume := by
  have hc : Continuous (fun z : ℂ ↦ ‖z‖ ^ α) :=
    (Real.continuous_rpow_const hα.le).comp continuous_norm
  exact hc.aestronglyMeasurable.mul
    (((costaPlaneRegularizedLogTracelessHessian_continuous t ht).aestronglyMeasurable.sub
      costaPlaneLogHessian_stronglyMeasurable.aestronglyMeasurable).norm)

lemma costaPlane_closedBall_rpow_integrable (α R : ℝ) (hα : 0 < α) :
    IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (α-2)) (Metric.closedBall 0 R) volume :=
  (costaPlane_ball_rpow_integrable α (R+1) hα).mono_set
    (Metric.closedBall_subset_ball (by linarith))

lemma costaPlaneWeightedHessianErrorIntegrand_integrable (α t R : ℝ) (hα : 0 < α) (ht : 0 < t) :
    IntegrableOn (costaPlaneWeightedHessianErrorIntegrand α t) (Metric.closedBall 0 R) volume := by
  apply ((costaPlane_closedBall_rpow_integrable α R hα).const_mul (3 * (2 * Real.pi)⁻¹)).mono'
    ((costaPlaneWeightedHessianErrorIntegrand_aestronglyMeasurable α t hα ht).mono_measure Measure.restrict_le_self)
  have hne : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_of_ae hne] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (costaPlaneWeightedHessianErrorIntegrand_nonneg α t z)]
  exact costaPlaneWeightedHessianErrorIntegrand_bound α t ht hz

def costaPlaneWeightedHessianError (α t R : ℝ) : ℝ :=
  ∫ z in Metric.closedBall (0 : ℂ) R, costaPlaneWeightedHessianErrorIntegrand α t z

lemma costaPlaneWeightedHessianError_tendsto (α R : ℝ) (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ costaPlaneWeightedHessianError α t R) (𝓝[>] 0) (𝓝 0) := by
  have hne : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by simp [ae_iff, measure_singleton]
  have hlim : Tendsto (fun t : ℝ ↦ costaPlaneWeightedHessianError α t R)
      (𝓝[>] 0) (𝓝 (∫ _ in Metric.closedBall (0 : ℂ) R, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z : ℂ ↦ 3 * (2 * Real.pi)⁻¹ * ‖z‖ ^ (α-2))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (costaPlaneWeightedHessianErrorIntegrand_aestronglyMeasurable α t hα ht).mono_measure Measure.restrict_le_self
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [ae_restrict_of_ae hne] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (costaPlaneWeightedHessianErrorIntegrand_nonneg α t z)]
      exact costaPlaneWeightedHessianErrorIntegrand_bound α t ht hz
    · exact (costaPlane_closedBall_rpow_integrable α R hα).const_mul _
    · filter_upwards [ae_restrict_of_ae hne] with z hz
      simpa only [costaPlaneWeightedHessianErrorIntegrand, sub_self, norm_zero, mul_zero] using
        (((costaPlaneRegularizedLogTracelessHessian_tendsto hz).sub_const
          (costaPlaneLogHessian z)).norm).const_mul (‖z‖ ^ α)
  simpa only [integral_zero] using hlim


end SteklovLean.Costa
