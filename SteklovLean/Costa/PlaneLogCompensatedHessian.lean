module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.PlaneLogCancellation

@[expose] public section

/-! Actual compensated logarithmic Hessian integrability for full Holder data. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology NNReal

set_option backward.isDefEq.respectTransparency false in
local instance costaCompensatedHessianNormedGroup : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
local instance costaCompensatedHessianNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

lemma costaPlaneLogHessian_stronglyMeasurable : StronglyMeasurable costaPlaneLogHessian := by
  have hc : ContinuousOn costaPlaneLogHessian ({(0 : ℂ)}ᶜ : Set ℂ) := by
    intro z hz
    exact (costaPlaneLogHessian_continuousAt (by simpa only [Set.mem_compl_iff,
      Set.mem_singleton_iff] using hz)).continuousWithinAt
  exact hc.stronglyMeasurable_of_countable_compl (by simp)

def costaPlaneLogCompensatedHessian (f : ℂ → ℝ) (x z : ℂ) : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (f (x - z) - f x) • costaPlaneLogHessian z

lemma costaPlaneLogCompensatedHessian_norm_bound (f : ℂ → ℝ) (α C : ℝ≥0)
    (hf : HolderWith C α f) (x : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ‖costaPlaneLogCompensatedHessian f x z‖ ≤
      (3 * (2 * Real.pi)⁻¹ * (C : ℝ)) * ‖z‖ ^ ((α : ℝ) - 2) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hd : |f (x - z) - f x| ≤ (C : ℝ) * ‖z‖ ^ (α : ℝ) := by
    simpa only [dist_eq_norm, Real.norm_eq_abs, sub_sub_cancel_left, norm_neg] using hf.dist_le (x - z) x
  rw [costaPlaneLogCompensatedHessian, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ ((C : ℝ) * ‖z‖ ^ (α : ℝ)) * (3 * (2 * Real.pi)⁻¹ * (‖z‖ ^ 2)⁻¹) := by
      exact mul_le_mul hd (costaPlaneLogHessian_norm_le hz) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.rpow_sub hr, Real.rpow_two]
      ring

lemma costaPlaneLogCompensatedHessian_aestronglyMeasurable (f : ℂ → ℝ)
    (hf : Continuous f) (x : ℂ) : AEStronglyMeasurable (costaPlaneLogCompensatedHessian f x) volume := by
  have hc : Continuous (fun z : ℂ ↦ f (x - z) - f x) :=
    (hf.comp (continuous_const.sub continuous_id)).sub continuous_const
  exact hc.aestronglyMeasurable.smul costaPlaneLogHessian_stronglyMeasurable.aestronglyMeasurable

lemma costaPlaneLogCompensatedHessian_integrableOn_ball (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα : 0 < α) (hf : HolderWith C α f) (x : ℂ) (R : ℝ) :
    IntegrableOn (costaPlaneLogCompensatedHessian f x) (Metric.ball 0 R) volume := by
  have ha : (2 - (α : ℝ)) < (Module.finrank ℝ ℂ : ℝ) := by
    norm_num
    exact_mod_cast hα
  apply integrableOn_ball_of_norm_le_rpow (C := 3 * (2 * Real.pi)⁻¹ * (C : ℝ))
    (α := 2 - (α : ℝ)) (by norm_num) ha
  · have hne : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_of_ae hne] with z hz
    simpa only [neg_sub] using costaPlaneLogCompensatedHessian_norm_bound f α C hf x hz
  · exact costaPlaneLogCompensatedHessian_aestronglyMeasurable f (hf.continuous hα) x


end SteklovLean.Costa
