module

public import SteklovLean.Costa.PlaneLogCompensatedHessian
public import SteklovLean.Costa.PlaneLogHessianComplex
public import SteklovLean.Costa.PlaneRadialTailPowerIntegral

@[expose] public section

/-! Actual Holder far-field integrability and bounds for differences of the logarithmic Hessian. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology NNReal

set_option backward.isDefEq.respectTransparency false in
local instance costaFarFieldHessianNormedGroup : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
local instance costaFarFieldHessianNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

def costaPlaneLogHessianFarIntegrand (f : ℂ → ℝ) (x h z : ℂ) : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (f (x - z) - f x) • (costaPlaneLogHessian z - costaPlaneLogHessian (z - h))

lemma costaPlaneLogHessianFarIntegrand_norm_bound (f : ℂ → ℝ) (α C : ℝ≥0)
    (hf : HolderWith C α f) (x h z : ℂ) (hz : z ≠ 0) (hh : ‖h‖ ≤ ‖z‖ / 2) :
    ‖costaPlaneLogHessianFarIntegrand f x h z‖ ≤
      (6 * (2 * Real.pi)⁻¹ * (C : ℝ) * ‖h‖) * ‖z‖ ^ ((α : ℝ) - 3) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hd : |f (x - z) - f x| ≤ (C : ℝ) * ‖z‖ ^ (α : ℝ) := by
    simpa only [dist_eq_norm, Real.norm_eq_abs, sub_sub_cancel_left, norm_neg] using hf.dist_le (x - z) x
  have hrel : ‖z - (z - h)‖ ≤ ‖z‖ / 2 := by simpa only [sub_sub_cancel] using hh
  have hK := costaPlaneLogHessian_difference_norm_relative hz hrel
  simp only [sub_sub_cancel] at hK
  rw [costaPlaneLogHessianFarIntegrand, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ ((C : ℝ) * ‖z‖ ^ (α : ℝ)) * ((6 * (2 * Real.pi)⁻¹) * ‖h‖ / ‖z‖ ^ 3) :=
      mul_le_mul hd hK (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.rpow_sub hr, show ‖z‖ ^ (3 : ℝ) = ‖z‖ ^ 3 from Real.rpow_natCast ‖z‖ 3]
      ring

lemma costaPlaneLogHessianFarIntegrand_aestronglyMeasurable (f : ℂ → ℝ)
    (hf : Continuous f) (x h : ℂ) :
    AEStronglyMeasurable (costaPlaneLogHessianFarIntegrand f x h) volume := by
  have hc : Continuous (fun z : ℂ ↦ f (x - z) - f x) :=
    (hf.comp (continuous_const.sub continuous_id)).sub continuous_const
  have hK : StronglyMeasurable (fun z : ℂ ↦ costaPlaneLogHessian z - costaPlaneLogHessian (z - h)) :=
    costaPlaneLogHessian_stronglyMeasurable.sub
      (costaPlaneLogHessian_stronglyMeasurable.comp_measurable (continuous_id.sub continuous_const).measurable)
  exact hc.aestronglyMeasurable.smul hK.aestronglyMeasurable

lemma costaPlaneLogHessianFarIntegrand_integrable (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα0 : 0 < α) (hα1 : α < 1) (hf : HolderWith C α f) (x h : ℂ)
    (ρ : ℝ) (hρ : 0 < ρ) (hh : 2 * ‖h‖ ≤ ρ) :
    IntegrableOn (costaPlaneLogHessianFarIntegrand f x h) (costaPlaneExterior ρ) volume := by
  have ha : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hg := (costaPlane_exterior_rpow_integrable (α : ℝ) ρ ha hρ).const_mul
    (6 * (2 * Real.pi)⁻¹ * (C : ℝ) * ‖h‖)
  apply hg.mono' (costaPlaneLogHessianFarIntegrand_aestronglyMeasurable f (hf.continuous hα0) x h).restrict
  filter_upwards [ae_restrict_mem (costaPlaneExterior_measurable ρ)] with z hz
  have hzn : ρ < ‖z‖ := hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hρ.trans hzn)
  exact costaPlaneLogHessianFarIntegrand_norm_bound f α C hf x h z hz0 (by linarith)


end SteklovLean.Costa
