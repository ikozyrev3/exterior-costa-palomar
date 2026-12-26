module

public import SteklovLean.Costa.GlobalHarmonicity
public import SteklovLean.Costa.PlaneLogCompensatedHessian
public import SteklovLean.Costa.PlaneRadialPowerIntegral

@[expose] public section

/-! Quantitative near-field bound for the actual compensated logarithmic Hessian. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology NNReal

set_option backward.isDefEq.respectTransparency false in
local instance costaNearFieldHessianNormedGroup : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
local instance costaNearFieldHessianNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

def costaPlaneLogHessianNearField (f : ℂ → ℝ) (x : ℂ) (R : ℝ) : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  ∫ z in Metric.ball 0 R, costaPlaneLogCompensatedHessian f x z

lemma costaPlaneLogHessianNearField_norm_bound (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα : 0 < α) (hf : HolderWith C α f) (x : ℂ) (R : ℝ) (hR : 0 < R) :
    ‖costaPlaneLogHessianNearField f x R‖ ≤ (3 * (C : ℝ) / (α : ℝ)) * R ^ (α : ℝ) := by
  have ha : 0 < (α : ℝ) := by exact_mod_cast hα
  have hg := (costaPlane_ball_rpow_integrable (α : ℝ) R ha).const_mul
    (3 * (2 * Real.pi)⁻¹ * (C : ℝ))
  have hb : ∀ᵐ z : ℂ ∂volume.restrict (Metric.ball 0 R),
      ‖costaPlaneLogCompensatedHessian f x z‖ ≤
        (3 * (2 * Real.pi)⁻¹ * (C : ℝ)) * ‖z‖ ^ ((α : ℝ) - 2) := by
    have hne : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_of_ae hne] with z hz
    exact costaPlaneLogCompensatedHessian_norm_bound f α C hf x hz
  calc
    _ ≤ ∫ z : ℂ in Metric.ball 0 R,
        (3 * (2 * Real.pi)⁻¹ * (C : ℝ)) * ‖z‖ ^ ((α : ℝ) - 2) :=
      norm_integral_le_of_norm_le hg hb
    _ = _ := by
      rw [integral_const_mul, costaPlane_integral_ball_rpow (α : ℝ) R ha hR]
      field_simp


lemma costaTorusProjection_lipschitz : LipschitzWith 1 costaTorusProjection := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  change ‖((z : CostaParameterTorus) - (w : CostaParameterTorus))‖ ≤ ‖z - w‖
  rw [← QuotientAddGroup.mk_sub]
  exact QuotientAddGroup.norm_mk_le_norm

lemma costaTorusHolder_cover (f : CostaParameterTorus → ℝ) (α C : ℝ≥0)
    (hf : HolderWith C α f) : HolderWith C α (f ∘ costaTorusProjection) := by
  have h := hf.comp costaTorusProjection_lipschitz.holderWith
  simpa only [NNReal.one_rpow, mul_one] using h


end SteklovLean.Costa
