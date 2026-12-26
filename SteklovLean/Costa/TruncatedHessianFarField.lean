module

public import SteklovLean.Costa.HolderHessianFarField
public import SteklovLean.Costa.TruncatedHessianBoundary

@[expose] public section

/-! Absolute far-field estimates, including the boundary circle and arbitrary clipped domains. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology Classical NNReal

set_option backward.isDefEq.respectTransparency false in
local instance costaAbsoluteFarHessianNormedGroup : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
local instance costaAbsoluteFarHessianNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

lemma costaPlane_ball_compl_ae_exterior (ρ : ℝ) :
    (Metric.ball (0 : ℂ) ρ)ᶜ =ᵐ[volume] costaPlaneExterior ρ := by
  have hn : ∀ᵐ z : ℂ ∂volume, z ∉ Metric.sphere (0 : ℂ) ρ := by
    simp only [ae_iff, not_not]
    exact Measure.addHaar_sphere volume (0 : ℂ) ρ
  filter_upwards [hn] with z hz
  simp only [Metric.mem_sphere, dist_zero_right] at hz
  apply propext
  change (z ∉ Metric.ball (0 : ℂ) ρ) ↔ ρ < ‖z‖
  simp only [Metric.mem_ball, dist_zero_right]
  constructor
  · intro hle
    exact lt_of_le_of_ne (le_of_not_gt hle) (Ne.symm hz)
  · exact fun hlt ↦ not_lt_of_ge hlt.le


lemma costaPlaneLogHessianFarIntegrand_integral_norm_bound (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα0 : 0 < α) (hα1 : α < 1) (hf : HolderWith C α f) (x h : ℂ)
    (ρ : ℝ) (hρ : 0 < ρ) (hh : 2 * ‖h‖ ≤ ρ) :
    (∫ z in costaPlaneExterior ρ, ‖costaPlaneLogHessianFarIntegrand f x h z‖) ≤
      (6 * (C : ℝ) * ‖h‖ / (1 - (α : ℝ))) * ρ ^ ((α : ℝ) - 1) := by
  have ha : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hg := (costaPlane_exterior_rpow_integrable (α : ℝ) ρ ha hρ).const_mul
    (6 * (2 * Real.pi)⁻¹ * (C : ℝ) * ‖h‖)
  have hb : ∀ᵐ z : ℂ ∂volume.restrict (costaPlaneExterior ρ),
      ‖costaPlaneLogHessianFarIntegrand f x h z‖ ≤
        (6 * (2 * Real.pi)⁻¹ * (C : ℝ) * ‖h‖) * ‖z‖ ^ ((α : ℝ) - 3) := by
    filter_upwards [ae_restrict_mem (costaPlaneExterior_measurable ρ)] with z hz
    have hzn : ρ < ‖z‖ := hz
    exact costaPlaneLogHessianFarIntegrand_norm_bound f α C hf x h z
      (norm_pos_iff.mp (hρ.trans hzn)) (by linarith)
  calc
    _ ≤ ∫ z : ℂ in costaPlaneExterior ρ,
        (6 * (2 * Real.pi)⁻¹ * (C : ℝ) * ‖h‖) * ‖z‖ ^ ((α : ℝ) - 3) :=
      integral_mono_ae (costaPlaneLogHessianFarIntegrand_integrable f α C hα0 hα1 hf x h ρ hρ hh).norm hg hb
    _ = _ := by
      rw [integral_const_mul, costaPlane_integral_exterior_rpow (α : ℝ) ρ ha hρ]
      field_simp

lemma costaPlaneLogHessianFarIntegrand_closed_exterior_integrable (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα0 : 0 < α) (hα1 : α < 1) (hf : HolderWith C α f) (x h : ℂ)
    (ρ : ℝ) (hρ : 0 < ρ) (hh : 2 * ‖h‖ ≤ ρ) :
    IntegrableOn (costaPlaneLogHessianFarIntegrand f x h) (Metric.ball (0 : ℂ) ρ)ᶜ := by
  exact (integrableOn_congr_set_ae (costaPlane_ball_compl_ae_exterior ρ)).mpr
    (costaPlaneLogHessianFarIntegrand_integrable f α C hα0 hα1 hf x h ρ hρ hh)

lemma costaPlaneLogHessianFarIntegrand_subset_integral_norm_bound (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα0 : 0 < α) (hα1 : α < 1) (hf : HolderWith C α f) (x h : ℂ)
    (ρ : ℝ) (hρ : 0 < ρ) (hh : 2 * ‖h‖ ≤ ρ) (s : Set ℂ)
    (hs : s ⊆ (Metric.ball (0 : ℂ) ρ)ᶜ) :
    (∫ z in s, ‖costaPlaneLogHessianFarIntegrand f x h z‖) ≤
      (6 * (C : ℝ) * ‖h‖ / (1 - (α : ℝ))) * ρ ^ ((α : ℝ) - 1) := by
  calc
    _ ≤ ∫ z in (Metric.ball (0 : ℂ) ρ)ᶜ, ‖costaPlaneLogHessianFarIntegrand f x h z‖ := by
      apply setIntegral_mono_set
        (costaPlaneLogHessianFarIntegrand_closed_exterior_integrable f α C hα0 hα1 hf x h ρ hρ hh).norm
      · exact Eventually.of_forall (fun _ ↦ norm_nonneg _)
      · exact Eventually.of_forall (fun _ hz ↦ hs hz)
    _ = ∫ z in costaPlaneExterior ρ, ‖costaPlaneLogHessianFarIntegrand f x h z‖ :=
      setIntegral_congr_set (costaPlane_ball_compl_ae_exterior ρ)
    _ ≤ _ := costaPlaneLogHessianFarIntegrand_integral_norm_bound f α C hα0 hα1 hf x h ρ hρ hh

lemma costaPlaneLogHessianFarIntegrand_subset_holder_scale_bound (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα0 : 0 < α) (hα1 : α < 1) (hf : HolderWith C α f) (x h : ℂ) (hh : h ≠ 0)
    (s : Set ℂ) (hs : s ⊆ (Metric.ball (0 : ℂ) (2*‖h‖))ᶜ) :
    (∫ z in s, ‖costaPlaneLogHessianFarIntegrand f x h z‖) ≤
      (6 * (C : ℝ) / (1 - (α : ℝ))) * ‖h‖ ^ (α : ℝ) := by
  have hd : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have ha : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hp : (2 * ‖h‖) ^ ((α : ℝ) - 1) ≤ ‖h‖ ^ ((α : ℝ) - 1) :=
    Real.rpow_le_rpow_of_nonpos hd (by linarith) (by linarith)
  calc
    _ ≤ (6 * (C : ℝ) * ‖h‖ / (1 - (α : ℝ))) * (2 * ‖h‖) ^ ((α : ℝ) - 1) :=
      costaPlaneLogHessianFarIntegrand_subset_integral_norm_bound f α C hα0 hα1 hf x h
        _ (by positivity) le_rfl s hs
    _ ≤ (6 * (C : ℝ) * ‖h‖ / (1 - (α : ℝ))) * ‖h‖ ^ ((α : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by
      rw [Real.rpow_sub_one hd.ne']
      field_simp

lemma costaPlaneTruncatedLogHessian_difference_split (R : ℝ) (h z : ℂ) :
    costaPlaneTruncatedLogHessian R z - costaPlaneTruncatedLogHessian R (z-h) =
      (Metric.ball (0 : ℂ) R).indicator
        (fun z ↦ costaPlaneLogHessian z - costaPlaneLogHessian (z-h)) z +
      costaPlaneTruncationBoundaryKernel R h z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) R <;>
    simp [costaPlaneTruncatedLogHessian, costaPlaneTruncationBoundaryKernel, hz]

lemma costaPlaneTruncatedHessianFarDifference_boundary_split (f : ℂ → ℝ) (x h : ℂ) (R : ℝ) :
    costaPlaneTruncatedHessianFarDifference f x h R = fun z ↦
      (Metric.ball (0 : ℂ) R).indicator (costaPlaneLogHessianFarIntegrand f x h) z +
      (f (x-z)-f x) • costaPlaneTruncationBoundaryKernel R h z +
      (f (x-h)-f x) • costaPlaneTruncatedLogHessian R (z-h) := by
  funext z
  rw [costaPlaneTruncatedHessianFarDifference, costaPlaneTruncatedLogHessian_difference_split, smul_add]
  by_cases hz : z ∈ Metric.ball (0 : ℂ) R <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, costaPlaneLogHessianFarIntegrand, hz]

lemma costaPlaneLogHessianFarIntegrand_clipped_integrable (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα0 : 0 < α) (hα1 : α < 1) (hf : HolderWith C α f) (x h : ℂ)
    (ρ : ℝ) (hρ : 0 < ρ) (hh : 2 * ‖h‖ ≤ ρ) (R : ℝ) :
    IntegrableOn ((Metric.ball (0 : ℂ) R).indicator (costaPlaneLogHessianFarIntegrand f x h))
      (Metric.ball (0 : ℂ) ρ)ᶜ :=
  (costaPlaneLogHessianFarIntegrand_closed_exterior_integrable f α C hα0 hα1 hf x h ρ hρ hh).indicator
    measurableSet_ball

lemma costaPlaneLogHessianFarIntegrand_clipped_integral_norm_bound (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα0 : 0 < α) (hα1 : α < 1) (hf : HolderWith C α f) (x h : ℂ) (hh : h ≠ 0) (R : ℝ) :
    (∫ z in (Metric.ball (0 : ℂ) (2*‖h‖))ᶜ,
      ‖(Metric.ball (0 : ℂ) R).indicator (costaPlaneLogHessianFarIntegrand f x h) z‖) ≤
      (6 * (C : ℝ) / (1 - (α : ℝ))) * ‖h‖ ^ (α : ℝ) := by
  have he : (fun z ↦ ‖(Metric.ball (0 : ℂ) R).indicator (costaPlaneLogHessianFarIntegrand f x h) z‖) =
      (Metric.ball (0 : ℂ) R).indicator (fun z ↦ ‖costaPlaneLogHessianFarIntegrand f x h z‖) := by
    funext z
    by_cases hz : z ∈ Metric.ball (0 : ℂ) R <;> simp [hz]
  rw [he, setIntegral_indicator measurableSet_ball]
  exact costaPlaneLogHessianFarIntegrand_subset_holder_scale_bound f α C hα0 hα1 hf x h hh
    _ Set.inter_subset_left

end SteklovLean.Costa
