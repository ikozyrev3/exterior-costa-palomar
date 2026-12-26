module

public import SteklovLean.Costa.TruncatedHessianBoundary

@[expose] public section

/-! Holder control of the actual forcing-weighted truncation boundary term. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology Classical NNReal

set_option backward.isDefEq.respectTransparency false in
local instance costaHolderBoundaryHessianNormedGroup : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
local instance costaHolderBoundaryHessianNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

def costaPlaneHolderHessianBoundaryTerm (f : ℂ → ℝ) (x h : ℂ) (R : ℝ) (z : ℂ) :
    ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (f (x-z)-f x) • costaPlaneTruncationBoundaryKernel R h z

lemma costaPlaneHolderHessianBoundaryTerm_norm_bound (f : ℂ → ℝ) (α C : ℝ≥0)
    (hf : HolderWith C α f) (x h z : ℂ) (R : ℝ) (hR : 0 < R) (hh : ‖h‖ ≤ R/2) :
    ‖costaPlaneHolderHessianBoundaryTerm f x h R z‖ ≤
      ((C : ℝ) * (2*R) ^ (α : ℝ)) * ‖costaPlaneTruncationBoundaryKernel R h z‖ := by
  by_cases hm : z ∈ Metric.ball (0 : ℂ) R ↔ z-h ∈ Metric.ball (0 : ℂ) R
  · have he : ‖costaPlaneTruncationBoundaryKernel R h z‖ = 0 := by
      rw [costaPlaneTruncationBoundaryKernel_norm, ite_eq_left hm]
    simp [costaPlaneHolderHessianBoundaryTerm, norm_smul, he]
  · have hg := costaPlaneTruncationMismatch_geometry R h z hm
    have hd : |f (x-z)-f x| ≤ (C : ℝ) * ‖z‖ ^ (α : ℝ) := by
      simpa only [dist_eq_norm, Real.norm_eq_abs, sub_sub_cancel_left, norm_neg] using hf.dist_le (x-z) x
    have hb : |f (x-z)-f x| ≤ (C : ℝ) * (2*R) ^ (α : ℝ) :=
      hd.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg z) (by linarith [hg.2.1]) α.coe_nonneg) C.coe_nonneg)
    simpa only [costaPlaneHolderHessianBoundaryTerm, norm_smul, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_right hb (norm_nonneg (costaPlaneTruncationBoundaryKernel R h z))

lemma costaPlaneHolderHessianBoundaryTerm_aestronglyMeasurable (f : ℂ → ℝ) (hf : Continuous f)
    (x h : ℂ) (R : ℝ) : AEStronglyMeasurable (costaPlaneHolderHessianBoundaryTerm f x h R) := by
  exact ((hf.comp (continuous_const.sub continuous_id)).sub continuous_const).aestronglyMeasurable.smul
    (costaPlaneTruncationBoundaryKernel_stronglyMeasurable R h).aestronglyMeasurable

lemma costaPlaneHolderHessianBoundaryTerm_integrable (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα : 0 < α) (hf : HolderWith C α f) (x h : ℂ) (R : ℝ) (hR : 0 < R) (hh : ‖h‖ ≤ R/2) :
    Integrable (costaPlaneHolderHessianBoundaryTerm f x h R) := by
  exact ((costaPlaneTruncationBoundaryKernel_integrable R hR h hh).norm.const_mul
    ((C : ℝ) * (2*R) ^ (α : ℝ))).mono'
      (costaPlaneHolderHessianBoundaryTerm_aestronglyMeasurable f (hf.continuous hα) x h R)
      (Eventually.of_forall (fun z ↦ costaPlaneHolderHessianBoundaryTerm_norm_bound f α C hf x h z R hR hh))

lemma costaPlaneHolderHessianBoundaryTerm_integral_norm_bound (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα : 0 < α) (hf : HolderWith C α f) (x h : ℂ) (R : ℝ) (hR : 0 < R) (hh : ‖h‖ ≤ R/2) :
    (∫ z : ℂ, ‖costaPlaneHolderHessianBoundaryTerm f x h R z‖) ≤
      ((C : ℝ) * (2*R) ^ (α : ℝ)) * (24 * ‖h‖ / R) := by
  calc
    _ ≤ ∫ z : ℂ, ((C : ℝ) * (2*R) ^ (α : ℝ)) * ‖costaPlaneTruncationBoundaryKernel R h z‖ :=
      integral_mono_ae (costaPlaneHolderHessianBoundaryTerm_integrable f α C hα hf x h R hR hh).norm
        ((costaPlaneTruncationBoundaryKernel_integrable R hR h hh).norm.const_mul _)
        (Eventually.of_forall (fun z ↦ costaPlaneHolderHessianBoundaryTerm_norm_bound f α C hf x h z R hR hh))
    _ = ((C : ℝ) * (2*R) ^ (α : ℝ)) * ∫ z : ℂ, ‖costaPlaneTruncationBoundaryKernel R h z‖ :=
      integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (costaPlaneTruncationBoundaryKernel_integral_norm_le R hR h hh) (by positivity)

lemma costaHolder_boundary_scale (δ R : ℝ) (α : ℝ≥0) (hδ : 0 ≤ δ) (hR : 0 < R)
    (hδR : δ ≤ R) (hα1 : α ≤ 1) :
    (2*R) ^ (α : ℝ) * (δ/R) ≤ 2 * δ ^ (α : ℝ) := by
  have ha : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
  have ht : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) ha
  have hr : δ/R ≤ (δ/R) ^ (α : ℝ) :=
    Real.self_le_rpow_of_le_one (div_nonneg hδ hR.le) ((div_le_one hR).mpr hδR) ha
  calc
    _ = (2 : ℝ) ^ (α : ℝ) * (R ^ (α : ℝ) * (δ/R)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le]
      ring
    _ ≤ 2 * (R ^ (α : ℝ) * (δ/R) ^ (α : ℝ)) :=
      mul_le_mul ht (mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hR.le _))
        (by positivity) (by norm_num)
    _ = _ := by
      rw [← Real.mul_rpow hR.le (div_nonneg hδ hR.le)]
      congr 2
      field_simp

lemma costaPlaneHolderHessianBoundaryTerm_holder_integral_bound (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα : 0 < α) (hα1 : α ≤ 1) (hf : HolderWith C α f) (x h : ℂ)
    (R : ℝ) (hR : 0 < R) (hh : ‖h‖ ≤ R/2) :
    (∫ z : ℂ, ‖costaPlaneHolderHessianBoundaryTerm f x h R z‖) ≤
      48 * (C : ℝ) * ‖h‖ ^ (α : ℝ) := by
  calc
    _ ≤ ((C : ℝ) * (2*R) ^ (α : ℝ)) * (24 * ‖h‖ / R) :=
      costaPlaneHolderHessianBoundaryTerm_integral_norm_bound f α C hα hf x h R hR hh
    _ = (24 * (C : ℝ)) * ((2*R) ^ (α : ℝ) * (‖h‖/R)) := by ring
    _ ≤ (24 * (C : ℝ)) * (2 * ‖h‖ ^ (α : ℝ)) :=
      mul_le_mul_of_nonneg_left (costaHolder_boundary_scale ‖h‖ R α (norm_nonneg h) hR (by linarith) hα1)
        (by positivity)
    _ = _ := by ring

lemma costaPlaneHolderHessianBoundaryTerm_subset_integral_bound (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα : 0 < α) (hα1 : α ≤ 1) (hf : HolderWith C α f) (x h : ℂ)
    (R : ℝ) (hR : 0 < R) (hh : ‖h‖ ≤ R/2) (s : Set ℂ) :
    (∫ z in s, ‖costaPlaneHolderHessianBoundaryTerm f x h R z‖) ≤
      48 * (C : ℝ) * ‖h‖ ^ (α : ℝ) := by
  exact (setIntegral_le_integral
    (costaPlaneHolderHessianBoundaryTerm_integrable f α C hα hf x h R hR hh).norm
    (Eventually.of_forall (fun _ ↦ norm_nonneg _))).trans
      (costaPlaneHolderHessianBoundaryTerm_holder_integral_bound f α C hα hα1 hf x h R hR hh)

end SteklovLean.Costa
