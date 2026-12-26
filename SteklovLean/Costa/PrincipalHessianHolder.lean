module

public import SteklovLean.Costa.HolderHessianBoundaryTerm
public import SteklovLean.Costa.ShiftedHessianCancellation
public import SteklovLean.Costa.TruncatedHessianFarField

@[expose] public section

/-! Assembly of the actual principal truncated logarithmic Hessian Holder estimate. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology Classical NNReal

set_option backward.isDefEq.respectTransparency false in
local instance costaPrincipalHolderHessianNormedGroup : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
local instance costaPrincipalHolderHessianNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

lemma costaPlaneTruncatedHessianFarDifference_norm_bound (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα : 0 < α) (hα1 : α < 1) (hf : HolderWith C α f) (x h : ℂ) (hh : h ≠ 0)
    (R : ℝ) (hR : 0 < R) (hhR : ‖h‖ ≤ R/2) :
    ‖∫ z in (Metric.ball (0 : ℂ) (2*‖h‖))ᶜ, costaPlaneTruncatedHessianFarDifference f x h R z‖ ≤
      (6 / (1-(α : ℝ)) + 72) * (C : ℝ) * ‖h‖ ^ (α : ℝ) := by
  have hd : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hi := costaPlaneLogHessianFarIntegrand_clipped_integrable f α C hα hα1 hf x h
    (2*‖h‖) (by positivity) le_rfl R
  have hj : IntegrableOn (costaPlaneHolderHessianBoundaryTerm f x h R)
      (Metric.ball (0 : ℂ) (2*‖h‖))ᶜ := (costaPlaneHolderHessianBoundaryTerm_integrable f α C hα hf x h R hR hhR).integrableOn
  have hk := (costaPlaneTruncatedLogHessian_shift_far_integrable R h hh).smul (f (x-h)-f x)
  have hb₁ : ‖∫ z in (Metric.ball (0 : ℂ) (2*‖h‖))ᶜ,
      (Metric.ball (0 : ℂ) R).indicator (costaPlaneLogHessianFarIntegrand f x h) z‖ ≤
      (6*(C : ℝ)/(1-(α : ℝ))) * ‖h‖ ^ (α : ℝ) :=
    (norm_integral_le_integral_norm _).trans
      (costaPlaneLogHessianFarIntegrand_clipped_integral_norm_bound f α C hα hα1 hf x h hh R)
  have hb₂ : ‖∫ z in (Metric.ball (0 : ℂ) (2*‖h‖))ᶜ,
      costaPlaneHolderHessianBoundaryTerm f x h R z‖ ≤ 48*(C : ℝ)*‖h‖ ^ (α : ℝ) :=
    (norm_integral_le_integral_norm _).trans
      (costaPlaneHolderHessianBoundaryTerm_subset_integral_bound f α C hα hα1.le hf x h R hR hhR _)
  have hb₃ := costaPlaneTruncatedLogHessian_shift_far_constant_holder_bound f α C hf x h hh R
  rw [costaPlaneTruncatedHessianFarDifference_boundary_split]
  change ‖∫ z in (Metric.ball (0 : ℂ) (2*‖h‖))ᶜ,
    ((Metric.ball (0 : ℂ) R).indicator (costaPlaneLogHessianFarIntegrand f x h) z +
      costaPlaneHolderHessianBoundaryTerm f x h R z) +
      (f (x-h)-f x) • costaPlaneTruncatedLogHessian R (z-h)‖ ≤ _
  have hsum := integral_add (hi.add hj) hk
  have hsum12 := integral_add hi hj
  simp only [Pi.add_apply, Pi.smul_apply] at hsum hsum12
  rw [hsum, hsum12]
  calc
    _ ≤ (‖∫ z in (Metric.ball (0 : ℂ) (2*‖h‖))ᶜ,
        (Metric.ball (0 : ℂ) R).indicator (costaPlaneLogHessianFarIntegrand f x h) z‖ +
        ‖∫ z in (Metric.ball (0 : ℂ) (2*‖h‖))ᶜ, costaPlaneHolderHessianBoundaryTerm f x h R z‖) +
        ‖∫ z in (Metric.ball (0 : ℂ) (2*‖h‖))ᶜ,
          (f (x-h)-f x) • costaPlaneTruncatedLogHessian R (z-h)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _ ≤ ((6*(C : ℝ)/(1-(α : ℝ))) * ‖h‖ ^ (α : ℝ) + 48*(C : ℝ)*‖h‖ ^ (α : ℝ)) +
        24*(C : ℝ)*‖h‖ ^ (α : ℝ) := add_le_add (add_le_add hb₁ hb₂) hb₃
    _ = _ := by ring

lemma costaPlaneLogHessianNearField_small_shift_holder_bound (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα : 0 < α) (hα1 : α < 1) (hf : HolderWith C α f) (x h : ℂ) (hh : h ≠ 0)
    (R : ℝ) (hR : 0 < R) (hhR : ‖h‖ ≤ R/2) :
    ‖costaPlaneLogHessianNearField f x R - costaPlaneLogHessianNearField f (x-h) R‖ ≤
      (15/(α : ℝ) + 6/(1-(α : ℝ)) + 72) * (C : ℝ) * ‖h‖ ^ (α : ℝ) := by
  calc
    _ ≤ (15*(C : ℝ)/(α : ℝ))*‖h‖ ^ (α : ℝ) +
        ‖∫ z in (Metric.ball (0 : ℂ) (2*‖h‖))ᶜ, costaPlaneTruncatedHessianFarDifference f x h R z‖ :=
      costaPlaneLogHessianNearField_difference_near_bound f α C hα hα1.le hf x h hh R
    _ ≤ (15*(C : ℝ)/(α : ℝ))*‖h‖ ^ (α : ℝ) +
        (6/(1-(α : ℝ))+72)*(C : ℝ)*‖h‖ ^ (α : ℝ) := add_le_add (le_refl _)
      (costaPlaneTruncatedHessianFarDifference_norm_bound f α C hα hα1 hf x h hh R hR hhR)
    _ = _ := by ring

lemma costaPlaneLogHessianNearField_large_shift_bound (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα : 0 < α) (hα1 : α ≤ 1) (hf : HolderWith C α f) (x h : ℂ)
    (R : ℝ) (hR : 0 < R) (hhR : R ≤ 2*‖h‖) :
    ‖costaPlaneLogHessianNearField f x R - costaPlaneLogHessianNearField f (x-h) R‖ ≤
      (12*(C : ℝ)/(α : ℝ)) * ‖h‖ ^ (α : ℝ) := by
  have ha : 0 < (α : ℝ) := by exact_mod_cast hα
  have ha1 : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
  have ht : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) ha1
  have hp : R ^ (α : ℝ) ≤ 2 * ‖h‖ ^ (α : ℝ) := by
    calc
      _ ≤ (2*‖h‖) ^ (α : ℝ) := Real.rpow_le_rpow hR.le hhR α.coe_nonneg
      _ = (2 : ℝ) ^ (α : ℝ) * ‖h‖ ^ (α : ℝ) := Real.mul_rpow (by norm_num) (norm_nonneg h)
      _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)
  calc
    _ ≤ (3*(C : ℝ)/(α : ℝ))*R ^ (α : ℝ) + (3*(C : ℝ)/(α : ℝ))*R ^ (α : ℝ) :=
      (norm_sub_le _ _).trans (add_le_add
        (costaPlaneLogHessianNearField_norm_bound f α C hα hf x R hR)
        (costaPlaneLogHessianNearField_norm_bound f α C hα hf (x-h) R hR))
    _ = (6*(C : ℝ)/(α : ℝ))*R ^ (α : ℝ) := by ring
    _ ≤ (6*(C : ℝ)/(α : ℝ))*(2*‖h‖ ^ (α : ℝ)) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

lemma costaPlaneLogHessianNearField_holder_shift_bound (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα : 0 < α) (hα1 : α < 1) (hf : HolderWith C α f) (x h : ℂ)
    (R : ℝ) (hR : 0 < R) :
    ‖costaPlaneLogHessianNearField f x R - costaPlaneLogHessianNearField f (x-h) R‖ ≤
      (15/(α : ℝ) + 6/(1-(α : ℝ)) + 72) * (C : ℝ) * ‖h‖ ^ (α : ℝ) := by
  have ha : 0 < (α : ℝ) := by exact_mod_cast hα
  have ha1 : (α : ℝ) < 1 := by exact_mod_cast hα1
  by_cases hh : h = 0
  · subst h
    simp only [sub_zero, sub_self, norm_zero]
    positivity
  by_cases hhR : ‖h‖ ≤ R/2
  · exact costaPlaneLogHessianNearField_small_shift_holder_bound f α C hα hα1 hf x h hh R hR hhR
  · have hk : 12/(α : ℝ) ≤ 15/(α : ℝ) + 6/(1-(α : ℝ)) + 72 := by
      have h12 := div_le_div_of_nonneg_right (show (12 : ℝ) ≤ 15 by norm_num) ha.le
      have ht : 0 ≤ 6/(1-(α : ℝ)) := by positivity
      linarith
    calc
      _ ≤ (12*(C : ℝ)/(α : ℝ)) * ‖h‖ ^ (α : ℝ) :=
        costaPlaneLogHessianNearField_large_shift_bound f α C hα hα1.le hf x h R hR (by linarith)
      _ = (12/(α : ℝ)) * (C : ℝ) * ‖h‖ ^ (α : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk C.coe_nonneg) (by positivity)

lemma costaPlaneLogHessianNearField_holderWith (f : ℂ → ℝ) (α C : ℝ≥0)
    (hα : 0 < α) (hα1 : α < 1) (hf : HolderWith C α f) (R : ℝ) (hR : 0 < R) :
    HolderWith (Real.toNNReal (15/(α : ℝ) + 6/(1-(α : ℝ)) + 72) * C) α
      (fun x ↦ costaPlaneLogHessianNearField f x R) := by
  have ha : 0 < (α : ℝ) := by exact_mod_cast hα
  have ha1 : (α : ℝ) < 1 := by exact_mod_cast hα1
  apply compactHolderWith_of_dist_bound
  intro x y
  have hb := costaPlaneLogHessianNearField_holder_shift_bound f α C hα hα1 hf x (x-y) R hR
  simpa only [sub_sub_cancel, dist_eq_norm, NNReal.coe_mul,
    Real.coe_toNNReal _ (show 0 ≤ 15/(α : ℝ) + 6/(1-(α : ℝ)) + 72 by positivity)] using hb

lemma costaRealGreenConvolution_hessian_holderWith (f : C(CostaParameterTorus, ℝ)) (α C : ℝ≥0)
    (hα : 0 < α) (hα1 : α < 1) (hf : HolderWith C α f) :
    HolderWith ((Real.toNNReal (15/(α : ℝ) + 6/(1-(α : ℝ)) + 72) +
      costaPoissonNonsingularHessianConstant) * C) α
      (fderiv ℝ (fderiv ℝ (costaRealGreenConvolution f ∘ costaTorusProjection))) := by
  have hs := costaPlaneLogHessianNearField_holderWith (f ∘ costaTorusProjection) α C hα hα1
    (costaTorusHolder_cover f α C hf) (1/8) (by norm_num)
  have hr := costaRealGreenConvolution_hessian_minus_smallDisk_holderWith f α C hα hf
  have hb := hs.add hr
  have he : (fun x ↦ costaPlaneLogHessianNearField (f ∘ costaTorusProjection) x (1/8)) +
      (fun x ↦ fderiv ℝ (fderiv ℝ (costaRealGreenConvolution f ∘ costaTorusProjection)) x -
        costaPlaneLogHessianNearField (f ∘ costaTorusProjection) x (1/8)) =
      fderiv ℝ (fderiv ℝ (costaRealGreenConvolution f ∘ costaTorusProjection)) := by
    funext x
    simp only [Pi.add_apply]
    abel
  rw [he] at hb
  simpa only [add_mul] using hb

lemma costaRealGreenConvolution_intrinsic_hessian_holderWith (f : C(CostaParameterTorus, ℝ)) (α C : ℝ≥0)
    (hα : 0 < α) (hα1 : α < 1) (hf : HolderWith C α f) :
    HolderWith ((Real.toNNReal (15/(α : ℝ) + 6/(1-(α : ℝ)) + 72) +
      costaPoissonNonsingularHessianConstant) * C) α
      (costaTorusCoverSecondDerivative (costaRealGreenConvolution f)
        (costaRealGreenConvolution_cover_C2 f α C hα hf)) := by
  apply costaTorus_holder_of_cover
  have he : (costaTorusCoverSecondDerivative (costaRealGreenConvolution f)
        (costaRealGreenConvolution_cover_C2 f α C hα hf)) ∘ costaTorusProjection =
      fderiv ℝ (fderiv ℝ (costaRealGreenConvolution f ∘ costaTorusProjection)) :=
    funext (costaTorusCoverSecondDerivative_lift _ _)
  rw [he]
  exact costaRealGreenConvolution_hessian_holderWith f α C hα hα1 hf

end SteklovLean.Costa
