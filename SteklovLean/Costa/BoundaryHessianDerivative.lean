module

public import SteklovLean.Costa.BoundaryHessianLimitIdentify
public import SteklovLean.Costa.BoundaryHessianLimitRate

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric Filter
open scoped NNReal Topology

/-- A common dyadic increment bound and interior differentiability upgrade
the Hölder dyadic limit to the actual tangential derivative up to the boundary. -/
theorem costaGTHessianDifference_derivative_of_dyadic_fields
    (H : CostaGTPlane → CostaGTPlane [×2]→L[ℝ] ℝ) (α C A : ℝ≥0) (hα : 0 < α)
    (hreg : ∀ z ∈ interior costaGTQuarterHalfSquare,
      DifferentiableAt ℝ H (costaGTSpatialDilation (1/4) z))
    (hbound : ∀ h : ℝ, h ≠ 0 → |h| ≤ 1/256 → ∀ z ∈ costaGTQuarterHalfSquare,
      ‖costaGTTangentialDifferenceHessian h H (costaGTSpatialDilation (1/4) z) -
        costaGTTangentialDifferenceHessian (h/2) H (costaGTSpatialDilation (1/4) z)‖ ≤
          (C:ℝ) * |2*h| ^ (α:ℝ))
    (hfields : ∀ h₀ : ℝ, h₀ ≠ 0 → |h₀| ≤ 1/256 →
      ∃ T : CostaGTPlane → (CostaGTPlane [×2]→L[ℝ] ℝ),
        (∀ z ∈ costaGTQuarterHalfSquare,
          Tendsto (fun n : ℕ => costaGTTangentialDifferenceHessian (h₀*(1/2:ℝ)^n) H
            (costaGTSpatialDilation (1/4) z)) atTop (𝓝 (T z))) ∧
        HolderOnWith A α T costaGTQuarterHalfSquare) :
    ∃ T : CostaGTPlane → (CostaGTPlane [×2]→L[ℝ] ℝ),
      HolderOnWith A α T costaGTQuarterHalfSquare ∧
      ∀ z ∈ costaGTQuarterHalfSquare,
        HasDerivAt (fun t : ℝ => H (costaGTSpatialDilation (1/4) z + (t,0))) (T z) 0 := by
  obtain ⟨T,hlim,hholder⟩ := hfields (1/512) (by norm_num) (by norm_num)
  refine ⟨T,hholder,?_⟩
  intro z hz
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hα' : 0 < (α:ℝ) := by exact_mod_cast hα
  have hratio : (1/2:ℝ)^(α:ℝ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα'
  have hcont : Continuous (fun h : ℝ => ((C:ℝ)*|2*h|^(α:ℝ))/(1-(1/2:ℝ)^(α:ℝ))) := by
    apply Continuous.div_const
    apply Continuous.const_mul
    exact (Real.continuous_rpow_const (le_of_lt hα')).comp (continuous_abs.comp (continuous_const.mul continuous_id))
  have hzero : ((C:ℝ)*|2*(0:ℝ)|^(α:ℝ))/(1-(1/2:ℝ)^(α:ℝ)) = 0 := by simp [Real.zero_rpow (ne_of_gt hα')]
  have hev : ∀ᶠ h : ℝ in 𝓝[≠] (0:ℝ),
      ((C:ℝ)*|2*h|^(α:ℝ))/(1-(1/2:ℝ)^(α:ℝ)) < ε := by
    have he : ∀ᶠ h : ℝ in 𝓝 (0:ℝ),
        ((C:ℝ)*|2*h|^(α:ℝ))/(1-(1/2:ℝ)^(α:ℝ)) < ε :=
      hcont.continuousAt (isOpen_Iio.mem_nhds (by rw [hzero]; exact hε))
    exact he.filter_mono inf_le_left
  have hsmall : ∀ᶠ h : ℝ in 𝓝[≠] (0:ℝ), |h| ≤ 1/256 := by
    have he : Ioo (-(1/256:ℝ)) (1/256) ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    have he' : ∀ᶠ h : ℝ in 𝓝 (0:ℝ), h ∈ Ioo (-(1/256:ℝ)) (1/256) := he
    filter_upwards [he'.filter_mono inf_le_left] with h hh
    exact abs_le.mpr ⟨le_of_lt hh.1,le_of_lt hh.2⟩
  filter_upwards [hev,hsmall,self_mem_nhdsWithin] with h he hs hne
  obtain ⟨Th,hlimh,hholderh⟩ := hfields h hne hs
  have heq : EqOn Th T costaGTQuarterHalfSquare :=
    costaGTHessianDifference_dyadic_limits_unique_of_interior_differentiable H hreg h (1/512)
      hne (by norm_num) Th T (hholderh.continuousOn hα) (hholder.continuousOn hα) hlimh hlim
  have hr := costaGTHessianDifference_dyadic_limit_rate H α C hα h hne hs hbound z hz (Th z) (hlimh z hz)
  rw [heq hz] at hr
  simpa only [zero_add,Prod.mk_zero_zero,add_zero,costaGTTangentialDifferenceHessian,
    costaGTTangentialShift] using hr.trans_lt he


end SteklovLean.Costa
