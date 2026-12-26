module

public import SteklovLean.Costa.CatenoidExteriorGraph

@[expose] public section

/-! Smooth compactified radial remainders and quantitative catenoidal end estimates. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Filter Set Bornology
open scoped Topology ContDiff

lemma contDiffAt_costaHalfHeightRemainder_infty : ContDiffAt ℝ ∞ costaHalfHeightRemainder 0 := by
  have hQ : ContDiffAt ℝ ∞ costaHalfQuotientFactor 0 :=
    analyticAt_costaHalfQuotientFactor.contDiffAt.restrict_scalars ℝ
  have hn : costaHalfQuotientFactor 0 ≠ 0 := by rw [costaHalfQuotientFactor_zero]; exact e₁_ne_zero
  exact contDiffAt_const.mul ((hQ.norm ℂ hn).log (norm_ne_zero_iff.mpr hn))

/-- Smooth radial remainder in the actual inverted horizontal chart. -/
def costaHalfCompactRadialRemainder (q : ℂ) : ℝ :=
  costaCatenoidLogCoefficient * Real.log ‖costaHalfScaledHorizontalPosition (costaHalfInversionChart.symm q)‖ +
    costaHalfHeightRemainder (costaHalfInversionChart.symm q)

lemma costaHalfCompactRadialRemainder_zero : costaHalfCompactRadialRemainder 0 = costaHalfRadialConstant := by
  simp only [costaHalfCompactRadialRemainder, costaHalfInversionChart_symm_zero,
    costaHalfScaledHorizontalPosition_zero, costaHalfHeightRemainder,
    costaHalfQuotientFactor_zero]
  rfl

lemma contDiffAt_costaHalfCompactRadialRemainder :
    ContDiffAt ℝ ∞ costaHalfCompactRadialRemainder 0 := by
  have hS : ContDiffAt ℝ ∞ (fun q => costaHalfScaledHorizontalPosition (costaHalfInversionChart.symm q)) 0 := by
    have ho : ContDiffAt ℝ ∞ costaHalfScaledHorizontalPosition (costaHalfInversionChart.symm 0) := by
      rw [costaHalfInversionChart_symm_zero]
      exact contDiffAt_costaHalfScaledHorizontalPosition
    exact ho.comp 0 contDiffAt_costaHalfInversionChart_symm
  have hH : ContDiffAt ℝ ∞ (fun q => costaHalfHeightRemainder (costaHalfInversionChart.symm q)) 0 := by
    have ho : ContDiffAt ℝ ∞ costaHalfHeightRemainder (costaHalfInversionChart.symm 0) := by
      rw [costaHalfInversionChart_symm_zero]
      exact contDiffAt_costaHalfHeightRemainder_infty
    exact ho.comp 0 contDiffAt_costaHalfInversionChart_symm
  have hn : costaHalfScaledHorizontalPosition (costaHalfInversionChart.symm 0) ≠ 0 := by
    rw [costaHalfInversionChart_symm_zero, costaHalfScaledHorizontalPosition_zero]
    exact costaCatenoidHorizontalScale_ne_zero
  exact (contDiffAt_const.mul ((hS.norm ℂ hn).log (norm_ne_zero_iff.mpr hn))).add hH

lemma costaHalfGraphHeight_radial_eventuallyEq :
    (fun u : ℂ => costaHalfGraphHeight u + costaCatenoidLogCoefficient * Real.log ‖u‖)
      =ᶠ[cobounded ℂ] (fun u => costaHalfCompactRadialRemainder (costaCatenoidHorizontalInversion u)) := by
  filter_upwards [costaHalfGraphDisplacement_horizontal, costaHalfGraphDisplacement_eventually_ne_zero,
    tendsto_costaHalfGraphDisplacement.eventually costaVerticalLogPotential_half_expansion,
    eventually_cobounded_le_norm (E := ℂ) 1] with u hU hw0 he hnorm
  have hu0 : u ≠ 0 := by intro h; norm_num [h] at hnorm
  have hS := costaHalfScaledHorizontalPosition_eq hw0
  rw [hU] at hS
  change costaHalfGraphHeight u + _ = costaCatenoidLogCoefficient *
    Real.log ‖costaHalfScaledHorizontalPosition (costaHalfGraphDisplacement u)‖ +
      costaHalfHeightRemainder (costaHalfGraphDisplacement u)
  rw [costaHalfGraphHeight, he, hS, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hw0) (norm_ne_zero_iff.mpr hu0)]
  ring

lemma costaCatenoidHorizontalInversion_isBigO_inv :
    costaCatenoidHorizontalInversion =O[cobounded ℂ] (fun u : ℂ => u⁻¹) := by
  convert! (Asymptotics.isBigO_refl (fun u : ℂ => u⁻¹) (cobounded ℂ)).const_mul_left
    costaCatenoidHorizontalScale using 1

lemma costaHalfGraphHeight_radial_isBigO_inv :
    (fun u : ℂ => costaHalfGraphHeight u + costaCatenoidLogCoefficient * Real.log ‖u‖ - costaHalfRadialConstant)
      =O[cobounded ℂ] (fun u : ℂ => u⁻¹) := by
  have hJ : (fun q => costaHalfCompactRadialRemainder q - costaHalfRadialConstant)
      =O[𝓝 (0 : ℂ)] (fun q => q) := by
    simpa only [costaHalfCompactRadialRemainder_zero, sub_zero] using
      (contDiffAt_costaHalfCompactRadialRemainder.differentiableAt (by simp)).isBigO_sub
  have h := (hJ.comp_tendsto tendsto_costaCatenoidHorizontalInversion).trans
    costaCatenoidHorizontalInversion_isBigO_inv
  apply h.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [costaHalfGraphHeight_radial_eventuallyEq] with u hu
  rw [hu]
  rfl

lemma costaUpperGraphHeight_radial_isBigO_inv :
    (fun u : ℂ => costaUpperGraphHeight u - costaCatenoidLogCoefficient * Real.log ‖u‖ + costaHalfRadialConstant)
      =O[cobounded ℂ] (fun u : ℂ => u⁻¹) := by
  have h := (costaHalfGraphHeight_radial_isBigO_inv.comp_tendsto
    tendsto_negative_quarter_turn_cobounded).neg_left
  apply Asymptotics.IsBigO.of_norm_left
  apply Asymptotics.IsBigO.of_norm_right
  convert! h.norm_left.norm_right using 1
  · funext u
    simp [costaUpperGraphHeight]
    congr 1
    ring
  · funext u
    simp

lemma eventuallyEq_nhds_of_eventuallyEq_cobounded {E F : Type*} [NormedAddCommGroup E]
    {f g : E → F} (he : f =ᶠ[cobounded E] g) :
    ∀ᶠ u in cobounded E, f =ᶠ[𝓝 u] g := by
  obtain ⟨R, _, hR⟩ := (Filter.hasBasis_cobounded_norm (E := E)).mem_iff.mp he
  filter_upwards [eventually_cobounded_le_norm (E := E) (R + 1)] with u hu
  have hru : R < ‖u‖ := by linarith
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hru)] with v hv
  exact hR (le_of_lt hv)

lemma hasFDerivAt_costaCatenoidHorizontalInversion {u : ℂ} (hu : u ≠ 0) :
    HasFDerivAt costaCatenoidHorizontalInversion
      ((-(costaCatenoidHorizontalScale / u ^ 2)) • (1 : ℂ →L[ℝ] ℂ)) u := by
  have h := (hasDerivAt_inv hu).const_mul costaCatenoidHorizontalScale
  convert! h.complexToReal_fderiv using 1
  ext v
  simp [smul_eq_mul, div_eq_mul_inv]

lemma costaCatenoidHorizontalInversion_fderiv_isBigO :
    fderiv ℝ costaCatenoidHorizontalInversion =O[cobounded ℂ] (fun u : ℂ => ‖u⁻¹‖ ^ 2) := by
  apply Asymptotics.IsBigO.of_bound (‖costaCatenoidHorizontalScale‖ * ‖(1 : ℂ →L[ℝ] ℂ)‖)
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with u hnorm
  have hu : u ≠ 0 := by intro h; norm_num [h] at hnorm
  rw [(hasFDerivAt_costaCatenoidHorizontalInversion hu).fderiv, norm_smul]
  simp [norm_inv, div_eq_mul_inv]

lemma costaHalfCompactRadialRemainder_fderiv_bounded :
    fderiv ℝ costaHalfCompactRadialRemainder =O[𝓝 (0 : ℂ)] (fun _ => (1 : ℝ)) :=
  (contDiffAt_costaHalfCompactRadialRemainder.continuousAt_fderiv (by simp)).tendsto.isBigO_one ℝ

lemma costaHalfComposedRadialRemainder_fderiv_isBigO :
    fderiv ℝ (fun u => costaHalfCompactRadialRemainder (costaCatenoidHorizontalInversion u))
      =O[cobounded ℂ] (fun u : ℂ => ‖u⁻¹‖ ^ 2) := by
  have houter := (costaHalfCompactRadialRemainder_fderiv_bounded.comp_tendsto
    tendsto_costaCatenoidHorizontalInversion).norm_left
  have hprod := houter.mul costaCatenoidHorizontalInversion_fderiv_isBigO.norm_left
  have hbound : fderiv ℝ (fun u => costaHalfCompactRadialRemainder (costaCatenoidHorizontalInversion u))
      =O[cobounded ℂ] (fun u => ‖fderiv ℝ costaHalfCompactRadialRemainder (costaCatenoidHorizontalInversion u)‖ *
        ‖fderiv ℝ costaCatenoidHorizontalInversion u‖) := by
    apply Asymptotics.IsBigO.of_bound 1
    have hh : ∀ᶠ q in 𝓝 (0 : ℂ), ContDiffAt ℝ 1 costaHalfCompactRadialRemainder q :=
      (contDiffAt_costaHalfCompactRadialRemainder.of_le (by simp) : ContDiffAt ℝ 1 _ _).eventually (by norm_num)
    filter_upwards [tendsto_costaCatenoidHorizontalInversion.eventually hh,
      eventually_cobounded_le_norm (E := ℂ) 1] with u hheight hnorm
    have hu : u ≠ 0 := by intro h; norm_num [h] at hnorm
    have hd := fderiv_comp u (hheight.differentiableAt one_ne_zero)
      (hasFDerivAt_costaCatenoidHorizontalInversion hu).differentiableAt
    have hd' : fderiv ℝ (fun u => costaHalfCompactRadialRemainder (costaCatenoidHorizontalInversion u)) u =
        (fderiv ℝ costaHalfCompactRadialRemainder (costaCatenoidHorizontalInversion u)).comp
          (fderiv ℝ costaCatenoidHorizontalInversion u) := by
      convert! hd using 1
    rw [hd', one_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  convert! hbound.trans hprod using 1
  funext u
  simp

lemma costaHalfGraphHeight_radial_fderiv_isBigO_inv_sq :
    fderiv ℝ (fun u : ℂ => costaHalfGraphHeight u + costaCatenoidLogCoefficient * Real.log ‖u‖)
      =O[cobounded ℂ] (fun u : ℂ => ‖u⁻¹‖ ^ 2) := by
  apply costaHalfComposedRadialRemainder_fderiv_isBigO.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [eventuallyEq_nhds_of_eventuallyEq_cobounded
    costaHalfGraphHeight_radial_eventuallyEq] with u hu
  exact hu.fderiv_eq.symm


end SteklovLean.Costa
