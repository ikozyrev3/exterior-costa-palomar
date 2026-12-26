module

public import SteklovLean.Costa.CatenoidEndEstimates
public import SteklovLean.Costa.PlanarExteriorGraph

@[expose] public section

/-! Smoothness on fixed exterior regions, obtained from real analytic inverse charts. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set Filter Bornology
open scoped Topology ContDiff ComplexConjugate

lemma contDiffAt_costaPlanarPositionRemainder_analytic :
    ContDiffAt ℝ ω costaPlanarPositionRemainder 0 := by
  have hp : ContDiffAt ℝ ω wpPlanarPrimitive 0 :=
    analyticAt_wpPlanarPrimitive.contDiffAt.restrict_scalars ℝ
  have hc : ContDiffAt ℝ ω costaPlanarHorizontalCorrection 0 :=
    analyticAt_costaPlanarHorizontalCorrection.contDiffAt.restrict_scalars ℝ
  have hconj : ContDiffAt ℝ ω (fun z => conj (wpPlanarPrimitive z)) 0 :=
    Complex.conjCLE.contDiff.contDiffAt.comp 0 hp
  unfold costaPlanarPositionRemainder
  fun_prop

lemma contDiffAt_costaPlanarInversion_analytic : ContDiffAt ℝ ω costaPlanarInversion 0 := by
  have hc : ContDiffAt ℝ ω (fun z => conj (costaPlanarPositionRemainder z)) 0 :=
    Complex.conjCLE.contDiff.contDiffAt.comp 0 contDiffAt_costaPlanarPositionRemainder_analytic
  unfold costaPlanarInversion
  simp only [div_eq_mul_inv]
  fun_prop (disch := simp)

lemma contDiffAt_costaPlanarInverse_analytic :
    ContDiffAt ℝ ω (costaPlanarInversionChart.symm : ℂ → ℂ) 0 := by
  apply costaPlanarInversionChart.contDiffAt_symm
    (f₀' := ContinuousLinearEquiv.refl ℝ ℂ) zero_mem_costaPlanarInversionChart_target
  · simp only [costaPlanarInversionChart_coe, costaPlanarInversionChart_symm_zero]
    convert! hasFDerivAt_costaPlanarInversion using 1
  · simpa only [costaPlanarInversionChart_coe, costaPlanarInversionChart_symm_zero] using
      contDiffAt_costaPlanarInversion_analytic

lemma contDiffAt_costaPlanarHeight_analytic : ContDiffAt ℝ ω costaPlanarHeight 0 := by
  have hQ : ContDiffAt ℝ ω costaPlanarHeightQuotient 0 :=
    analyticAt_costaPlanarHeightQuotient.contDiffAt.restrict_scalars ℝ
  have hn : costaPlanarHeightQuotient 0 ≠ 0 := by rw [costaPlanarHeightQuotient_zero]; norm_num
  exact contDiffAt_const.mul ((hQ.norm ℂ hn).log (norm_ne_zero_iff.mpr hn))

lemma contDiffAt_costaPlanarChartHeight_analytic : ContDiffAt ℝ ω costaPlanarChartHeight 0 := by
  exact (costaPlanarInversionChart_symm_zero ▸ contDiffAt_costaPlanarHeight_analytic).comp 0
    contDiffAt_costaPlanarInverse_analytic

lemma costaPlanarGraphHeight_eventually_smooth :
    ∀ᶠ u in cobounded ℂ, ContDiffAt ℝ ∞ costaPlanarGraphHeight u := by
  have hh : ∀ᶠ q in 𝓝 (0 : ℂ), ContDiffAt ℝ ω costaPlanarChartHeight q :=
    contDiffAt_costaPlanarChartHeight_analytic.eventually (by simp)
  filter_upwards [tendsto_costaHorizontalInversion.eventually hh,
    eventually_cobounded_le_norm (E := ℂ) 1] with u hheight hnorm
  have hu : u ≠ 0 := by intro h; norm_num [h] at hnorm
  have hc : ContDiffAt ℝ ∞ (conj : ℂ → ℂ) u := Complex.conjCLE.contDiff.contDiffAt
  have hj : ContDiffAt ℝ ∞ costaHorizontalInversion u := by
    unfold costaHorizontalInversion
    simp only [div_eq_mul_inv]
    fun_prop (disch := simpa using hu)
  exact (hheight.of_le (by simp)).comp u hj

lemma contDiffAt_costaHalfScaledHorizontalPosition_analytic :
    ContDiffAt ℝ ω costaHalfScaledHorizontalPosition 0 := by
  have ho : ContDiffAt ℝ ω wpPrimitive ((1 / 2 : ℂ) + 0) := by
    simpa only [add_zero] using analyticAt_wpPrimitive_half.contDiffAt.restrict_scalars ℝ
  have hp : ContDiffAt ℝ ω (fun w : ℂ => wpPrimitive (1 / 2 + w)) 0 :=
    ho.comp 0 (show ContDiffAt ℝ ω (fun w : ℂ => 1 / 2 + w) 0 by fun_prop)
  have hconj : ContDiffAt ℝ ω (fun w : ℂ => conj (wpPrimitive (1 / 2 + w))) 0 :=
    Complex.conjCLE.contDiff.contDiffAt.comp 0 hp
  have hF : ContDiffAt ℝ ω costaHalfHorizontalFactor 0 :=
    analyticAt_costaHalfHorizontalFactor.contDiffAt.restrict_scalars ℝ
  unfold costaHalfScaledHorizontalPosition
  fun_prop

lemma contDiffAt_costaHalfInversion_analytic : ContDiffAt ℝ ω costaHalfInversion 0 := by
  have := contDiffAt_costaHalfScaledHorizontalPosition_analytic
  have hn : costaHalfScaledHorizontalPosition 0 ≠ 0 := by
    rw [costaHalfScaledHorizontalPosition_zero]
    exact costaCatenoidHorizontalScale_ne_zero
  unfold costaHalfInversion
  simp only [div_eq_mul_inv]
  fun_prop

lemma contDiffAt_costaHalfInverse_analytic :
    ContDiffAt ℝ ω (costaHalfInversionChart.symm : ℂ → ℂ) 0 := by
  apply costaHalfInversionChart.contDiffAt_symm
    (f₀' := ContinuousLinearEquiv.refl ℝ ℂ) zero_mem_costaHalfInversionChart_target
  · simp only [costaHalfInversionChart_coe, costaHalfInversionChart_symm_zero]
    convert! hasFDerivAt_costaHalfInversion using 1
  · simpa only [costaHalfInversionChart_coe, costaHalfInversionChart_symm_zero] using
      contDiffAt_costaHalfInversion_analytic

lemma contDiffAt_costaHalfHeightRemainder_analytic : ContDiffAt ℝ ω costaHalfHeightRemainder 0 := by
  have hQ : ContDiffAt ℝ ω costaHalfQuotientFactor 0 :=
    analyticAt_costaHalfQuotientFactor.contDiffAt.restrict_scalars ℝ
  have hn : costaHalfQuotientFactor 0 ≠ 0 := by rw [costaHalfQuotientFactor_zero]; exact e₁_ne_zero
  exact contDiffAt_const.mul ((hQ.norm ℂ hn).log (norm_ne_zero_iff.mpr hn))

lemma contDiffAt_costaHalfCompactRadialRemainder_analytic :
    ContDiffAt ℝ ω costaHalfCompactRadialRemainder 0 := by
  have hS : ContDiffAt ℝ ω (fun q => costaHalfScaledHorizontalPosition (costaHalfInversionChart.symm q)) 0 := by
    have ho : ContDiffAt ℝ ω costaHalfScaledHorizontalPosition (costaHalfInversionChart.symm 0) := by
      rw [costaHalfInversionChart_symm_zero]
      exact contDiffAt_costaHalfScaledHorizontalPosition_analytic
    exact ho.comp 0 contDiffAt_costaHalfInverse_analytic
  have hH : ContDiffAt ℝ ω (fun q => costaHalfHeightRemainder (costaHalfInversionChart.symm q)) 0 := by
    have ho : ContDiffAt ℝ ω costaHalfHeightRemainder (costaHalfInversionChart.symm 0) := by
      rw [costaHalfInversionChart_symm_zero]
      exact contDiffAt_costaHalfHeightRemainder_analytic
    exact ho.comp 0 contDiffAt_costaHalfInverse_analytic
  have hn : costaHalfScaledHorizontalPosition (costaHalfInversionChart.symm 0) ≠ 0 := by
    rw [costaHalfInversionChart_symm_zero, costaHalfScaledHorizontalPosition_zero]
    exact costaCatenoidHorizontalScale_ne_zero
  exact (contDiffAt_const.mul ((hS.norm ℂ hn).log (norm_ne_zero_iff.mpr hn))).add hH

lemma costaHalfGraphHeight_eventually_smooth :
    ∀ᶠ u in cobounded ℂ, ContDiffAt ℝ ∞ costaHalfGraphHeight u := by
  have hh : ∀ᶠ q in 𝓝 (0 : ℂ), ContDiffAt ℝ ω costaHalfCompactRadialRemainder q :=
    contDiffAt_costaHalfCompactRadialRemainder_analytic.eventually (by simp)
  filter_upwards [tendsto_costaCatenoidHorizontalInversion.eventually hh,
    eventuallyEq_nhds_of_eventuallyEq_cobounded costaHalfGraphHeight_radial_eventuallyEq,
    eventually_cobounded_le_norm (E := ℂ) 1] with u hJ he hnorm
  have hu : u ≠ 0 := by intro h; norm_num [h] at hnorm
  have hj : ContDiffAt ℝ ∞ costaCatenoidHorizontalInversion u := by
    unfold costaCatenoidHorizontalInversion
    simp only [div_eq_mul_inv]
    fun_prop
  have hlog : ContDiffAt ℝ ∞ (fun u : ℂ => Real.log ‖u‖) u :=
    (contDiffAt_id.norm ℂ hu).log (norm_ne_zero_iff.mpr hu)
  have hc : ContDiffAt ℝ ∞ (fun v => costaHalfCompactRadialRemainder
      (costaCatenoidHorizontalInversion v) - costaCatenoidLogCoefficient * Real.log ‖v‖) u :=
    ((hJ.of_le (by simp)).comp u hj).sub (contDiffAt_const.mul hlog)
  apply hc.congr_of_eventuallyEq
  filter_upwards [he] with v hv
  linear_combination hv

lemma costaUpperGraphHeight_eventually_smooth :
    ∀ᶠ u in cobounded ℂ, ContDiffAt ℝ ∞ costaUpperGraphHeight u := by
  filter_upwards [tendsto_negative_quarter_turn_cobounded.eventually
    costaHalfGraphHeight_eventually_smooth] with u hu
  exact (hu.comp u (show ContDiffAt ℝ ∞ (fun u : ℂ => -I * u) u by fun_prop)).neg


end SteklovLean.Costa
