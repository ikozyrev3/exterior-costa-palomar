module

public import SteklovLean.Costa.EuclideanParametrization
public import SteklovLean.Costa.HalfPeriodPositivity
public import SteklovLean.Costa.PrimitiveSymmetries

@[expose] public section

/-! Actual analytic factors at the catenoidal puncture `1/2`. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Filter
open scoped Topology

lemma analyticAt_wp_half : AnalyticAt ℂ wp (1 / 2) :=
  squarePeriods.analyticOnNhd_weierstrassP _ half_not_mem_squareLattice

lemma deriv_wpPrime_half : deriv wpPrime (1 / 2) = 4 * e₁ ^ 2 := by
  have h := (hasDerivAt_wpPrime_regular half_not_mem_squareLattice).deriv
  change deriv wpPrime (1 / 2) = 6 * e₁ ^ 2 - 2 * e₁ ^ 2 at h
  rw [h]
  ring

lemma wp_half_shift_deriv : deriv (fun w : ℂ => wp (1 / 2 + w)) 0 = 0 := by
  rw [deriv_comp_const_add, add_zero, deriv_wp]
  exact wpPrime_half

lemma wp_half_shift_second_deriv : iteratedDeriv 2 (fun w : ℂ => wp (1 / 2 + w)) 0 =
    4 * e₁ ^ 2 := by
  rw [iteratedDeriv_comp_const_add]
  simpa only [add_zero, iteratedDeriv_succ', iteratedDeriv_zero, deriv_wp] using deriv_wpPrime_half

lemma exists_costaHalfWpFactor :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ A 0 = 2 * e₁ ^ 2 ∧
      ∀ w : ℂ, wp (1 / 2 + w) - e₁ = w ^ 2 * A w := by
  have ha : AnalyticAt ℂ (fun w : ℂ => wp (1 / 2 + w)) 0 := by
    have ho : AnalyticAt ℂ wp ((1 / 2 : ℂ) + 0) := by
      simpa only [add_zero] using analyticAt_wp_half
    exact ho.comp (f := fun w : ℂ => 1 / 2 + w) (x := 0)
      (show AnalyticAt ℂ (fun w : ℂ => 1 / 2 + w) 0 by fun_prop)
  obtain ⟨F, hF, he⟩ := ha.exists_eq_sum_add_pow_mul 3
  refine ⟨fun w => 2 * e₁ ^ 2 + w * F w, by fun_prop, by simp, ?_⟩
  intro w
  have h := he w
  have hs : (∑ i ∈ Finset.range 3, (w ^ i / (i.factorial : ℂ)) *
      iteratedDeriv i (fun w : ℂ => wp (1 / 2 + w)) 0) = e₁ + 2 * e₁ ^ 2 * w ^ 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
      iteratedDeriv_one, wp_half_shift_deriv, wp_half_shift_second_deriv, add_zero]
    norm_num [show wp (1 / 2) = e₁ from rfl]
    ring
  simp only [smul_eq_mul] at h
  rw [hs] at h
  rw [h]
  ring

/-- Analytic factor obtained from Taylor's theorem for the actual wp. -/
def costaHalfWpFactor : ℂ → ℂ := exists_costaHalfWpFactor.choose

lemma analyticAt_costaHalfWpFactor : AnalyticAt ℂ costaHalfWpFactor 0 :=
  exists_costaHalfWpFactor.choose_spec.1

lemma costaHalfWpFactor_zero : costaHalfWpFactor 0 = 2 * e₁ ^ 2 :=
  exists_costaHalfWpFactor.choose_spec.2.1

lemma wp_half_factor (w : ℂ) : wp (1 / 2 + w) - e₁ = w ^ 2 * costaHalfWpFactor w :=
  exists_costaHalfWpFactor.choose_spec.2.2 w


/-- Analytic coefficient in the quadratic vanishing of the actual vertical quotient. -/
def costaHalfQuotientFactor (w : ℂ) : ℂ :=
  costaHalfWpFactor w / (wp (1 / 2 + w) + e₁)

lemma analyticAt_costaHalfQuotientFactor : AnalyticAt ℂ costaHalfQuotientFactor 0 := by
  have ho : AnalyticAt ℂ wp ((1 / 2 : ℂ) + 0) := by
    simpa only [add_zero] using analyticAt_wp_half
  have hp := ho.comp (f := fun w : ℂ => 1 / 2 + w) (x := 0)
    (show AnalyticAt ℂ (fun w : ℂ => 1 / 2 + w) 0 by fun_prop)
  have hn : wp (1 / 2 + 0) + e₁ ≠ 0 := by
    rw [add_zero]
    change e₁ + e₁ ≠ 0
    simpa only [← two_mul] using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) e₁_ne_zero
  exact analyticAt_costaHalfWpFactor.div (hp.add analyticAt_const) hn

lemma costaHalfQuotientFactor_zero : costaHalfQuotientFactor 0 = e₁ := by
  rw [costaHalfQuotientFactor, costaHalfWpFactor_zero]
  rw [add_zero]
  change 2 * e₁ ^ 2 / (e₁ + e₁) = e₁
  field_simp
  ring

lemma costaVerticalQuotient_half_factor (w : ℂ) :
    costaVerticalQuotient (1 / 2 + w) = w ^ 2 * costaHalfQuotientFactor w := by
  unfold costaVerticalQuotient costaHalfQuotientFactor
  rw [wp_half_factor]
  ring

/-- Actual real coefficient of log|w| at the half-period end. -/
def costaCatenoidLogCoefficient : ℝ := (costaA / (4 * e₁)).re

lemma costaCatenoidLogCoefficient_eq :
    costaCatenoidLogCoefficient = 2 * (costaA / (8 * e₁)).re := by
  have h : costaA / (4 * e₁) = 2 * (costaA / (8 * e₁)) := by ring
  simpa [costaCatenoidLogCoefficient] using congrArg Complex.re h

lemma costaCatenoidLogCoefficient_pos : 0 < costaCatenoidLogCoefficient := by
  unfold costaCatenoidLogCoefficient
  norm_num only [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im, e₁_im, costaA_im, mul_zero, zero_mul, sub_zero, zero_div, add_zero]
  apply div_pos
  · exact mul_pos costaA_re_pos (mul_pos (by norm_num) e₁_re_pos)
  · exact Complex.normSq_pos.mpr (mul_ne_zero (by norm_num) e₁_ne_zero)

/-- Smooth finite part after removing the catenoidal logarithmic height. -/
def costaHalfHeightRemainder (w : ℂ) : ℝ :=
  (costaA / (8 * e₁)).re * Real.log ‖costaHalfQuotientFactor w‖

lemma contDiffAt_costaHalfHeightRemainder : ContDiffAt ℝ 2 costaHalfHeightRemainder 0 := by
  have hQ : ContDiffAt ℝ 2 costaHalfQuotientFactor 0 :=
    analyticAt_costaHalfQuotientFactor.contDiffAt.restrict_scalars ℝ
  have hn : costaHalfQuotientFactor 0 ≠ 0 := by rw [costaHalfQuotientFactor_zero]; exact e₁_ne_zero
  exact contDiffAt_const.mul ((hQ.norm ℂ hn).log (norm_ne_zero_iff.mpr hn))

lemma costaVerticalLogPotential_half_expansion :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), costaVerticalLogPotential (1 / 2 + w) =
      costaCatenoidLogCoefficient * Real.log ‖w‖ + costaHalfHeightRemainder w := by
  have hn : ∀ᶠ w in 𝓝 (0 : ℂ), costaHalfQuotientFactor w ≠ 0 :=
    analyticAt_costaHalfQuotientFactor.continuousAt.eventually
      (isOpen_compl_singleton.mem_nhds (by rw [costaHalfQuotientFactor_zero]; exact e₁_ne_zero))
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hB hw
  rw [costaVerticalLogPotential, costaVerticalQuotient_half_factor, norm_mul, norm_pow,
    Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)) (norm_ne_zero_iff.mpr hB),
    Real.log_pow, costaCatenoidLogCoefficient_eq, costaHalfHeightRemainder]
  ring

lemma tendsto_costaHalfHeightRemainder :
    Tendsto costaHalfHeightRemainder (𝓝 (0 : ℂ))
      (𝓝 ((costaA / (8 * e₁)).re * Real.log ‖e₁‖)) := by
  simpa [costaHalfHeightRemainder, costaHalfQuotientFactor_zero] using
    contDiffAt_costaHalfHeightRemainder.continuousAt.tendsto

lemma tendsto_costaVerticalLogPotential_half :
    Tendsto (fun w : ℂ => costaVerticalLogPotential (1 / 2 + w)) (𝓝[≠] 0) atBot := by
  have hl : Tendsto (fun w : ℂ => Real.log ‖w‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  have hm : Tendsto (fun w : ℂ => costaCatenoidLogCoefficient * Real.log ‖w‖)
      (𝓝[≠] 0) atBot := by
    simpa only [mul_comm] using hl.atBot_mul_const costaCatenoidLogCoefficient_pos
  have hr : Tendsto costaHalfHeightRemainder (𝓝[≠] (0 : ℂ))
      (𝓝 ((costaA / (8 * e₁)).re * Real.log ‖e₁‖)) :=
    tendsto_costaHalfHeightRemainder.mono_left nhdsWithin_le_nhds
  apply tendsto_atBot.2
  intro b
  filter_upwards [tendsto_atBot.1 hm (b - ((costaA / (8 * e₁)).re * Real.log ‖e₁‖ + 1)),
    hr.eventually (gt_mem_nhds (lt_add_one _)), costaVerticalLogPotential_half_expansion]
    with w hmain hrem he
  rw [he]
  linarith

lemma tendsto_costaVerticalLogPotential_I_half :
    Tendsto (fun w : ℂ => costaVerticalLogPotential (I / 2 + w)) (𝓝[≠] 0) atTop := by
  have ht0 : Tendsto (fun w : ℂ => -I * w) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun w : ℂ => -I * w) 0 := by fun_prop
    simpa only [mul_zero] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have ht : Tendsto (fun w : ℂ => -I * w) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨ht0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw
  have h := (tendsto_neg_atBot_atTop.comp tendsto_costaVerticalLogPotential_half).comp ht
  convert! h using 1
  funext w
  have he : I / 2 + w = I * (1 / 2 + -I * w) := by
    ring_nf
    simp [I_sq]
  rw [he, costaVerticalLogPotential_I_mul]
  rfl

lemma costaVerticalLogPotential_abs_le_norm (z : ℂ) :
    |costaVerticalLogPotential z| ≤ ‖costaEuclideanCover z‖ := by
  have he := EuclideanSpace.real_norm_sq_eq (costaEuclideanCover z)
  simp only [Fin.sum_univ_three, costaEuclideanCover_apply] at he
  have hz : costaGlobalParametrization z 2 = costaVerticalLogPotential z := rfl
  rw [hz] at he
  have hsq : costaVerticalLogPotential z ^ 2 ≤ ‖costaEuclideanCover z‖ ^ 2 := by
    nlinarith [sq_nonneg (costaGlobalParametrization z 0),
      sq_nonneg (costaGlobalParametrization z 1)]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa only [sq_abs] using hsq)

lemma tendsto_norm_costaEuclideanCover_half :
    Tendsto (fun w : ℂ => ‖costaEuclideanCover (1 / 2 + w)‖) (𝓝[≠] 0) atTop := by
  apply tendsto_atTop_mono _ (tendsto_neg_atBot_atTop.comp tendsto_costaVerticalLogPotential_half)
  intro w
  exact (neg_le_abs _).trans (costaVerticalLogPotential_abs_le_norm _)

lemma tendsto_norm_costaEuclideanCover_I_half :
    Tendsto (fun w : ℂ => ‖costaEuclideanCover (I / 2 + w)‖) (𝓝[≠] 0) atTop := by
  apply tendsto_atTop_mono _ tendsto_costaVerticalLogPotential_I_half
  intro w
  exact (le_abs_self _).trans (costaVerticalLogPotential_abs_le_norm _)

end SteklovLean.Costa
