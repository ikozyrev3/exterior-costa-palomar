module

public import SteklovLean.Costa.PlanarExteriorGraph
public import SteklovLean.Costa.SaddleSourceExpansions

@[expose] public section

/-! Quantitative estimates for the actual planar end through its inversion chart. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set Filter Bornology
open scoped Topology ContDiff ComplexConjugate

lemma costaPlanarHeightQuotient_quadratic_remainder :
    (fun z : ℂ => costaPlanarHeightQuotient z - 1) =O[𝓝 0] (fun z => ‖z‖ ^ 2) := by
  have h := analytic_linear_taylor analyticAt_costaPlanarHeightQuotient
  rw [hasDerivAt_costaPlanarHeightQuotient.deriv, costaPlanarHeightQuotient_zero] at h
  simpa only [zero_add, zero_mul, add_zero] using h

lemma costaPlanarHeight_isBigO_quadratic :
    costaPlanarHeight =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 2) := by
  have hlog := (hasFDerivAt_complex_log_norm (by norm_num : (1 : ℂ) ≠ 0)).isBigO_sub
  have ht : Tendsto costaPlanarHeightQuotient (𝓝 (0 : ℂ)) (𝓝 1) := by
    simpa only [costaPlanarHeightQuotient_zero] using analyticAt_costaPlanarHeightQuotient.continuousAt.tendsto
  have h := (hlog.comp_tendsto ht).trans costaPlanarHeightQuotient_quadratic_remainder
  have h' := h.const_mul_left (costaA / (8 * e₁)).re
  convert! h' using 1
  funext z
  simp [costaPlanarHeight]

lemma costaPlanarChartHeight_isBigO_quadratic :
    costaPlanarChartHeight =O[𝓝 (0 : ℂ)] (fun q => ‖q‖ ^ 2) := by
  have hi : (costaPlanarInversionChart.symm : ℂ → ℂ) =O[𝓝 0] (fun q => q) := by
    simpa only [costaPlanarInversionChart_symm_zero, sub_zero] using
      (contDiffAt_costaPlanarInversionChart_symm.differentiableAt (by simp)).isBigO_sub
  have ht : Tendsto (costaPlanarInversionChart.symm : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
    simpa only [costaPlanarInversionChart_symm_zero] using
      contDiffAt_costaPlanarInversionChart_symm.continuousAt.tendsto
  convert! (costaPlanarHeight_isBigO_quadratic.comp_tendsto ht).trans
    (hi.norm_left.norm_right.pow 2) using 1

lemma costaPlanarGraphHeight_isBigO_inv_sq :
    costaPlanarGraphHeight =O[cobounded ℂ] (fun u : ℂ => ‖u⁻¹‖ ^ 2) := by
  have h := costaPlanarChartHeight_isBigO_quadratic.comp_tendsto tendsto_costaHorizontalInversion
  have hj : (fun u : ℂ => ‖costaHorizontalInversion u‖ ^ 2) =O[cobounded ℂ]
      (fun u : ℂ => ‖u⁻¹‖ ^ 2) := by
    have he : (fun u : ℂ => ‖costaHorizontalInversion u‖ ^ 2) =
        (fun u : ℂ => (1 / 4 : ℝ) * ‖u⁻¹‖ ^ 2) := by
      funext u
      simp [costaHorizontalInversion, norm_inv, div_eq_mul_inv]
      ring
    rw [he]
    exact (Asymptotics.isBigO_refl _ _).const_mul_left (1 / 4)
  convert! h.trans hj using 1

lemma costaPlanarChartHeight_fderiv_isBigO :
    fderiv ℝ costaPlanarChartHeight =O[𝓝 (0 : ℂ)] (fun q => q) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ costaPlanarChartHeight) 0 :=
    (contDiffAt_costaPlanarChartHeight.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h0 := hasFDerivAt_costaPlanarChartHeight.fderiv
  simpa only [h0, sub_zero] using hd.isBigO_sub

lemma hasFDerivAt_costaHorizontalInversion {u : ℂ} (hu : u ≠ 0) :
    HasFDerivAt costaHorizontalInversion
      ((1 / (2 * (conj u) ^ 2)) • Complex.conjCLE.toContinuousLinearMap) u := by
  have hcu : conj u ≠ 0 := by simpa using hu
  have hg : HasDerivAt (fun z : ℂ => -1 / (2 * z)) (1 / (2 * (conj u) ^ 2)) (conj u) := by
    have h := (((hasDerivAt_id (conj u)).const_mul 2).inv (mul_ne_zero (by norm_num) hcu)).neg
    convert! h using 1
    · funext z; simp [div_eq_mul_inv]
    · simp only [id_eq]
      field_simp [hcu]
  convert! hg.complexToReal_fderiv.comp u Complex.conjCLE.hasFDerivAt using 1

lemma costaHorizontalInversion_fderiv_isBigO :
    fderiv ℝ costaHorizontalInversion =O[cobounded ℂ] (fun u : ℂ => ‖u⁻¹‖ ^ 2) := by
  apply Asymptotics.IsBigO.of_bound (‖Complex.conjCLE.toContinuousLinearMap‖ / 2)
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with u hnorm
  have hu : u ≠ 0 := by intro h; norm_num [h] at hnorm
  rw [(hasFDerivAt_costaHorizontalInversion hu).fderiv, norm_smul]
  have hnormscalar : ‖(1 / (2 * (conj u) ^ 2) : ℂ)‖ = ‖u⁻¹‖ ^ 2 / 2 := by
    simp [norm_inv, div_eq_mul_inv]
  rw [hnormscalar, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact le_of_eq (by ring)

lemma costaHorizontalInversion_isBigO_inv :
    costaHorizontalInversion =O[cobounded ℂ] (fun u : ℂ => u⁻¹) := by
  apply Asymptotics.IsBigO.of_bound (1 / 2)
  apply Eventually.of_forall
  intro u
  simp [costaHorizontalInversion, norm_inv, div_eq_mul_inv]
  exact le_of_eq (mul_comm _ _)

lemma costaPlanarGraphHeight_fderiv_isBigO_inv_cube :
    fderiv ℝ costaPlanarGraphHeight =O[cobounded ℂ] (fun u : ℂ => ‖u⁻¹‖ ^ 3) := by
  have houter := ((costaPlanarChartHeight_fderiv_isBigO.comp_tendsto
    tendsto_costaHorizontalInversion).trans costaHorizontalInversion_isBigO_inv).norm_left.norm_right
  have hprod := houter.mul costaHorizontalInversion_fderiv_isBigO.norm_left
  have hbound : fderiv ℝ costaPlanarGraphHeight =O[cobounded ℂ]
      (fun u => ‖fderiv ℝ costaPlanarChartHeight (costaHorizontalInversion u)‖ *
        ‖fderiv ℝ costaHorizontalInversion u‖) := by
    apply Asymptotics.IsBigO.of_bound 1
    have hh : ∀ᶠ q in 𝓝 (0 : ℂ), ContDiffAt ℝ 1 costaPlanarChartHeight q :=
      (contDiffAt_costaPlanarChartHeight.of_le (by simp) : ContDiffAt ℝ 1 _ _).eventually (by norm_num)
    filter_upwards [tendsto_costaHorizontalInversion.eventually hh,
      eventually_cobounded_le_norm (E := ℂ) 1] with u hheight hnorm
    have hu : u ≠ 0 := by intro h; norm_num [h] at hnorm
    have hd : fderiv ℝ costaPlanarGraphHeight u =
        (fderiv ℝ costaPlanarChartHeight (costaHorizontalInversion u)).comp
          (fderiv ℝ costaHorizontalInversion u) := by
      convert! fderiv_comp u (hheight.differentiableAt one_ne_zero)
        (hasFDerivAt_costaHorizontalInversion hu).differentiableAt using 1
    rw [hd, one_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  convert! hbound.trans hprod using 1
  funext u
  ring

lemma exists_costaPlanarHeight_and_slope_bounds :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ u : ℂ, R ≤ ‖u‖ →
      |costaPlanarGraphHeight u| ≤ C * ‖u⁻¹‖ ^ 2 ∧
      ‖fderiv ℝ costaPlanarGraphHeight u‖ ≤ C * ‖u⁻¹‖ ^ 3 ∧
      ContDiffAt ℝ 2 costaPlanarGraphHeight u := by
  obtain ⟨C₀, hC₀, h₀⟩ := costaPlanarGraphHeight_isBigO_inv_sq.exists_pos
  obtain ⟨C₁, hC₁, h₁⟩ := costaPlanarGraphHeight_fderiv_isBigO_inv_cube.exists_pos
  have h := h₀.bound.and (h₁.bound.and costaPlanarGraphHeight_eventually_contDiffAt)
  obtain ⟨r, _, hr⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).mem_iff.mp h
  refine ⟨max C₀ C₁, max r 1, lt_of_lt_of_le hC₀ (le_max_left _ _),
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro u hu
  have hv := hr (le_trans (le_max_left _ _) hu)
  have hv₀ : |costaPlanarGraphHeight u| ≤ C₀ * ‖u⁻¹‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using hv.1
  have hv₁ : ‖fderiv ℝ costaPlanarGraphHeight u‖ ≤ C₁ * ‖u⁻¹‖ ^ 3 := by
    simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using hv.2.1
  exact ⟨hv₀.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
    hv₁.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg _) _)), hv.2.2⟩

end SteklovLean.Costa
