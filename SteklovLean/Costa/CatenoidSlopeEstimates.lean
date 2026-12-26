module

public import SteklovLean.Costa.CatenoidEndEstimates

@[expose] public section

/-! Actual catenoidal graph slopes, including the logarithmic principal part. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Filter Bornology
open scoped Topology ContDiff

lemma log_norm_fderiv_isBigO_inv :
    fderiv ℝ (fun u : ℂ => Real.log ‖u‖) =O[cobounded ℂ] (fun u : ℂ => u⁻¹) := by
  apply Asymptotics.IsBigO.of_bound (‖Complex.reCLM‖ * ‖(1 : ℂ →L[ℝ] ℂ)‖)
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with u hnorm
  have hu : u ≠ 0 := by intro h; norm_num [h] at hnorm
  have hd : fderiv ℝ (fun u : ℂ => Real.log ‖u‖) u =
      Complex.reCLM.comp ((u⁻¹) • (1 : ℂ →L[ℝ] ℂ)) := by
    convert! (hasFDerivAt_complex_log_norm hu).fderiv using 1
  rw [hd]
  calc
    _ ≤ ‖Complex.reCLM‖ * ‖(u⁻¹) • (1 : ℂ →L[ℝ] ℂ)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = _ := by rw [norm_smul]; ring

lemma inverse_norm_sq_isBigO_inv :
    (fun u : ℂ => ‖u⁻¹‖ ^ 2) =O[cobounded ℂ] (fun u : ℂ => u⁻¹) := by
  apply Asymptotics.IsBigO.of_bound 1
  have hi : Tendsto (fun u : ℂ => ‖u⁻¹‖) (cobounded ℂ) (𝓝 0) := by
    simpa only [norm_zero] using (tendsto_inv₀_cobounded (α := ℂ)).norm
  filter_upwards [hi.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with u hu
  simp only [Real.norm_eq_abs, abs_pow, abs_norm, one_mul]
  nlinarith [norm_nonneg (u⁻¹)]

lemma costaHalfGraphHeight_fderiv_isBigO_inv :
    fderiv ℝ costaHalfGraphHeight =O[cobounded ℂ] (fun u : ℂ => u⁻¹) := by
  have hrad := costaHalfGraphHeight_radial_fderiv_isBigO_inv_sq.trans inverse_norm_sq_isBigO_inv
  have hlog := log_norm_fderiv_isBigO_inv.const_smul_left costaCatenoidLogCoefficient
  apply (hrad.sub hlog).congr' _ Filter.EventuallyEq.rfl
  filter_upwards [costaHalfGraphHeight_eventually_contDiffAt,
    eventually_cobounded_le_norm (E := ℂ) 1] with u hheight hnorm
  have hu : u ≠ 0 := by intro h; norm_num [h] at hnorm
  have h₀ := (hheight.differentiableAt (by norm_num)).hasFDerivAt
  have h₁ := (hasFDerivAt_complex_log_norm hu).const_mul costaCatenoidLogCoefficient
  have hs := (h₀.add h₁).fderiv
  have hl := (hasFDerivAt_complex_log_norm hu).fderiv
  have hs' : fderiv ℝ (fun u : ℂ => costaHalfGraphHeight u + costaCatenoidLogCoefficient * Real.log ‖u‖) u =
      fderiv ℝ costaHalfGraphHeight u + costaCatenoidLogCoefficient • fderiv ℝ (fun u : ℂ => Real.log ‖u‖) u := by
    rw [hl]
    convert! hs using 1
  change fderiv ℝ (fun u : ℂ => costaHalfGraphHeight u + costaCatenoidLogCoefficient * Real.log ‖u‖) u -
    costaCatenoidLogCoefficient • fderiv ℝ (fun u : ℂ => Real.log ‖u‖) u = _
  rw [hs']
  simp

/-- Constant rotation preserves radial derivative decay; the output sign is explicit. -/
lemma fderiv_neg_quarter_turn_isBigO {f : ℂ → ℝ} (n : ℕ)
    (hd : ∀ᶠ u in cobounded ℂ, DifferentiableAt ℝ f u)
    (hf : fderiv ℝ f =O[cobounded ℂ] (fun u : ℂ => ‖u⁻¹‖ ^ n)) :
    fderiv ℝ (fun u : ℂ => -f (-I * u)) =O[cobounded ℂ] (fun u : ℂ => ‖u⁻¹‖ ^ n) := by
  let L : ℂ →L[ℝ] ℂ := (-I) • (1 : ℂ →L[ℝ] ℂ)
  have hb : fderiv ℝ (fun u : ℂ => -f (-I * u)) =O[cobounded ℂ]
      (fun u : ℂ => fderiv ℝ f (-I * u)) := by
    apply Asymptotics.IsBigO.of_bound ‖L‖
    filter_upwards [tendsto_negative_quarter_turn_cobounded.eventually hd] with u hu
    have he : fderiv ℝ (fun u : ℂ => -f (-I * u)) u =
        -((fderiv ℝ f (-I * u)).comp L) := by
      convert! ((hu.hasFDerivAt.comp u L.hasFDerivAt).neg).fderiv using 1
    rw [he, norm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (mul_comm _ _)
  have ht := hf.comp_tendsto tendsto_negative_quarter_turn_cobounded
  convert! hb.trans ht using 1
  funext u
  simp [norm_inv]

lemma costaUpperGraphHeight_fderiv_isBigO_inv :
    fderiv ℝ costaUpperGraphHeight =O[cobounded ℂ] (fun u : ℂ => u⁻¹) := by
  have hd : ∀ᶠ u in cobounded ℂ, DifferentiableAt ℝ costaHalfGraphHeight u :=
    costaHalfGraphHeight_eventually_contDiffAt.mono fun _ hu => hu.differentiableAt (by norm_num)
  have h := fderiv_neg_quarter_turn_isBigO 1 hd
    (by simpa only [pow_one] using costaHalfGraphHeight_fderiv_isBigO_inv.norm_right)
  apply Asymptotics.IsBigO.of_norm_right
  convert! h using 1
  funext u
  simp

lemma costaUpperGraphHeight_radial_fderiv_isBigO_inv_sq :
    fderiv ℝ (fun u : ℂ => costaUpperGraphHeight u - costaCatenoidLogCoefficient * Real.log ‖u‖)
      =O[cobounded ℂ] (fun u : ℂ => ‖u⁻¹‖ ^ 2) := by
  have hd : ∀ᶠ u in cobounded ℂ, DifferentiableAt ℝ
      (fun u : ℂ => costaHalfGraphHeight u + costaCatenoidLogCoefficient * Real.log ‖u‖) u := by
    filter_upwards [costaHalfGraphHeight_eventually_contDiffAt,
      eventually_cobounded_le_norm (E := ℂ) 1] with u hu hnorm
    have hu0 : u ≠ 0 := by intro h; norm_num [h] at hnorm
    exact (hu.differentiableAt (by norm_num)).add
      ((hasFDerivAt_complex_log_norm hu0).const_mul costaCatenoidLogCoefficient).differentiableAt
  have h := fderiv_neg_quarter_turn_isBigO 2 hd costaHalfGraphHeight_radial_fderiv_isBigO_inv_sq
  have he : (fun u : ℂ => costaUpperGraphHeight u - costaCatenoidLogCoefficient * Real.log ‖u‖) =
      (fun u : ℂ => -(costaHalfGraphHeight (-I * u) + costaCatenoidLogCoefficient * Real.log ‖-I * u‖)) := by
    funext u
    simp [costaUpperGraphHeight]
    ring
  rw [he]
  exact h

lemma exists_costaCatenoid_slope_bounds :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ u : ℂ, R ≤ ‖u‖ →
      ‖fderiv ℝ costaHalfGraphHeight u‖ ≤ C * ‖u⁻¹‖ ∧
      ‖fderiv ℝ costaUpperGraphHeight u‖ ≤ C * ‖u⁻¹‖ ∧
      ‖fderiv ℝ (fun u : ℂ => costaHalfGraphHeight u + costaCatenoidLogCoefficient * Real.log ‖u‖) u‖
        ≤ C * ‖u⁻¹‖ ^ 2 ∧
      ‖fderiv ℝ (fun u : ℂ => costaUpperGraphHeight u - costaCatenoidLogCoefficient * Real.log ‖u‖) u‖
        ≤ C * ‖u⁻¹‖ ^ 2 ∧
      ContDiffAt ℝ 2 costaHalfGraphHeight u ∧ ContDiffAt ℝ 2 costaUpperGraphHeight u := by
  obtain ⟨C₀, hC₀, h₀⟩ := costaHalfGraphHeight_fderiv_isBigO_inv.exists_pos
  obtain ⟨C₁, _, h₁⟩ := costaUpperGraphHeight_fderiv_isBigO_inv.exists_pos
  obtain ⟨C₂, _, h₂⟩ := costaHalfGraphHeight_radial_fderiv_isBigO_inv_sq.exists_pos
  obtain ⟨C₃, _, h₃⟩ := costaUpperGraphHeight_radial_fderiv_isBigO_inv_sq.exists_pos
  have h := h₀.bound.and (h₁.bound.and (h₂.bound.and (h₃.bound.and
    (costaHalfGraphHeight_eventually_contDiffAt.and costaUpperGraphHeight_eventually_contDiffAt))))
  obtain ⟨r, _, hr⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).mem_iff.mp h
  let C := max (max C₀ C₁) (max C₂ C₃)
  have h₀C : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h₁C : C₁ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h₂C : C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃C : C₃ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, max r 1, lt_of_lt_of_le hC₀ h₀C,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro u hu
  have hv := hr (le_trans (le_max_left _ _) hu)
  have hv₂ := hv.2.2.1
  have hv₃ := hv.2.2.2.1
  simp only [Real.norm_eq_abs, abs_pow, abs_norm] at hv₂ hv₃
  exact ⟨hv.1.trans (mul_le_mul_of_nonneg_right h₀C (norm_nonneg _)),
    hv.2.1.trans (mul_le_mul_of_nonneg_right h₁C (norm_nonneg _)),
    hv₂.trans (mul_le_mul_of_nonneg_right h₂C (sq_nonneg _)),
    hv₃.trans (mul_le_mul_of_nonneg_right h₃C (sq_nonneg _)), hv.2.2.2.2⟩

end SteklovLean.Costa
