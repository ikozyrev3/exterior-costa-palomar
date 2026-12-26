module

public import SteklovLean.Costa.CatenoidHalfFactor
public import SteklovLean.Costa.PlanarCoordinates

@[expose] public section

/-! Actual horizontal simple-pole asymptotics at the half-period puncture. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Filter Set
open scoped Topology ComplexConjugate ContDiff

lemma exists_linear_analytic_factor {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) (h0 : f 0 = 0) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ A 0 = deriv f 0 ∧ ∀ w, f w = w * A w := by
  obtain ⟨F, hF, he⟩ := ha.exists_eq_sum_add_pow_mul 2
  refine ⟨fun w => deriv f 0 + w * F w, by fun_prop, by simp, ?_⟩
  intro w
  have h := he w
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
    iteratedDeriv_one, h0, smul_eq_mul] at h
  norm_num at h
  rw [h]
  ring

lemma exists_costaHalfWpPrimeFactor :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ B 0 = 4 * e₁ ^ 2 ∧
      ∀ w : ℂ, wpPrime (1 / 2 + w) = w * B w := by
  have ho : AnalyticAt ℂ wpPrime ((1 / 2 : ℂ) + 0) := by
    rw [add_zero]
    convert! squarePeriods.analyticOnNhd_derivWeierstrassP (1 / 2) half_not_mem_squareLattice using 1
  have ha := ho.comp (f := fun w : ℂ => 1 / 2 + w) (x := 0)
    (show AnalyticAt ℂ (fun w : ℂ => 1 / 2 + w) 0 by fun_prop)
  have h0 : wpPrime (1 / 2 + 0) = 0 := by rw [add_zero]; exact wpPrime_half
  have hd : deriv (fun w : ℂ => wpPrime (1 / 2 + w)) 0 = 4 * e₁ ^ 2 := by
    rw [deriv_comp_const_add, add_zero, deriv_wpPrime_half]
  obtain ⟨B, hB, hB0, he⟩ := exists_linear_analytic_factor ha h0
  exact ⟨B, hB, hB0.trans hd, he⟩

def costaHalfWpPrimeFactor : ℂ → ℂ := exists_costaHalfWpPrimeFactor.choose

lemma analyticAt_costaHalfWpPrimeFactor : AnalyticAt ℂ costaHalfWpPrimeFactor 0 :=
  exists_costaHalfWpPrimeFactor.choose_spec.1

lemma costaHalfWpPrimeFactor_zero : costaHalfWpPrimeFactor 0 = 4 * e₁ ^ 2 :=
  exists_costaHalfWpPrimeFactor.choose_spec.2.1

lemma wpPrime_half_factor (w : ℂ) : wpPrime (1 / 2 + w) = w * costaHalfWpPrimeFactor w :=
  exists_costaHalfWpPrimeFactor.choose_spec.2.2 w

/-- Analytic coefficient of the simple pole in the actual horizontal correction. -/
def costaHalfHorizontalFactor (w : ℂ) : ℂ :=
  costaHalfWpPrimeFactor w / (costaHalfWpFactor w * (wp (1 / 2 + w) + e₁))

lemma analyticAt_costaHalfHorizontalFactor : AnalyticAt ℂ costaHalfHorizontalFactor 0 := by
  have ho : AnalyticAt ℂ wp ((1 / 2 : ℂ) + 0) := by simpa only [add_zero] using analyticAt_wp_half
  have hp := ho.comp (f := fun w : ℂ => 1 / 2 + w) (x := 0)
    (show AnalyticAt ℂ (fun w : ℂ => 1 / 2 + w) 0 by fun_prop)
  have hA := analyticAt_costaHalfWpFactor
  have hB := analyticAt_costaHalfWpPrimeFactor
  have hn : costaHalfWpFactor 0 * (wp (1 / 2 + 0) + e₁) ≠ 0 := by
    rw [costaHalfWpFactor_zero, add_zero]
    change (2 * e₁ ^ 2) * (e₁ + e₁) ≠ 0
    rw [← two_mul]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 e₁_ne_zero))
      (mul_ne_zero (by norm_num) e₁_ne_zero)
  unfold costaHalfHorizontalFactor
  fun_prop

lemma costaHalfHorizontalFactor_zero : costaHalfHorizontalFactor 0 = 1 / e₁ := by
  rw [costaHalfHorizontalFactor, costaHalfWpPrimeFactor_zero, costaHalfWpFactor_zero, add_zero]
  change 4 * e₁ ^ 2 / ((2 * e₁ ^ 2) * (e₁ + e₁)) = 1 / e₁
  field_simp
  ring

lemma costaHorizontalCorrection_half_factor {w : ℂ} (hw : w ≠ 0) :
    costaHorizontalCorrection (1 / 2 + w) = costaHalfHorizontalFactor w / w := by
  have hden : wp (1 / 2 + w) ^ 2 - e₁ ^ 2 =
      w ^ 2 * (costaHalfWpFactor w * (wp (1 / 2 + w) + e₁)) := by
    calc
      _ = (wp (1 / 2 + w) - e₁) * (wp (1 / 2 + w) + e₁) := by ring
      _ = _ := by rw [wp_half_factor]; ring
  rw [costaHorizontalCorrection, wpPrime_half_factor, hden, costaHalfHorizontalFactor]
  by_cases hd : costaHalfWpFactor w * (wp (1 / 2 + w) + e₁) = 0
  · rw [hd]
    simp
  · field_simp [hw, hd]


lemma analyticAt_wpPrimitive_half : AnalyticAt ℂ wpPrimitive (1 / 2) := by
  apply DifferentiableOn.analyticAt
    (fun _ hw => (hasDerivAt_wpPrimitive hw).differentiableAt.differentiableWithinAt)
    (squarePeriods.isClosed_lattice.isOpen_compl.mem_nhds half_not_mem_squareLattice)

/-- Smooth extension of the scaled actual horizontal position at the half-period. -/
def costaHalfScaledHorizontalPosition (w : ℂ) : ℂ :=
  w * (conj (wpPrimitive (1 / 2 + w)) / 2 + (Real.pi : ℂ) / 2 * (1 / 2 + w)) +
    (Real.pi : ℂ) / 4 * costaHalfHorizontalFactor w

lemma costaHalfScaledHorizontalPosition_zero :
    costaHalfScaledHorizontalPosition 0 = (Real.pi : ℂ) / (4 * e₁) := by
  simp only [costaHalfScaledHorizontalPosition, zero_mul, zero_add, costaHalfHorizontalFactor_zero]
  ring

lemma contDiffAt_costaHalfScaledHorizontalPosition :
    ContDiffAt ℝ ∞ costaHalfScaledHorizontalPosition 0 := by
  have ho : ContDiffAt ℝ ∞ wpPrimitive ((1 / 2 : ℂ) + 0) := by
    simpa only [add_zero] using analyticAt_wpPrimitive_half.contDiffAt.restrict_scalars ℝ
  have hp : ContDiffAt ℝ ∞ (fun w : ℂ => wpPrimitive (1 / 2 + w)) 0 :=
    ho.comp 0 (show ContDiffAt ℝ ∞ (fun w : ℂ => 1 / 2 + w) 0 by fun_prop)
  have hconj : ContDiffAt ℝ ∞ (fun w : ℂ => conj (wpPrimitive (1 / 2 + w))) 0 :=
    Complex.conjCLE.contDiff.contDiffAt.comp 0 hp
  have hF : ContDiffAt ℝ ∞ costaHalfHorizontalFactor 0 :=
    analyticAt_costaHalfHorizontalFactor.contDiffAt.restrict_scalars ℝ
  unfold costaHalfScaledHorizontalPosition
  fun_prop

lemma costaHalfScaledHorizontalPosition_eq {w : ℂ} (hw : w ≠ 0) :
    costaHalfScaledHorizontalPosition w = w * costaHorizontalPosition (1 / 2 + w) := by
  rw [costaHorizontalPosition_formula, costaHorizontalCorrection_half_factor hw]
  unfold costaHalfScaledHorizontalPosition
  field_simp

lemma tendsto_scaled_costaHorizontalPosition_half :
    Tendsto (fun w : ℂ => w * costaHorizontalPosition (1 / 2 + w))
      (𝓝[≠] 0) (𝓝 ((Real.pi : ℂ) / (4 * e₁))) := by
  have h : Tendsto costaHalfScaledHorizontalPosition (𝓝[≠] 0)
      (𝓝 (costaHalfScaledHorizontalPosition 0)) :=
    contDiffAt_costaHalfScaledHorizontalPosition.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [costaHalfScaledHorizontalPosition_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact costaHalfScaledHorizontalPosition_eq hw

/-- Nonzero horizontal residue of the actual Costa position at the half-period. -/
def costaCatenoidHorizontalScale : ℂ := (Real.pi : ℂ) / (4 * e₁)

lemma costaCatenoidHorizontalScale_ne_zero : costaCatenoidHorizontalScale ≠ 0 :=
  div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (mul_ne_zero (by norm_num) e₁_ne_zero)

/-- Smooth extension of `k/U(1/2+w)` across the puncture. -/
def costaHalfInversion (w : ℂ) : ℂ :=
  costaCatenoidHorizontalScale * w / costaHalfScaledHorizontalPosition w

lemma costaHalfInversion_zero : costaHalfInversion 0 = 0 := by simp [costaHalfInversion]

lemma contDiffAt_costaHalfInversion : ContDiffAt ℝ ∞ costaHalfInversion 0 := by
  have := contDiffAt_costaHalfScaledHorizontalPosition
  have hn : costaHalfScaledHorizontalPosition 0 ≠ 0 := by
    rw [costaHalfScaledHorizontalPosition_zero]
    exact costaCatenoidHorizontalScale_ne_zero
  unfold costaHalfInversion
  simp only [div_eq_mul_inv]
  fun_prop

lemma hasFDerivAt_costaHalfInversion :
    HasFDerivAt costaHalfInversion (ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hd := (contDiffAt_costaHalfScaledHorizontalPosition.differentiableAt (by simp)).hasFDerivAt
  have hn : costaHalfScaledHorizontalPosition 0 ≠ 0 := by
    rw [costaHalfScaledHorizontalPosition_zero]
    exact costaCatenoidHorizontalScale_ne_zero
  have hi := (hasFDerivAt_inv' (𝕜 := ℝ) hn).comp 0 hd
  have h := ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).const_mul costaCatenoidHorizontalScale).mul hi
  convert! h using 1
  ext v
  have h0 : costaHalfScaledHorizontalPosition 0 = costaCatenoidHorizontalScale :=
    costaHalfScaledHorizontalPosition_zero
  simp only [smul_apply,
    ContinuousLinearMap.id_apply, Function.comp_apply, h0, id_eq, mul_zero,
    zero_smul, zero_add, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ costaCatenoidHorizontalScale_ne_zero, one_mul]

lemma hasStrictFDerivAt_costaHalfInversion :
    HasStrictFDerivAt costaHalfInversion (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) 0 :=
  (contDiffAt_costaHalfInversion.of_le (by simp) : ContDiffAt ℝ 1 _ _).hasStrictFDerivAt'
    hasFDerivAt_costaHalfInversion one_ne_zero

def costaHalfInversionChart : OpenPartialHomeomorph ℂ ℂ :=
  hasStrictFDerivAt_costaHalfInversion.toOpenPartialHomeomorph costaHalfInversion

lemma zero_mem_costaHalfInversionChart_source : (0 : ℂ) ∈ costaHalfInversionChart.source :=
  hasStrictFDerivAt_costaHalfInversion.mem_toOpenPartialHomeomorph_source

lemma costaHalfInversionChart_coe : (costaHalfInversionChart : ℂ → ℂ) = costaHalfInversion :=
  hasStrictFDerivAt_costaHalfInversion.toOpenPartialHomeomorph_coe

lemma costaHalfInversion_eq {w : ℂ} (hw : w ≠ 0) :
    costaHalfInversion w = costaCatenoidHorizontalScale / costaHorizontalPosition (1 / 2 + w) := by
  rw [costaHalfInversion, costaHalfScaledHorizontalPosition_eq hw, mul_comm costaCatenoidHorizontalScale w,
    mul_div_mul_left _ _ hw]


lemma zero_mem_costaHalfInversionChart_target : (0 : ℂ) ∈ costaHalfInversionChart.target := by
  simpa only [costaHalfInversionChart_coe, costaHalfInversion_zero] using
    costaHalfInversionChart.map_source zero_mem_costaHalfInversionChart_source

lemma costaHalfInversionChart_symm_zero : costaHalfInversionChart.symm 0 = 0 := by
  have h := costaHalfInversionChart.left_inv zero_mem_costaHalfInversionChart_source
  simpa only [costaHalfInversionChart_coe, costaHalfInversion_zero] using h

lemma contDiffAt_costaHalfInversionChart_symm :
    ContDiffAt ℝ ∞ (costaHalfInversionChart.symm : ℂ → ℂ) 0 := by
  apply costaHalfInversionChart.contDiffAt_symm
    (f₀' := ContinuousLinearEquiv.refl ℝ ℂ) zero_mem_costaHalfInversionChart_target
  · simp only [costaHalfInversionChart_coe, costaHalfInversionChart_symm_zero]
    convert! hasFDerivAt_costaHalfInversion using 1
  · simpa only [costaHalfInversionChart_coe, costaHalfInversionChart_symm_zero] using
      contDiffAt_costaHalfInversion

lemma costaRegularParameters_eventually_half :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), 1 / 2 + w ∈ costaRegularParameters := by
  have hdiff : (1 / 2 - I / 2 : ℂ) ∉ squareLattice := by
    intro h
    apply omega_not_mem_squareLattice
    have hi := squareLattice.add_mem h squarePeriods.ω₂_mem_lattice
    convert! hi using 1
    simp [omega, squarePeriods]
    ring
  have hopen := squarePeriods.isClosed_lattice.isOpen_compl
  have h₁ : ∀ᶠ w in 𝓝 (0 : ℂ), 1 / 2 + w ∉ squareLattice :=
    (show ContinuousAt (fun w : ℂ => 1 / 2 + w) 0 by fun_prop).eventually
      (hopen.mem_nhds (by convert! half_not_mem_squareLattice using 1; simp only [add_zero]; rfl))
  have h₂ : ∀ᶠ w in 𝓝 (0 : ℂ), 1 / 2 + w - I / 2 ∉ squareLattice :=
    (show ContinuousAt (fun w : ℂ => 1 / 2 + w - I / 2) 0 by fun_prop).eventually
      (hopen.mem_nhds (by convert! hdiff using 1; simp only [add_zero]; rfl))
  have hlat : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ((squareLattice : Set ℂ) \ {0})ᶜ :=
    squarePeriods.compl_lattice_sdiff_singleton_mem_nhds 0
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds, h₂.filter_mono nhdsWithin_le_nhds,
    hlat.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w h₁ h₂ hlat hw
  refine ⟨h₁, ?_, h₂⟩
  rw [show (1 / 2 : ℂ) + w - 1 / 2 = w by ring]
  exact fun h => hlat ⟨h, hw⟩

end SteklovLean.Costa
