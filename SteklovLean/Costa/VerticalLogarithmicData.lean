module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import SteklovLean.Costa.GlobalDifferential

@[expose] public section

/-! # A global logarithmic candidate for the vertical coordinate

The exact complex logarithmic derivative is proved. Identification of the
real potential's differential and global period closure are separate steps.
-/
noncomputable section
namespace SteklovLean.Costa
open Complex InnerProductSpace

def costaVerticalQuotient (z : ℂ) : ℂ := (wp z - e₁) / (wp z + e₁)

def costaVerticalLogPotential (z : ℂ) : ℝ :=
  (costaA / (8 * e₁)).re * Real.log ‖costaVerticalQuotient z‖

lemma wp_sub_e₁_ne_zero_of_regular {z : ℂ} (hz : z ∈ costaRegularParameters) : wp z - e₁ ≠ 0 := by
  intro h
  exact hz.2.1 ((wp_e₁_iff_half_period hz.1).mp (sub_eq_zero.mp h))

lemma wp_add_e₁_ne_zero_of_regular {z : ℂ} (hz : z ∈ costaRegularParameters) : wp z + e₁ ≠ 0 := by
  intro h
  exact hz.2.2 ((wp_neg_e₁_iff_I_half_period hz.1).mp (eq_neg_of_add_eq_zero_left h))

lemma analyticAt_costaVerticalQuotient {z : ℂ} (hz : z ∈ costaRegularParameters) :
    AnalyticAt ℂ costaVerticalQuotient z := by
  have hp : AnalyticAt ℂ wp z := squarePeriods.analyticOnNhd_weierstrassP z hz.1
  unfold costaVerticalQuotient
  fun_prop (disch := exact wp_add_e₁_ne_zero_of_regular hz)

lemma costaVerticalQuotient_ne_zero {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaVerticalQuotient z ≠ 0 :=
  div_ne_zero (wp_sub_e₁_ne_zero_of_regular hz) (wp_add_e₁_ne_zero_of_regular hz)

lemma hasDerivAt_costaVerticalQuotient {z : ℂ} (hz : z ∈ costaRegularParameters) :
    HasDerivAt costaVerticalQuotient (2 * e₁ * wpPrime z / (wp z + e₁) ^ 2) z := by
  have hp : HasDerivAt wp (wpPrime z) z := by
    have ha := squarePeriods.analyticOnNhd_weierstrassP z hz.1
    simpa only [deriv_wp] using (show AnalyticAt ℂ wp z from ha).differentiableAt.hasDerivAt
  have h := (hp.sub_const e₁).div (hp.add_const e₁) (wp_add_e₁_ne_zero_of_regular hz)
  convert h using 1 <;> first | rfl | ring

lemma costaVerticalQuotient_logarithmic_derivative {z : ℂ} (hz : z ∈ costaRegularParameters) :
    deriv costaVerticalQuotient z / costaVerticalQuotient z = 8 * e₁ * saddleVerticalRatio z := by
  have hD : wp z ^ 2 - e₁ ^ 2 ≠ 0 := by
    intro h
    apply mul_ne_zero (wp_sub_e₁_ne_zero_of_regular hz) (wp_add_e₁_ne_zero_of_regular hz)
    linear_combination h
  rw [(hasDerivAt_costaVerticalQuotient hz).deriv]
  unfold costaVerticalQuotient saddleVerticalRatio saddleDenominator
  field_simp [wp_sub_e₁_ne_zero_of_regular hz, wp_add_e₁_ne_zero_of_regular hz, hD]
  ring

lemma costaVertical_logarithmic_identity {z : ℂ} (hz : z ∈ costaRegularParameters) :
    (costaA / (8 * e₁)) * (deriv costaVerticalQuotient z / costaVerticalQuotient z) =
      saddleDifferential z 2 := by
  rw [costaVerticalQuotient_logarithmic_derivative hz]
  change costaA / (8 * e₁) * (8 * e₁ * saddleVerticalRatio z) = costaA * saddleVerticalRatio z
  field_simp [e₁_ne_zero]

lemma costaVerticalQuotient_add_period (l : squareLattice) (z : ℂ) :
    costaVerticalQuotient (z + l) = costaVerticalQuotient z := by
  simp only [costaVerticalQuotient, wp_periodic]

lemma costaVerticalLogPotential_add_period (l : squareLattice) (z : ℂ) :
    costaVerticalLogPotential (z + l) = costaVerticalLogPotential z := by
  simp only [costaVerticalLogPotential, costaVerticalQuotient_add_period]

lemma costaVerticalLogPotential_omega : costaVerticalLogPotential omega = 0 := by
  have he : costaVerticalQuotient omega = -1 := by
    simp [costaVerticalQuotient, wp_omega, e₁_ne_zero]
  simp [costaVerticalLogPotential, he]

lemma harmonicAt_costaVerticalLogPotential {z : ℂ} (hz : z ∈ costaRegularParameters) :
    HarmonicAt costaVerticalLogPotential z := by
  have h := (analyticAt_costaVerticalQuotient hz).harmonicAt_log_norm (costaVerticalQuotient_ne_zero hz)
  exact h.const_smul

lemma costaVerticalLogScale_im : (costaA / (8 * e₁)).im = 0 := by
  simp [Complex.div_im, Complex.mul_re, Complex.mul_im, costaA_im, e₁_im]

end SteklovLean.Costa
