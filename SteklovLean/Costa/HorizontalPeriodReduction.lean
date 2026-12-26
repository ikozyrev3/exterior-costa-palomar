module

public import SteklovLean.Costa.VerticalLogarithmicData

@[expose] public section

/-! # Exact rational reduction of the horizontal period problem -/
noncomputable section
namespace SteklovLean.Costa
open Set MeasureTheory
open scoped Interval

def costaHorizontalCorrection (z : ℂ) : ℂ := wpPrime z / (wp z ^ 2 - e₁ ^ 2)

lemma wp_sq_sub_e₁_sq_ne_zero_of_regular {z : ℂ} (hz : z ∈ costaRegularParameters) :
    wp z ^ 2 - e₁ ^ 2 ≠ 0 := by
  intro h
  apply mul_ne_zero (wp_sub_e₁_ne_zero_of_regular hz) (wp_add_e₁_ne_zero_of_regular hz)
  linear_combination h

lemma hasDerivAt_wpPrime_regular {z : ℂ} (hz : z ∉ squareLattice) :
    HasDerivAt wpPrime (6 * wp z ^ 2 - 2 * e₁ ^ 2) z := by
  have hd := weierstrass_second_derivative squarePeriods z hz
  change deriv wpPrime z = 6 * wp z ^ 2 - squarePeriods.g₂ / 2 at hd
  rw [square_g₂_eq] at hd
  have ha : AnalyticAt ℂ wpPrime z := squarePeriods.analyticOnNhd_derivWeierstrassP z hz
  convert! ha.differentiableAt.hasDerivAt using 1
  rw [hd]
  ring

lemma hasDerivAt_costaHorizontalCorrection {z : ℂ} (hz : z ∈ costaRegularParameters) :
    HasDerivAt costaHorizontalCorrection
      (-2 - 4 * e₁ ^ 2 / (wp z ^ 2 - e₁ ^ 2)) z := by
  have hp : HasDerivAt wp (wpPrime z) z := by
    have ha : AnalyticAt ℂ wp z := squarePeriods.analyticOnNhd_weierstrassP z hz.1
    simpa only [deriv_wp] using ha.differentiableAt.hasDerivAt
  have hd := wp_sq_sub_e₁_sq_ne_zero_of_regular hz
  have h := (hasDerivAt_wpPrime_regular hz.1).div ((hp.pow 2).sub_const (e₁ ^ 2)) hd
  convert! h using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hd]
  linear_combination (2 * wp z) * (wpPrime_sq_article z hz.1)

lemma costaHorizontalCorrection_add_period (l : squareLattice) (z : ℂ) :
    costaHorizontalCorrection (z + l) = costaHorizontalCorrection z := by
  simp only [costaHorizontalCorrection, wp_periodic, wpPrime_periodic]

lemma costa_horizontal_first_reduction {z : ℂ} (hz : z ∈ costaRegularParameters) :
    saddleDifferential z 0 = wp z / 2 + (Real.pi : ℂ) / 2 +
      (Real.pi : ℂ) / 4 * deriv costaHorizontalCorrection z := by
  rw [(hasDerivAt_costaHorizontalCorrection hz).deriv]
  change (wp z - costaA ^ 2 * (1 / (4 * (wp z ^ 2 - e₁ ^ 2)))) / 2 = _
  rw [costaA_sq]
  push_cast
  field_simp [wp_sq_sub_e₁_sq_ne_zero_of_regular hz]
  ring

lemma costa_horizontal_second_reduction {z : ℂ} (hz : z ∈ costaRegularParameters) :
    saddleDifferential z 1 = Complex.I * (wp z / 2 - (Real.pi : ℂ) / 2 -
      (Real.pi : ℂ) / 4 * deriv costaHorizontalCorrection z) := by
  rw [(hasDerivAt_costaHorizontalCorrection hz).deriv]
  change Complex.I * (wp z + costaA ^ 2 * (1 / (4 * (wp z ^ 2 - e₁ ^ 2)))) / 2 = _
  rw [costaA_sq]
  push_cast
  field_simp [wp_sq_sub_e₁_sq_ne_zero_of_regular hz]
  ring


end SteklovLean.Costa
