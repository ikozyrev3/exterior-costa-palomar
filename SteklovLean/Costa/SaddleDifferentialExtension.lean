module

public import SteklovLean.Costa.HalfPeriodNonvanishing

@[expose] public section

/-!
# Removable extension of the Costa differential at the saddle

The displayed quotients in the source are not their totalized values at ω.
We construct analytic representatives and prove equality on a punctured
neighbourhood. No integrated immersion or period descent is assumed.
-/
noncomputable section
namespace SteklovLean.Costa
open Filter
open scoped Topology

/-- The denominator after cancelling ℘ using its actual differential equation. -/
def saddleDenominator (z : ℂ) : ℂ := 4 * (wp z ^ 2 - e₁ ^ 2)

/-- Analytic representative of ℘/℘′² near ω. -/
def saddleHorizontalRatio (z : ℂ) : ℂ := 1 / saddleDenominator z

/-- Analytic representative of ℘/℘′ near ω. -/
def saddleVerticalRatio (z : ℂ) : ℂ := wpPrime z / saddleDenominator z

/-- Extended coefficients of the actual meromorphic differential near ω. -/
def saddleDifferential (z : ℂ) : Fin 3 → ℂ :=
  ![(wp z - costaA ^ 2 * saddleHorizontalRatio z) / 2,
    Complex.I * (wp z + costaA ^ 2 * saddleHorizontalRatio z) / 2,
    costaA * saddleVerticalRatio z]

lemma saddleDenominator_omega : saddleDenominator omega = -4 * e₁ ^ 2 := by
  simp [saddleDenominator, wp_omega]

lemma saddleDenominator_omega_ne_zero : saddleDenominator omega ≠ 0 := by
  rw [saddleDenominator_omega]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 e₁_ne_zero)

lemma analyticAt_saddleHorizontalRatio : AnalyticAt ℂ saddleHorizontalRatio omega := by
  have hp := analyticAt_wp_omega
  unfold saddleHorizontalRatio saddleDenominator
  fun_prop (disch := exact saddleDenominator_omega_ne_zero)

lemma analyticAt_saddleVerticalRatio : AnalyticAt ℂ saddleVerticalRatio omega := by
  have hp := analyticAt_wp_omega
  have hq := analyticAt_wpPrime_omega
  unfold saddleVerticalRatio saddleDenominator
  fun_prop (disch := exact saddleDenominator_omega_ne_zero)


lemma wpPrime_sq_factor (z : ℂ) (hz : z ∉ squareLattice) :
    wpPrime z ^ 2 = wp z * saddleDenominator z := by
  rw [wpPrime_sq_article z hz]
  unfold saddleDenominator
  ring

lemma saddleRatio_eq (z : ℂ) (hz : z ∉ squareLattice) (hq : wpPrime z ≠ 0) :
    wp z / wpPrime z ^ 2 = saddleHorizontalRatio z ∧
      wp z / wpPrime z = saddleVerticalRatio z := by
  have he := wpPrime_sq_factor z hz
  have hD : saddleDenominator z ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    exact pow_ne_zero 2 hq he
  constructor
  · apply (div_eq_div_iff (pow_ne_zero 2 hq) hD).mpr
    simpa [one_mul] using he.symm
  · apply (div_eq_div_iff hq hD).mpr
    simpa [pow_two] using he.symm


lemma analyticAt_saddleDifferential (j : Fin 3) :
    AnalyticAt ℂ (fun z ↦ saddleDifferential z j) omega := by
  have hp := analyticAt_wp_omega
  have hr := analyticAt_saddleHorizontalRatio
  have hv := analyticAt_saddleVerticalRatio
  fin_cases j <;> simp [saddleDifferential] <;> fun_prop

lemma saddleHorizontalRatio_omega :
    saddleHorizontalRatio omega = -1 / (4 * e₁ ^ 2) := by
  simp [saddleHorizontalRatio, saddleDenominator_omega, div_eq_mul_inv]

lemma saddleVerticalRatio_omega : saddleVerticalRatio omega = 0 := by
  simp [saddleVerticalRatio, wpPrime_omega]

lemma saddleDifferential_omega :
    saddleDifferential omega = ![(Real.pi : ℂ), -Complex.I * Real.pi, 0] := by
  have he : e₁ ^ 2 ≠ 0 := pow_ne_zero 2 e₁_ne_zero
  ext j
  fin_cases j <;> simp [saddleDifferential, wp_omega,
    saddleHorizontalRatio_omega, saddleVerticalRatio_omega, costaA_sq]
  all_goals field_simp [e₁_ne_zero]; ring

lemma hasDerivAt_wp_omega : HasDerivAt wp 0 omega := by
  simpa [deriv_wp, wpPrime_omega] using
    analyticAt_wp_omega.differentiableAt.hasDerivAt

lemma hasDerivAt_saddleDenominator : HasDerivAt saddleDenominator 0 omega := by
  have h := ((hasDerivAt_wp_omega.pow 2).sub
    (hasDerivAt_const omega (e₁ ^ 2))).const_mul 4
  convert! h using 1
  simp

lemma hasDerivAt_saddleHorizontalRatio : HasDerivAt saddleHorizontalRatio 0 omega := by
  have h := (hasDerivAt_const omega (1 : ℂ)).div
    hasDerivAt_saddleDenominator saddleDenominator_omega_ne_zero
  convert! h using 1
  simp

lemma hasDerivAt_saddleVerticalRatio :
    HasDerivAt saddleVerticalRatio (1 / 2) omega := by
  have hq : HasDerivAt wpPrime (-2 * e₁ ^ 2) omega := by
    simpa [deriv_wpPrime_omega_article] using
      analyticAt_wpPrime_omega.differentiableAt.hasDerivAt
  have hd := hq.div hasDerivAt_saddleDenominator saddleDenominator_omega_ne_zero
  convert! hd using 1
  simp [wpPrime_omega, saddleDenominator_omega]
  field_simp [e₁_ne_zero]
  ring

lemma hasDerivAt_saddleDifferential (j : Fin 3) :
    HasDerivAt (fun z ↦ saddleDifferential z j)
      (![0, 0, costaA / 2] j) omega := by
  fin_cases j
  · simpa [saddleDifferential] using
      (hasDerivAt_wp_omega.sub
        (hasDerivAt_saddleHorizontalRatio.const_mul (costaA ^ 2))).div_const 2
  · simpa [saddleDifferential] using
      ((hasDerivAt_wp_omega.add
        (hasDerivAt_saddleHorizontalRatio.const_mul (costaA ^ 2))).const_mul Complex.I).div_const 2
  · simpa [saddleDifferential, div_eq_mul_inv] using
      hasDerivAt_saddleVerticalRatio.const_mul costaA

lemma saddleDifferential_omega_ne_zero : saddleDifferential omega ≠ 0 := by
  intro h
  have h₀ := congrFun h 0
  rw [saddleDifferential_omega] at h₀
  simp only [Matrix.cons_val_zero, Pi.zero_apply] at h₀
  exact (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) h₀

end SteklovLean.Costa
