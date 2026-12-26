module

public import SteklovLean.Costa.PlanarPole

@[expose] public section

/-! Analytic continuation of the scaled actual Costa differential at the planar puncture. -/
noncomputable section
namespace SteklovLean.Costa
open Filter
open scoped Topology

/-- The analytic continuation of `z⁴ saddleDenominator(z)`. -/
def costaPlanarDenominator (z : ℂ) : ℂ :=
  4 * (costaScaledWp z ^ 2 - e₁ ^ 2 * z ^ 4)

lemma analyticAt_costaPlanarDenominator : AnalyticAt ℂ costaPlanarDenominator 0 := by
  have := analyticAt_costaScaledWp
  unfold costaPlanarDenominator
  fun_prop

lemma costaPlanarDenominator_zero : costaPlanarDenominator 0 = 4 := by
  simp [costaPlanarDenominator, costaScaledWp_zero]

lemma costaPlanarDenominator_eq {z : ℂ} (hz : z ≠ 0) :
    costaPlanarDenominator z = z ^ 4 * saddleDenominator z := by
  rw [costaPlanarDenominator, costaScaledWp_eq hz]
  unfold saddleDenominator
  ring

/-- Analytic extension of the scaled coefficient vector at the planar puncture. -/
def costaPlanarDifferential (z : ℂ) : Fin 3 → ℂ :=
  ![(costaScaledWp z - costaA ^ 2 * z ^ 6 / costaPlanarDenominator z) / 2,
    Complex.I * (costaScaledWp z + costaA ^ 2 * z ^ 6 / costaPlanarDenominator z) / 2,
    costaA * z ^ 3 * costaScaledWpPrime z / costaPlanarDenominator z]

lemma analyticAt_costaPlanarDifferential (j : Fin 3) :
    AnalyticAt ℂ (fun z => costaPlanarDifferential z j) 0 := by
  have := analyticAt_costaScaledWp
  have := analyticAt_costaScaledWpPrime
  have := analyticAt_costaPlanarDenominator
  have hd : costaPlanarDenominator 0 ≠ 0 := by rw [costaPlanarDenominator_zero]; norm_num
  fin_cases j
  · change AnalyticAt ℂ (fun z => (costaScaledWp z - costaA ^ 2 * z ^ 6 /
      costaPlanarDenominator z) / 2) 0
    fun_prop
  · change AnalyticAt ℂ (fun z => Complex.I * (costaScaledWp z + costaA ^ 2 * z ^ 6 /
      costaPlanarDenominator z) / 2) 0
    fun_prop
  · change AnalyticAt ℂ (fun z => costaA * z ^ 3 * costaScaledWpPrime z /
      costaPlanarDenominator z) 0
    fun_prop

lemma costaPlanarDifferential_zero :
    costaPlanarDifferential 0 = ![1 / 2, Complex.I / 2, 0] := by
  ext j
  fin_cases j <;> simp [costaPlanarDifferential, costaScaledWp_zero]

lemma costaPlanarDifferential_eq {z : ℂ} (hz : z ≠ 0) (j : Fin 3) :
    costaPlanarDifferential z j = z ^ 2 * saddleDifferential z j := by
  have h4 := costaPlanarDenominator_eq hz
  have hA := costaScaledWp_eq hz
  have hB := costaScaledWpPrime_eq hz
  by_cases hd : saddleDenominator z = 0
  · fin_cases j <;> simp [costaPlanarDifferential, saddleDifferential,
      saddleHorizontalRatio, saddleVerticalRatio, h4, hA, hd] <;> ring
  · fin_cases j <;> simp [costaPlanarDifferential, saddleDifferential, saddleHorizontalRatio, saddleVerticalRatio, h4, hA, hB] <;>
      field_simp [hz, hd]


end SteklovLean.Costa
