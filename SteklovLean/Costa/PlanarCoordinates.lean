module

public import SteklovLean.Costa.EuclideanParametrization
public import SteklovLean.Costa.PlanarDifferential
public import SteklovLean.Costa.PlanarPrimitive
public import SteklovLean.Costa.PrimitiveSymmetries

@[expose] public section

/-! Actual horizontal coordinate principal part at the planar puncture. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Filter
open scoped Topology ComplexConjugate

/-- Analytic extension of the horizontal correction at the planar puncture. -/
def costaPlanarHorizontalCorrection (z : ℂ) : ℂ :=
  4 * z * costaScaledWpPrime z / costaPlanarDenominator z

lemma analyticAt_costaPlanarHorizontalCorrection :
    AnalyticAt ℂ costaPlanarHorizontalCorrection 0 := by
  have := analyticAt_costaScaledWpPrime
  have := analyticAt_costaPlanarDenominator
  unfold costaPlanarHorizontalCorrection
  fun_prop (disch := rw [costaPlanarDenominator_zero]; norm_num)

lemma costaPlanarHorizontalCorrection_zero : costaPlanarHorizontalCorrection 0 = 0 := by
  simp [costaPlanarHorizontalCorrection]

lemma costaPlanarHorizontalCorrection_eq {z : ℂ} (hz : z ≠ 0) :
    costaPlanarHorizontalCorrection z = costaHorizontalCorrection z := by
  rw [costaPlanarHorizontalCorrection, costaScaledWpPrime_eq hz, costaPlanarDenominator_eq hz]
  unfold costaHorizontalCorrection saddleDenominator
  by_cases hd : wp z ^ 2 - e₁ ^ 2 = 0
  · simp [hd]
  · field_simp [hz, hd]

/-- The actual two horizontal coordinates read as a complex number. -/
def costaHorizontalPosition (z : ℂ) : ℂ :=
  (costaGlobalParametrization z 0 : ℂ) + Complex.I * (costaGlobalParametrization z 1 : ℂ)

lemma costaHorizontalPosition_formula (z : ℂ) :
    costaHorizontalPosition z = conj (wpPrimitive z) / 2 +
      (Real.pi : ℂ) / 2 * z + (Real.pi : ℂ) / 4 * costaHorizontalCorrection z := by
  apply Complex.ext <;>
    simp [costaHorizontalPosition, costaGlobalParametrization_unshifted,
      costaFirstPrimitive, costaSecondPrimitive, Complex.mul_re, Complex.mul_im]
  ring

/-- Continuous remainder after subtracting the horizontal inversion principal part. -/
def costaPlanarPositionRemainder (z : ℂ) : ℂ :=
  conj (wpPlanarPrimitive z) / 2 + (Real.pi : ℂ) / 2 * z +
    (Real.pi : ℂ) / 4 * costaPlanarHorizontalCorrection z

lemma continuousAt_costaPlanarPositionRemainder : ContinuousAt costaPlanarPositionRemainder 0 := by
  have := analyticAt_wpPlanarPrimitive.continuousAt
  have := analyticAt_costaPlanarHorizontalCorrection.continuousAt
  unfold costaPlanarPositionRemainder
  fun_prop

lemma costaPlanarPositionRemainder_zero : costaPlanarPositionRemainder 0 = 0 := by
  simp [costaPlanarPositionRemainder, wpPlanarPrimitive_zero, costaPlanarHorizontalCorrection_zero]

lemma costaHorizontalPosition_planar_expansion {z : ℂ} (hz : z ≠ 0) :
    costaHorizontalPosition z = -1 / (2 * conj z) + costaPlanarPositionRemainder z := by
  rw [costaHorizontalPosition_formula, wpPrimitive_planar_expansion]
  rw [costaPlanarPositionRemainder, costaPlanarHorizontalCorrection_eq hz]
  simp only [map_add, map_div₀, map_neg, map_one]
  ring


lemma tendsto_norm_costaHorizontalPosition_planar :
    Tendsto (fun z : ℂ => ‖costaHorizontalPosition z‖) (𝓝[≠] 0) atTop := by
  have hp : Tendsto (fun z : ℂ => ‖(-1 / (2 * conj z) : ℂ)‖) (𝓝[≠] 0) atTop := by
    have h : Tendsto (fun z : ℂ => ‖z⁻¹‖) (𝓝[≠] 0) atTop :=
      tendsto_norm_inv_nhdsNE_zero_atTop
    convert! h.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2) using 1
    funext z
    simp [norm_inv, div_eq_mul_inv]
  have hr : Tendsto (fun z => ‖costaPlanarPositionRemainder z‖) (𝓝[≠] 0) (𝓝 0) := by
    have h := continuousAt_costaPlanarPositionRemainder.norm.tendsto
    simpa [costaPlanarPositionRemainder_zero] using
      h.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  apply tendsto_atTop.2
  intro b
  filter_upwards [tendsto_atTop.1 hp (b + 1),
    hr.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)), self_mem_nhdsWithin]
    with z hz hR hz0
  have hn := norm_sub_norm_le (-1 / (2 * conj z) : ℂ) (-costaPlanarPositionRemainder z)
  simp only [norm_neg, sub_neg_eq_add] at hn
  rw [← costaHorizontalPosition_planar_expansion hz0] at hn
  linarith

lemma costaHorizontalPosition_norm_le (z : ℂ) :
    ‖costaHorizontalPosition z‖ ≤ ‖costaEuclideanCover z‖ := by
  have hh : ‖costaHorizontalPosition z‖ ^ 2 =
      (costaGlobalParametrization z 0) ^ 2 + (costaGlobalParametrization z 1) ^ 2 := by
    simp [Complex.sq_norm, Complex.normSq_apply, costaHorizontalPosition]
    ring
  have he := EuclideanSpace.real_norm_sq_eq (costaEuclideanCover z)
  simp only [Fin.sum_univ_three, costaEuclideanCover_apply] at he
  have hz := sq_nonneg (costaGlobalParametrization z 2)
  have hn := norm_nonneg (costaEuclideanCover z)
  nlinarith [norm_nonneg (costaHorizontalPosition z)]

lemma tendsto_norm_costaEuclideanCover_planar :
    Tendsto (fun z : ℂ => ‖costaEuclideanCover z‖) (𝓝[≠] 0) atTop :=
  tendsto_atTop_mono costaHorizontalPosition_norm_le tendsto_norm_costaHorizontalPosition_planar

end SteklovLean.Costa
