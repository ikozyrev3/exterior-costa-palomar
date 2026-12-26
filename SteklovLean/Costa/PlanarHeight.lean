module

public import SteklovLean.Costa.PlanarInversionChart

@[expose] public section

/-! Smooth height at the compactified planar puncture. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Filter
open scoped Topology ComplexConjugate ContDiff

/-- Analytic continuation of the actual logarithmic quotient at the planar end. -/
def costaPlanarHeightQuotient (z : ℂ) : ℂ :=
  (costaScaledWp z - e₁ * z ^ 2) / (costaScaledWp z + e₁ * z ^ 2)

lemma analyticAt_costaPlanarHeightQuotient : AnalyticAt ℂ costaPlanarHeightQuotient 0 := by
  have := analyticAt_costaScaledWp
  unfold costaPlanarHeightQuotient
  fun_prop (disch := simp [costaScaledWp_zero])

lemma costaPlanarHeightQuotient_zero : costaPlanarHeightQuotient 0 = 1 := by
  simp [costaPlanarHeightQuotient, costaScaledWp_zero]

lemma costaPlanarHeightQuotient_eq {z : ℂ} (hz : z ≠ 0) :
    costaPlanarHeightQuotient z = costaVerticalQuotient z := by
  rw [costaPlanarHeightQuotient, costaScaledWp_eq hz]
  rw [mul_comm e₁ (z ^ 2), ← mul_sub, ← mul_add,
    mul_div_mul_left _ _ (pow_ne_zero 2 hz)]
  rfl

/-- The vertical coordinate, smoothly extended through the deleted parameter. -/
def costaPlanarHeight (z : ℂ) : ℝ :=
  (costaA / (8 * e₁)).re * Real.log ‖costaPlanarHeightQuotient z‖

lemma costaPlanarHeight_zero : costaPlanarHeight 0 = 0 := by
  simp [costaPlanarHeight, costaPlanarHeightQuotient_zero]

lemma costaPlanarHeight_eq {z : ℂ} (hz : z ≠ 0) :
    costaPlanarHeight z = costaVerticalLogPotential z := by
  rw [costaPlanarHeight, costaPlanarHeightQuotient_eq hz]
  rfl

lemma contDiffAt_costaPlanarHeight : ContDiffAt ℝ ∞ costaPlanarHeight 0 := by
  have hQ : ContDiffAt ℝ ∞ costaPlanarHeightQuotient 0 :=
    analyticAt_costaPlanarHeightQuotient.contDiffAt.restrict_scalars ℝ
  have hn : costaPlanarHeightQuotient 0 ≠ 0 := by rw [costaPlanarHeightQuotient_zero]; norm_num
  unfold costaPlanarHeight
  exact contDiffAt_const.mul ((hQ.norm ℂ hn).log (norm_ne_zero_iff.mpr hn))

/-- Height in the compactified horizontal coordinate supplied by the actual inverse chart. -/
def costaPlanarChartHeight (q : ℂ) : ℝ := costaPlanarHeight (costaPlanarInversionChart.symm q)

lemma costaPlanarChartHeight_zero : costaPlanarChartHeight 0 = 0 := by
  rw [costaPlanarChartHeight, costaPlanarInversionChart_symm_zero, costaPlanarHeight_zero]

lemma contDiffAt_costaPlanarChartHeight : ContDiffAt ℝ ∞ costaPlanarChartHeight 0 := by
  exact (costaPlanarInversionChart_symm_zero ▸ contDiffAt_costaPlanarHeight).comp 0
    contDiffAt_costaPlanarInversionChart_symm


lemma hasDerivAt_costaPlanarHeightQuotient : HasDerivAt costaPlanarHeightQuotient 0 0 := by
  have hA := analyticAt_costaScaledWp.differentiableAt.hasDerivAt
  have hz := ((hasDerivAt_id (0 : ℂ)).pow 2).const_mul e₁
  have h := (hA.sub hz).div (hA.add hz) (by simp [costaScaledWp_zero])
  convert! h using 1
  simp [costaScaledWp_zero]

lemma hasFDerivAt_costaPlanarHeight : HasFDerivAt costaPlanarHeight (0 : ℂ →L[ℝ] ℝ) 0 := by
  have h := hasFDerivAt_log_norm_of_hasDerivAt hasDerivAt_costaPlanarHeightQuotient
    (by rw [costaPlanarHeightQuotient_zero]; norm_num)
  have h' := h.const_mul (costaA / (8 * e₁)).re
  convert! h' using 1
  ext v
  simp [ContinuousLinearMap.comp_apply]

lemma hasFDerivAt_costaPlanarChartHeight :
    HasFDerivAt costaPlanarChartHeight (0 : ℂ →L[ℝ] ℝ) 0 := by
  have hi := (contDiffAt_costaPlanarInversionChart_symm.differentiableAt (by simp)).hasFDerivAt
  have hh : HasFDerivAt costaPlanarHeight (0 : ℂ →L[ℝ] ℝ)
      (costaPlanarInversionChart.symm 0) := by
    simpa only [costaPlanarInversionChart_symm_zero] using hasFDerivAt_costaPlanarHeight
  convert! hh.comp 0 hi using 1

end SteklovLean.Costa
