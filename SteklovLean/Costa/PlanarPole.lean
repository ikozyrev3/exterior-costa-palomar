module

public import SteklovLean.Costa.VerticalLogarithmicData

@[expose] public section

/-! Actual pole data at the deleted planar parameter, before geometric end estimates. -/
noncomputable section
namespace SteklovLean.Costa
open Filter
open scoped Topology

/-- The analytic regular part after removing the pole at zero. -/
def costaWpRegularPart (z : ℂ) : ℂ := squarePeriods.weierstrassPExcept 0 z

lemma analyticAt_costaWpRegularPart : AnalyticAt ℂ costaWpRegularPart 0 := by
  exact squarePeriods.analyticOnNhd_weierstrassPExcept 0 0 (by simp)


lemma wp_eq_planar_pole (z : ℂ) : wp z = costaWpRegularPart z + 1 / z ^ 2 := by
  simpa [wp, costaWpRegularPart] using
    (squarePeriods.weierstrassPExcept_add ⟨0, squarePeriods.lattice.zero_mem⟩ z).symm

/-- Analytic extension of the product `z² wp(z)` from the punctured plane. -/
def costaScaledWp (z : ℂ) : ℂ := 1 + z ^ 2 * costaWpRegularPart z

lemma analyticAt_costaScaledWp : AnalyticAt ℂ costaScaledWp 0 := by
  have := analyticAt_costaWpRegularPart
  unfold costaScaledWp
  fun_prop

lemma costaScaledWp_zero : costaScaledWp 0 = 1 := by simp [costaScaledWp]

lemma costaScaledWp_eq {z : ℂ} (hz : z ≠ 0) : costaScaledWp z = z ^ 2 * wp z := by
  rw [wp_eq_planar_pole]
  unfold costaScaledWp
  field_simp
  ring

lemma tendsto_scaled_wp_planar :
    Tendsto (fun z : ℂ => z ^ 2 * wp z) (𝓝[≠] 0) (𝓝 1) := by
  have h : Tendsto costaScaledWp (𝓝[≠] 0) (𝓝 (costaScaledWp 0)) :=
    analyticAt_costaScaledWp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [costaScaledWp_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact costaScaledWp_eq hz


/-- Analytic extension of `z³ wpPrime(z)` at the planar puncture. -/
def costaScaledWpPrime (z : ℂ) : ℂ :=
  -2 + z ^ 3 * squarePeriods.derivWeierstrassPExcept 0 z

lemma analyticAt_costaScaledWpPrime : AnalyticAt ℂ costaScaledWpPrime 0 := by
  have := squarePeriods.analyticAt_derivWeierstrassPExcept 0
  unfold costaScaledWpPrime
  fun_prop

lemma costaScaledWpPrime_zero : costaScaledWpPrime 0 = -2 := by
  simp [costaScaledWpPrime]

lemma costaScaledWpPrime_eq {z : ℂ} (hz : z ≠ 0) :
    costaScaledWpPrime z = z ^ 3 * wpPrime z := by
  have h := squarePeriods.derivWeierstrassPExcept_sub
    ⟨0, squarePeriods.lattice.zero_mem⟩ z
  simp only [sub_zero] at h
  change _ = z ^ 3 * squarePeriods.derivWeierstrassP z
  rw [← h]
  unfold costaScaledWpPrime
  field_simp
  ring


lemma tendsto_costaVerticalQuotient_planar :
    Tendsto costaVerticalQuotient (𝓝[≠] 0) (𝓝 1) := by
  have hz : Tendsto (fun z : ℂ => z ^ 2 * e₁) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (((continuous_pow 2).continuousAt (x := (0 : ℂ))).mul_const e₁).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h := (tendsto_scaled_wp_planar.sub hz).div (tendsto_scaled_wp_planar.add hz)
    (by norm_num : (1 : ℂ) + 0 ≠ 0)
  simp only [sub_zero, add_zero, div_self one_ne_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change (z ^ 2 * wp z - z ^ 2 * e₁) / (z ^ 2 * wp z + z ^ 2 * e₁) = _
  rw [← mul_sub, ← mul_add, mul_div_mul_left _ _ (pow_ne_zero 2 hz)]
  rfl

lemma tendsto_costaVerticalLogPotential_planar :
    Tendsto costaVerticalLogPotential (𝓝[≠] 0) (𝓝 0) := by
  have h := tendsto_costaVerticalQuotient_planar.norm.log (by norm_num)
  have h' := h.const_mul (costaA / (8 * e₁)).re
  convert! h' using 1
  simp

end SteklovLean.Costa
