module

public import SteklovLean.Costa.PlanarHeight

@[expose] public section

/-! The actual planar end as a height graph outside a bounded horizontal region. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Filter Set Bornology
open scoped Topology ComplexConjugate

def costaHorizontalInversion (u : ℂ) : ℂ := -1 / (2 * conj u)

lemma costaHorizontalInversion_zero : costaHorizontalInversion 0 = 0 := by
  simp [costaHorizontalInversion]

lemma costaHorizontalInversion_involutive : Function.Involutive costaHorizontalInversion := by
  intro u
  by_cases hu : u = 0
  · simp [hu, costaHorizontalInversion_zero]
  · simp only [costaHorizontalInversion, map_div₀, map_neg, map_one, map_mul,
      map_ofNat, conj_conj]
    field_simp

lemma costaHorizontalInversion_ne_zero {u : ℂ} (hu : u ≠ 0) : costaHorizontalInversion u ≠ 0 := by
  intro he
  apply hu
  simpa only [he, costaHorizontalInversion_zero] using
    (costaHorizontalInversion_involutive u).symm

lemma tendsto_costaHorizontalInversion :
    Tendsto costaHorizontalInversion (cobounded ℂ) (𝓝 0) := by
  have hi : Tendsto (fun u : ℂ => u⁻¹) (cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hc := continuous_conj.continuousAt.tendsto.comp hi
  have h := hc.neg.div_const 2
  convert! h using 1
  · funext u
    simp [costaHorizontalInversion, div_eq_mul_inv]
  · simp

def costaPlanarGraphParameter (u : ℂ) : ℂ :=
  costaPlanarInversionChart.symm (costaHorizontalInversion u)

def costaPlanarGraphHeight (u : ℂ) : ℝ := costaPlanarChartHeight (costaHorizontalInversion u)

lemma costaPlanarGraphParameter_eventually_target :
    ∀ᶠ u in cobounded ℂ, costaHorizontalInversion u ∈ costaPlanarInversionChart.target :=
  tendsto_costaHorizontalInversion.eventually
    (costaPlanarInversionChart.open_target.mem_nhds zero_mem_costaPlanarInversionChart_target)

lemma costaPlanarGraphParameter_eventually_ne_zero :
    ∀ᶠ u in cobounded ℂ, costaPlanarGraphParameter u ≠ 0 := by
  filter_upwards [costaPlanarGraphParameter_eventually_target, eventually_cobounded_le_norm (E := ℂ) 1]
    with u hu hnorm
  have hu0 : u ≠ 0 := by intro h; norm_num [h] at hnorm
  intro he
  have hi := costaPlanarInversionChart.right_inv hu
  change costaPlanarInversion (costaPlanarGraphParameter u) = costaHorizontalInversion u at hi
  rw [he, costaPlanarInversion_zero] at hi
  exact costaHorizontalInversion_ne_zero hu0 hi.symm

lemma tendsto_costaPlanarGraphParameter :
    Tendsto costaPlanarGraphParameter (cobounded ℂ) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := contDiffAt_costaPlanarInversionChart_symm.continuousAt.tendsto.comp
      tendsto_costaHorizontalInversion
    convert! h using 1
    simp [costaPlanarInversionChart_symm_zero]
  · exact costaPlanarGraphParameter_eventually_ne_zero

lemma costaPlanarGraphParameter_eventually_regular :
    ∀ᶠ u in cobounded ℂ, costaPlanarGraphParameter u ∈ costaRegularParameters :=
  tendsto_costaPlanarGraphParameter.eventually costaRegularParameters_eventually_planar

lemma costaPlanarGraphParameter_horizontal :
    ∀ᶠ u in cobounded ℂ, costaHorizontalPosition (costaPlanarGraphParameter u) = u := by
  filter_upwards [costaPlanarGraphParameter_eventually_target,
    costaPlanarGraphParameter_eventually_ne_zero] with u hu hz0
  have hi := costaPlanarInversionChart.right_inv hu
  change costaPlanarInversion (costaPlanarGraphParameter u) = costaHorizontalInversion u at hi
  rw [costaPlanarInversion_eq hz0] at hi
  change costaHorizontalInversion (costaHorizontalPosition (costaPlanarGraphParameter u)) =
    costaHorizontalInversion u at hi
  exact costaHorizontalInversion_involutive.injective hi

lemma costaPlanarGraphHeight_eventually_readout :
    ∀ᶠ u in cobounded ℂ,
      costaPlanarGraphHeight u = costaVerticalLogPotential (costaPlanarGraphParameter u) := by
  filter_upwards [costaPlanarGraphParameter_eventually_ne_zero] with u hu
  exact costaPlanarHeight_eq hu

lemma tendsto_costaPlanarGraphHeight :
    Tendsto costaPlanarGraphHeight (cobounded ℂ) (𝓝 0) := by
  convert! contDiffAt_costaPlanarChartHeight.continuousAt.tendsto.comp
    tendsto_costaHorizontalInversion using 1
  simp [costaPlanarChartHeight_zero]

lemma costaPlanarGraph_eventually_position :
    ∀ᶠ u in cobounded ℂ, costaEuclideanCover (costaPlanarGraphParameter u) =
      WithLp.toLp 2 ![u.re, u.im, costaPlanarGraphHeight u] := by
  filter_upwards [costaPlanarGraphParameter_horizontal,
    costaPlanarGraphHeight_eventually_readout] with u hU hH
  have hre := congrArg Complex.re hU
  have him := congrArg Complex.im hU
  simp only [costaHorizontalPosition, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
    mul_zero, zero_mul, sub_zero, add_zero, add_im, mul_im, zero_add, one_mul] at hre him
  ext j
  fin_cases j
  · exact hre
  · exact him
  · exact hH.symm

lemma contDiffAt_costaHorizontalInversion {u : ℂ} (hu : u ≠ 0) :
    ContDiffAt ℝ 2 costaHorizontalInversion u := by
  have hc : ContDiffAt ℝ 2 (conj : ℂ → ℂ) u := Complex.conjCLE.contDiff.contDiffAt
  unfold costaHorizontalInversion
  simp only [div_eq_mul_inv]
  fun_prop (disch := simpa using hu)

lemma costaPlanarGraphHeight_eventually_contDiffAt :
    ∀ᶠ u in cobounded ℂ, ContDiffAt ℝ 2 costaPlanarGraphHeight u := by
  have hh : ∀ᶠ q in 𝓝 (0 : ℂ), ContDiffAt ℝ 2 costaPlanarChartHeight q :=
    (contDiffAt_costaPlanarChartHeight.of_le (by simp) : ContDiffAt ℝ 2 _ _).eventually (by norm_num)
  filter_upwards [tendsto_costaHorizontalInversion.eventually hh,
    eventually_cobounded_le_norm (E := ℂ) 1] with u hheight hnorm
  have hu : u ≠ 0 := by intro h; norm_num [h] at hnorm
  exact hheight.comp u (contDiffAt_costaHorizontalInversion hu)


lemma costaPlanarGraphParameter_horizontal_eventually_left_inverse :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), costaPlanarGraphParameter (costaHorizontalPosition z) = z := by
  have hs : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ costaPlanarInversionChart.source :=
    costaPlanarInversionChart.open_source.mem_nhds zero_mem_costaPlanarInversionChart_source
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz0
  unfold costaPlanarGraphParameter
  change costaPlanarInversionChart.symm (-1 / (2 * conj (costaHorizontalPosition z))) = z
  rw [← costaPlanarInversion_eq hz0, ← costaPlanarInversionChart_coe]
  exact costaPlanarInversionChart.left_inv hz

lemma costaPlanarChartHeight_isLittleO :
    costaPlanarChartHeight =o[𝓝 (0 : ℂ)] (fun q => q) := by
  simpa only [zero_add, costaPlanarChartHeight_zero, sub_zero,
    zero_apply] using
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp hasFDerivAt_costaPlanarChartHeight)

lemma costaPlanarGraphHeight_isLittleO :
    costaPlanarGraphHeight =o[cobounded ℂ] costaHorizontalInversion := by
  convert! costaPlanarChartHeight_isLittleO.comp_tendsto tendsto_costaHorizontalInversion using 1

lemma costaPlanarGraphHeight_isLittleO_inv :
    costaPlanarGraphHeight =o[cobounded ℂ] (fun u : ℂ => u⁻¹) := by
  apply costaPlanarGraphHeight_isLittleO.trans_isBigO
  apply Asymptotics.IsBigO.of_bound 1
  apply Eventually.of_forall
  intro u
  have hn : ‖costaHorizontalInversion u‖ = ‖u⁻¹‖ / 2 := by
    simp [costaHorizontalInversion, norm_inv, div_eq_mul_inv]
  rw [hn, one_mul]
  nlinarith [norm_nonneg (u⁻¹)]

end SteklovLean.Costa
