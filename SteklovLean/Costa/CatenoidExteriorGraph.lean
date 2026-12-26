module

public import SteklovLean.Costa.CatenoidHorizontal
public import SteklovLean.Costa.TorusSymmetryDomains

@[expose] public section

/-! The actual half-period end as an exterior graph with logarithmic radial height. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Filter Set Bornology
open scoped Topology ContDiff

def costaCatenoidHorizontalInversion (u : ℂ) : ℂ := costaCatenoidHorizontalScale / u


lemma costaCatenoidHorizontalInversion_involutive : Function.Involutive costaCatenoidHorizontalInversion := by
  intro u
  simp [costaCatenoidHorizontalInversion, div_div_cancel₀ costaCatenoidHorizontalScale_ne_zero]

lemma tendsto_costaCatenoidHorizontalInversion :
    Tendsto costaCatenoidHorizontalInversion (cobounded ℂ) (𝓝 0) := by
  have hi : Tendsto (fun u : ℂ => u⁻¹) (cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  convert! hi.const_mul costaCatenoidHorizontalScale using 1
  simp [mul_zero]

/-- Displacement from 1/2 of the actual point with horizontal coordinate u. -/
def costaHalfGraphDisplacement (u : ℂ) : ℂ :=
  costaHalfInversionChart.symm (costaCatenoidHorizontalInversion u)

def costaHalfGraphHeight (u : ℂ) : ℝ :=
  costaVerticalLogPotential (1 / 2 + costaHalfGraphDisplacement u)

lemma costaHalfGraphDisplacement_eventually_target :
    ∀ᶠ u in cobounded ℂ, costaCatenoidHorizontalInversion u ∈ costaHalfInversionChart.target :=
  tendsto_costaCatenoidHorizontalInversion.eventually
    (costaHalfInversionChart.open_target.mem_nhds zero_mem_costaHalfInversionChart_target)

lemma costaHalfGraphDisplacement_eventually_ne_zero :
    ∀ᶠ u in cobounded ℂ, costaHalfGraphDisplacement u ≠ 0 := by
  filter_upwards [costaHalfGraphDisplacement_eventually_target,
    eventually_cobounded_le_norm (E := ℂ) 1] with u hu hnorm
  have hu0 : u ≠ 0 := by intro h; norm_num [h] at hnorm
  intro he
  have hi := costaHalfInversionChart.right_inv hu
  change costaHalfInversion (costaHalfGraphDisplacement u) = costaCatenoidHorizontalInversion u at hi
  rw [he, costaHalfInversion_zero] at hi
  exact (div_ne_zero costaCatenoidHorizontalScale_ne_zero hu0) hi.symm

lemma tendsto_costaHalfGraphDisplacement :
    Tendsto costaHalfGraphDisplacement (cobounded ℂ) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := contDiffAt_costaHalfInversionChart_symm.continuousAt.tendsto.comp
      tendsto_costaCatenoidHorizontalInversion
    convert! h using 1
    simp [costaHalfInversionChart_symm_zero]
  · exact costaHalfGraphDisplacement_eventually_ne_zero

lemma costaHalfGraphDisplacement_eventually_regular :
    ∀ᶠ u in cobounded ℂ, 1 / 2 + costaHalfGraphDisplacement u ∈ costaRegularParameters :=
  tendsto_costaHalfGraphDisplacement.eventually costaRegularParameters_eventually_half

lemma costaHalfGraphDisplacement_horizontal :
    ∀ᶠ u in cobounded ℂ, costaHorizontalPosition (1 / 2 + costaHalfGraphDisplacement u) = u := by
  filter_upwards [costaHalfGraphDisplacement_eventually_target,
    costaHalfGraphDisplacement_eventually_ne_zero] with u hu hz0
  have hi := costaHalfInversionChart.right_inv hu
  change costaHalfInversion (costaHalfGraphDisplacement u) = costaCatenoidHorizontalInversion u at hi
  rw [costaHalfInversion_eq hz0] at hi
  exact costaCatenoidHorizontalInversion_involutive.injective hi

lemma costaHalfGraph_eventually_position :
    ∀ᶠ u in cobounded ℂ, costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u) =
      WithLp.toLp 2 ![u.re, u.im, costaHalfGraphHeight u] := by
  filter_upwards [costaHalfGraphDisplacement_horizontal] with u hU
  have hre := congrArg Complex.re hU
  have him := congrArg Complex.im hU
  simp only [costaHorizontalPosition, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
    mul_zero, zero_mul, sub_zero, add_zero, add_im, mul_im, zero_add, one_mul] at hre him
  ext j
  fin_cases j
  · exact hre
  · exact him
  · rfl

lemma tendsto_costaHalfGraphHeight : Tendsto costaHalfGraphHeight (cobounded ℂ) atBot := by
  convert! tendsto_costaVerticalLogPotential_half.comp tendsto_costaHalfGraphDisplacement using 1

lemma contDiffAt_costaCatenoidHorizontalInversion {u : ℂ} (hu : u ≠ 0) :
    ContDiffAt ℝ 2 costaCatenoidHorizontalInversion u := by
  unfold costaCatenoidHorizontalInversion
  simp only [div_eq_mul_inv]
  fun_prop

lemma costaHalfGraphDisplacement_eventually_contDiffAt :
    ∀ᶠ u in cobounded ℂ, ContDiffAt ℝ 2 costaHalfGraphDisplacement u := by
  have hh : ∀ᶠ q in 𝓝 (0 : ℂ), ContDiffAt ℝ 2 (costaHalfInversionChart.symm : ℂ → ℂ) q :=
    (contDiffAt_costaHalfInversionChart_symm.of_le (by simp) : ContDiffAt ℝ 2 _ _).eventually (by norm_num)
  filter_upwards [tendsto_costaCatenoidHorizontalInversion.eventually hh,
    eventually_cobounded_le_norm (E := ℂ) 1] with u hheight hnorm
  have hu : u ≠ 0 := by intro h; norm_num [h] at hnorm
  exact hheight.comp u (contDiffAt_costaCatenoidHorizontalInversion hu)

lemma costaHalfGraphHeight_eventually_contDiffAt :
    ∀ᶠ u in cobounded ℂ, ContDiffAt ℝ 2 costaHalfGraphHeight u := by
  filter_upwards [costaHalfGraphDisplacement_eventually_contDiffAt,
    costaHalfGraphDisplacement_eventually_regular] with u hD hreg
  exact ((contDiffAt_costaVerticalLogPotential hreg).of_le (by simp)).comp u
    (contDiffAt_const.add hD)


lemma costaHalfGraphDisplacement_eventually_left_inverse :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), costaHalfGraphDisplacement (costaHorizontalPosition (1 / 2 + w)) = w := by
  have hs : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ costaHalfInversionChart.source :=
    costaHalfInversionChart.open_source.mem_nhds zero_mem_costaHalfInversionChart_source
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw0
  unfold costaHalfGraphDisplacement costaCatenoidHorizontalInversion
  rw [← costaHalfInversion_eq hw0, ← costaHalfInversionChart_coe]
  exact costaHalfInversionChart.left_inv hw

/-- Constant term of the lower catenoidal height as a function of horizontal radius. -/
def costaHalfRadialConstant : ℝ :=
  costaCatenoidLogCoefficient * Real.log ‖costaCatenoidHorizontalScale‖ +
    (costaA / (8 * e₁)).re * Real.log ‖e₁‖


lemma tendsto_negative_quarter_turn_cobounded :
    Tendsto (fun u : ℂ => -I * u) (cobounded ℂ) (cobounded ℂ) := by
  apply tendsto_norm_atTop_iff_cobounded.mp
  simpa only [norm_mul, norm_neg, norm_I, one_mul] using
    (tendsto_norm_cobounded_atTop (E := ℂ))

/-- Actual parameter on the upper end, obtained by the proved quarter-turn symmetry. -/
def costaUpperGraphParameter (u : ℂ) : ℂ :=
  I * (1 / 2 + costaHalfGraphDisplacement (-I * u))

def costaUpperGraphHeight (u : ℂ) : ℝ := -costaHalfGraphHeight (-I * u)

lemma costaEuclideanCover_I_mul_readout (z : ℂ) : costaEuclideanCover (I * z) =
    WithLp.toLp 2 ![-costaEuclideanCover z 1, costaEuclideanCover z 0, -costaEuclideanCover z 2] := by
  ext j
  fin_cases j
  · exact congrFun (costaGlobalParametrization_I_mul z) 0
  · exact congrFun (costaGlobalParametrization_I_mul z) 1
  · exact congrFun (costaGlobalParametrization_I_mul z) 2

lemma costaUpperGraphParameter_eventually_regular :
    ∀ᶠ u in cobounded ℂ, costaUpperGraphParameter u ∈ costaRegularParameters := by
  filter_upwards [tendsto_negative_quarter_turn_cobounded.eventually
    costaHalfGraphDisplacement_eventually_regular] with u hu
  exact (costaRegularParameters_I_mul _).mpr hu

lemma costaUpperGraph_eventually_position :
    ∀ᶠ u in cobounded ℂ, costaEuclideanCover (costaUpperGraphParameter u) =
      WithLp.toLp 2 ![u.re, u.im, costaUpperGraphHeight u] := by
  filter_upwards [tendsto_negative_quarter_turn_cobounded.eventually
    costaHalfGraph_eventually_position] with u hu
  rw [costaUpperGraphParameter, costaEuclideanCover_I_mul_readout, hu]
  ext j
  fin_cases j <;> simp [costaUpperGraphHeight, Complex.mul_re, Complex.mul_im]

lemma costaUpperGraphHeight_eventually_contDiffAt :
    ∀ᶠ u in cobounded ℂ, ContDiffAt ℝ 2 costaUpperGraphHeight u := by
  filter_upwards [tendsto_negative_quarter_turn_cobounded.eventually
    costaHalfGraphHeight_eventually_contDiffAt] with u hu
  exact (hu.comp u (show ContDiffAt ℝ 2 (fun u : ℂ => -I * u) u by fun_prop)).neg


lemma tendsto_costaUpperGraphHeight : Tendsto costaUpperGraphHeight (cobounded ℂ) atTop := by
  convert! (tendsto_neg_atBot_atTop.comp tendsto_costaHalfGraphHeight).comp
    tendsto_negative_quarter_turn_cobounded using 1


lemma tendsto_costaUpperGraphParameter :
    Tendsto costaUpperGraphParameter (cobounded ℂ) (𝓝 (I / 2)) := by
  have hd := (tendsto_costaHalfGraphDisplacement.mono_right nhdsWithin_le_nhds).comp
    tendsto_negative_quarter_turn_cobounded
  have h := (hd.const_add (1 / 2 : ℂ)).const_mul I
  convert! h using 1
  simp only [add_zero]
  congr 1
  ring

end SteklovLean.Costa
