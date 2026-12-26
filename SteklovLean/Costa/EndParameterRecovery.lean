module

public import SteklovLean.Costa.RegularEndGraphs

@[expose] public section

/-! Recovery of actual parameters and graph readouts at every puncture. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set Filter Bornology
open scoped Topology ComplexConjugate

lemma costaHorizontalPosition_I_mul (z : ℂ) :
    costaHorizontalPosition (I * z) = I * costaHorizontalPosition z := by
  apply Complex.ext <;>
    simp [costaHorizontalPosition, costaGlobalParametrization_I_mul, Complex.mul_re, Complex.mul_im]

lemma tendsto_negative_quarter_turn_nhdsNE :
    Tendsto (fun w : ℂ => -I * w) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : ContinuousAt (fun w : ℂ => -I * w) 0 := by fun_prop
    simpa only [mul_zero] using hc.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw

lemma costaUpperGraphParameter_eventually_left_inverse :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      costaUpperGraphParameter (costaHorizontalPosition (I / 2 + w)) = I / 2 + w := by
  filter_upwards [tendsto_negative_quarter_turn_nhdsNE.eventually
    costaHalfGraphDisplacement_eventually_left_inverse] with w hw
  have he : I / 2 + w = I * (1 / 2 + -I * w) := by ring_nf; simp [I_sq]
  rw [he, costaHorizontalPosition_I_mul]
  unfold costaUpperGraphParameter
  rw [show -I * (I * costaHorizontalPosition (1 / 2 + -I * w)) =
    costaHorizontalPosition (1 / 2 + -I * w) by simp [← mul_assoc], hw]

lemma costaUpperGraphHeight_readout (u : ℂ) :
    costaUpperGraphHeight u = costaVerticalLogPotential (costaUpperGraphParameter u) := by
  rw [costaUpperGraphHeight, costaUpperGraphParameter, costaVerticalLogPotential_I_mul]
  rfl

lemma costaPlanarGraphHeight_eventually_left_readout :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), costaPlanarGraphHeight (costaHorizontalPosition z) = costaVerticalLogPotential z := by
  have ht : Tendsto costaHorizontalPosition (𝓝[≠] 0) (cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.mp tendsto_norm_costaHorizontalPosition_planar
  filter_upwards [costaPlanarGraphParameter_horizontal_eventually_left_inverse,
    ht.eventually costaPlanarGraphHeight_eventually_readout] with z hz hh
  rwa [hz] at hh

lemma costaHalfGraphHeight_eventually_left_readout :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), costaHalfGraphHeight (costaHorizontalPosition (1 / 2 + w)) =
      costaVerticalLogPotential (1 / 2 + w) := by
  filter_upwards [costaHalfGraphDisplacement_eventually_left_inverse] with w hw
  rw [costaHalfGraphHeight, hw]

lemma costaUpperGraphHeight_eventually_left_readout :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), costaUpperGraphHeight (costaHorizontalPosition (I / 2 + w)) =
      costaVerticalLogPotential (I / 2 + w) := by
  filter_upwards [costaUpperGraphParameter_eventually_left_inverse] with w hw
  rw [costaUpperGraphHeight_readout, hw]

lemma tendsto_norm_costaHorizontalPosition_half :
    Tendsto (fun w : ℂ => ‖costaHorizontalPosition (1 / 2 + w)‖) (𝓝[≠] 0) atTop := by
  have hs := tendsto_scaled_costaHorizontalPosition_half.norm
  have hk : 0 < ‖costaCatenoidHorizontalScale‖ := norm_pos_iff.mpr costaCatenoidHorizontalScale_ne_zero
  have hp := (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).atTop_mul_pos hk hs
  apply hp.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [norm_mul, norm_inv, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw), one_mul]

lemma tendsto_norm_costaHorizontalPosition_I_half :
    Tendsto (fun w : ℂ => ‖costaHorizontalPosition (I / 2 + w)‖) (𝓝[≠] 0) atTop := by
  have h := tendsto_norm_costaHorizontalPosition_half.comp tendsto_negative_quarter_turn_nhdsNE
  apply h.congr'
  filter_upwards [Eventually.of_forall (fun w : ℂ => True.intro)] with w _
  have he : I / 2 + w = I * (1 / 2 + -I * w) := by ring_nf; simp [I_sq]
  rw [he, costaHorizontalPosition_I_mul, norm_mul, norm_I, one_mul]
  rfl

lemma costaEuclideanCover_eq_endGraph {f : CostaEndPlane → ℝ} {z : ℂ}
    (hh : f (costaEndPlaneCoordinate.symm (costaHorizontalPosition z)) = costaVerticalLogPotential z) :
    costaEuclideanCover z = costaEndGraphPoint f (costaEndPlaneCoordinate.symm (costaHorizontalPosition z)) := by
  ext j
  fin_cases j
  · change costaGlobalParametrization z 0 = (costaHorizontalPosition z).re
    simp [costaHorizontalPosition]
  · change costaGlobalParametrization z 1 = (costaHorizontalPosition z).im
    simp [costaHorizontalPosition]
  · exact hh.symm

lemma costa_cover_eventually_endGraph (a : ℂ) (f : CostaEndPlane → ℝ) (R : ℝ)
    (hn : Tendsto (fun w : ℂ => ‖costaHorizontalPosition (a + w)‖) (𝓝[≠] 0) atTop)
    (hh : ∀ᶠ w in 𝓝[≠] (0 : ℂ), f (costaEndPlaneCoordinate.symm (costaHorizontalPosition (a + w))) =
      costaVerticalLogPotential (a + w)) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), costaEuclideanCover (a + w) ∈
      costaEndGraphPoint f '' {x : CostaEndPlane | R ≤ ‖x‖} := by
  filter_upwards [tendsto_atTop.1 hn R, hh] with w hn hh
  refine ⟨costaEndPlaneCoordinate.symm (costaHorizontalPosition (a + w)), ?_,
    (costaEuclideanCover_eq_endGraph hh).symm⟩
  change R ≤ ‖costaEndPlaneCoordinate.symm (costaHorizontalPosition (a + w))‖
  rwa [costaEndPlaneCoordinate.symm.norm_map]

lemma costa_cover_planar_eventually_endGraph (R : ℝ) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), costaEuclideanCover w ∈
      costaEndGraphPoint costaPlanarEndHeight '' {x : CostaEndPlane | R ≤ ‖x‖} := by
  have hn : Tendsto (fun w : ℂ => ‖costaHorizontalPosition (0 + w)‖) (𝓝[≠] 0) atTop := by
    simpa only [zero_add] using tendsto_norm_costaHorizontalPosition_planar
  have hh : ∀ᶠ w in 𝓝[≠] (0 : ℂ), costaPlanarEndHeight
      (costaEndPlaneCoordinate.symm (costaHorizontalPosition (0 + w))) = costaVerticalLogPotential (0 + w) := by
    simpa only [zero_add, costaPlanarEndHeight, costaEndPlaneCoordinate.apply_symm_apply] using
      costaPlanarGraphHeight_eventually_left_readout
  simpa only [zero_add] using costa_cover_eventually_endGraph 0 costaPlanarEndHeight R hn hh

lemma costa_cover_half_eventually_endGraph (R : ℝ) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), costaEuclideanCover (1 / 2 + w) ∈
      costaEndGraphPoint costaLowerEndHeight '' {x : CostaEndPlane | R ≤ ‖x‖} := by
  apply costa_cover_eventually_endGraph (1 / 2) costaLowerEndHeight R tendsto_norm_costaHorizontalPosition_half
  simpa only [costaLowerEndHeight, costaEndPlaneCoordinate.apply_symm_apply] using
    costaHalfGraphHeight_eventually_left_readout

lemma costa_cover_I_half_eventually_endGraph (R : ℝ) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), costaEuclideanCover (I / 2 + w) ∈
      costaEndGraphPoint costaUpperEndHeight '' {x : CostaEndPlane | R ≤ ‖x‖} := by
  apply costa_cover_eventually_endGraph (I / 2) costaUpperEndHeight R tendsto_norm_costaHorizontalPosition_I_half
  simpa only [costaUpperEndHeight, costaEndPlaneCoordinate.apply_symm_apply] using
    costaUpperGraphHeight_eventually_left_readout

end SteklovLean.Costa
