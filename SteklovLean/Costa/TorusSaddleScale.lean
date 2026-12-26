module

public import SteklovLean.Costa.LatticePeriodization
public import SteklovLean.Costa.SaddleScaleCutoff

@[expose] public section

/-! The actual cutoff position scale descended to the square torus by
periodizing its compact correction. Article invariance is a separate step. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Manifold
open scoped Topology ContDiff Classical Manifold

lemma costaLatticePeriodization_continuous_of_continuous (f : ℂ → ℝ)
    (hf : HasCompactSupport f) (hc : Continuous f) : Continuous (costaLatticePeriodization f) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨S, hS⟩ := costaLatticePeriodization_local_sum f hf z
  have hs : Continuous (fun w : ℂ ↦ ∑ l ∈ S, f (w+l)) :=
    continuous_finsetSum S (fun l _ ↦ hc.comp (continuous_id.add continuous_const))
  apply hs.continuousAt.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds z zero_lt_one] with w hw
  exact hS w hw

lemma costaTorusPeriodization_continuous_of_continuous (f : ℂ → ℝ)
    (hf : HasCompactSupport f) (hc : Continuous f) : Continuous (costaTorusPeriodization f) := by
  apply (QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuous_iff.mpr
  exact costaLatticePeriodization_continuous_of_continuous f hf hc

def costaSaddleScaleCorrection (w : ℂ) : ℝ :=
  costaSaddleScaleOnCover (omega+w)-3*costaSaddleScaleRho

lemma costaSaddleScaleCorrection_hasCompactSupport : HasCompactSupport costaSaddleScaleCorrection :=
  costaSaddleScaleOnCover_correction_hasCompactSupport.comp_homeomorph (Homeomorph.addLeft omega)

lemma costaSaddleScaleCorrection_continuous : Continuous costaSaddleScaleCorrection :=
  (costaSaddleScaleOnCover_continuous.comp (continuous_const.add continuous_id)).sub continuous_const

lemma costaSaddleScaleCorrection_zero_outside (w : ℂ) (hw : costaSaddleScaleRadius/4 ≤ ‖w‖) :
    costaSaddleScaleCorrection w = 0 := by
  unfold costaSaddleScaleCorrection
  rw [costaSaddleScaleOnCover_eq_const (omega+w) (by simpa only [add_sub_cancel_left] using hw), sub_self]

lemma costaSaddleScaleCorrection_contDiffAt (w : ℂ) (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ costaSaddleScaleCorrection w :=
  ((costaSaddleScaleOnCover_contDiffAt (omega+w) (by
      intro he
      have hh := congrArg (fun t : ℂ ↦ t-omega) he
      exact hw (by simpa only [add_sub_cancel_left, sub_self] using hh))).comp w
    (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const

def costaPeriodicSaddleScale (w : ℂ) : ℝ :=
  3*costaSaddleScaleRho + costaLatticePeriodization costaSaddleScaleCorrection w

lemma costaPeriodicSaddleScale_add_period (l : squareLattice) (w : ℂ) :
    costaPeriodicSaddleScale (w+l) = costaPeriodicSaddleScale w := by
  simp only [costaPeriodicSaddleScale, costaLatticePeriodization_add_period]

lemma costaPeriodicSaddleScale_eq_cover (w : ℂ) (hw : ‖w‖ < 1/2) :
    costaPeriodicSaddleScale w = costaSaddleScaleOnCover (omega+w) := by
  unfold costaPeriodicSaddleScale
  rw [costaLatticePeriodization_eq_near_origin costaSaddleScaleCorrection
    (fun v hv ↦ costaSaddleScaleCorrection_zero_outside v (by linarith [costaSaddleScaleRadius_le])) w hw]
  unfold costaSaddleScaleCorrection
  ring

lemma costaPeriodicSaddleScale_zero : costaPeriodicSaddleScale 0 = 0 := by
  rw [costaPeriodicSaddleScale_eq_cover 0 (by simp), add_zero, costaSaddleScaleOnCover_omega]

lemma costaPeriodicSaddleScale_local_value (w : ℂ) :
    costaPeriodicSaddleScale w = 3*costaSaddleScaleRho ∨
      ∃ l : squareLattice, ‖w+(l : ℂ)‖ < costaSaddleScaleRadius/4 ∧
        costaPeriodicSaddleScale w = costaSaddleScaleOnCover (omega+(w+l)) := by
  by_cases hs : ∃ l : squareLattice, costaSaddleScaleCorrection (w+l) ≠ 0
  · obtain ⟨l, hl⟩ := hs
    have hn : ‖w+(l : ℂ)‖ < costaSaddleScaleRadius/4 :=
      lt_of_not_ge (fun h ↦ hl (costaSaddleScaleCorrection_zero_outside _ h))
    refine Or.inr ⟨l, hn, ?_⟩
    exact (costaPeriodicSaddleScale_add_period l w).symm.trans
      (costaPeriodicSaddleScale_eq_cover _ (by linarith [costaSaddleScaleRadius_le]))
  · push Not at hs
    left
    unfold costaPeriodicSaddleScale costaLatticePeriodization
    simp only [hs, tsum_zero, add_zero]

lemma costaPeriodicSaddleScale_bounds (w : ℂ) :
    0 ≤ costaPeriodicSaddleScale w ∧ costaPeriodicSaddleScale w ≤ 3*costaSaddleScaleRho := by
  rcases costaPeriodicSaddleScale_local_value w with h | ⟨l, _, h⟩
  · rw [h]
    exact ⟨by positivity [costaSaddleScaleRho_pos], le_rfl⟩
  · rw [h]
    exact costaSaddleScaleOnCover_bounds _

lemma costaPeriodicSaddleScale_pos (w : ℂ) (hw : w ∉ squareLattice) :
    0 < costaPeriodicSaddleScale w := by
  rcases costaPeriodicSaddleScale_local_value w with h | ⟨l, _, h⟩
  · rw [h]
    positivity [costaSaddleScaleRho_pos]
  · rw [h]
    apply costaSaddleScaleOnCover_pos
    intro he
    have hz : w+(l : ℂ) = 0 := by simpa only [add_eq_left] using he
    have hew : w = -(l : ℂ) := eq_neg_of_add_eq_zero_left hz
    exact hw (hew ▸ squareLattice.neg_mem l.property)

lemma costaPeriodicSaddleScale_zero_iff (w : ℂ) : costaPeriodicSaddleScale w = 0 ↔ w ∈ squareLattice := by
  constructor
  · intro h
    by_contra hn
    have hp := costaPeriodicSaddleScale_pos w hn
    linarith
  · intro hw
    have he := costaPeriodicSaddleScale_add_period ⟨w,hw⟩ 0
    simpa only [zero_add, costaPeriodicSaddleScale_zero] using he


lemma costaPeriodicSaddleScale_contDiffAt (w : ℂ) (hw : w ∉ squareLattice) :
    ContDiffAt ℝ ∞ costaPeriodicSaddleScale w := by
  apply contDiffAt_const.add
  apply costaLatticePeriodization_contDiffAt _ costaSaddleScaleCorrection_hasCompactSupport
  intro l
  apply costaSaddleScaleCorrection_contDiffAt
  intro hz
  have he : w = -(l : ℂ) := eq_neg_of_add_eq_zero_left hz
  exact hw (he ▸ squareLattice.neg_mem l.property)

def costaTorusSaddleScale (q : CostaParameterTorus) : ℝ :=
  3*costaSaddleScaleRho + costaTorusPeriodization costaSaddleScaleCorrection (q-costaTorusProjection omega)

lemma costaTorusSaddleScale_coe (z : ℂ) :
    costaTorusSaddleScale (costaTorusProjection z) = costaPeriodicSaddleScale (z-omega) := by
  unfold costaTorusSaddleScale costaPeriodicSaddleScale
  have he : costaTorusProjection z-costaTorusProjection omega = costaTorusProjection (z-omega) := by
    simp only [costaTorusProjection, QuotientAddGroup.mk_sub]
  rw [he, costaTorusPeriodization_coe]

lemma costaTorusSaddleScale_continuous : Continuous costaTorusSaddleScale :=
  continuous_const.add ((costaTorusPeriodization_continuous_of_continuous _
    costaSaddleScaleCorrection_hasCompactSupport costaSaddleScaleCorrection_continuous).comp
      (continuous_id.sub continuous_const))

lemma costaTorusSaddleScale_bounds (q : CostaParameterTorus) :
    0 ≤ costaTorusSaddleScale q ∧ costaTorusSaddleScale q ≤ 3*costaSaddleScaleRho := by
  have h := costaPeriodicSaddleScale_bounds (Quotient.out q-omega)
  simpa only [← costaTorusSaddleScale_coe, costaTorusProjection, Quotient.out_eq] using h

lemma costaTorusSaddleScale_zero_iff (q : CostaParameterTorus) :
    costaTorusSaddleScale q = 0 ↔ q = costaTorusProjection omega := by
  have h := costaPeriodicSaddleScale_zero_iff (Quotient.out q-omega)
  have he : q = costaTorusProjection omega ↔ Quotient.out q-omega ∈ squareLattice := by
    simpa only [costaTorusProjection, Quotient.out_eq, Submodule.mem_toAddSubgroup] using
      (QuotientAddGroup.eq_iff_sub_mem (N := squareLattice.toAddSubgroup) (x := Quotient.out q) (y := omega))
  have hp : costaTorusSaddleScale q = 0 ↔ Quotient.out q-omega ∈ squareLattice := by
    simpa only [← costaTorusSaddleScale_coe, costaTorusProjection, Quotient.out_eq] using h
  exact hp.trans he.symm

lemma costaTorusSaddleScale_pos (q : CostaParameterTorus) (hq : q ≠ costaTorusProjection omega) :
    0 < costaTorusSaddleScale q :=
  lt_of_le_of_ne (costaTorusSaddleScale_bounds q).1 (Ne.symm (fun h ↦ hq ((costaTorusSaddleScale_zero_iff q).mp h)))

lemma costaTorusSaddleScale_eq_position_near (z : ℂ)
    (hz : z ∈ closedBall omega (costaSaddleScaleRadius/18)) :
    costaTorusSaddleScale (costaTorusProjection z) = ‖costaEuclideanCover z‖ := by
  rw [costaTorusSaddleScale_coe, costaPeriodicSaddleScale_eq_cover (z-omega) (by
    have hn : ‖z-omega‖ ≤ costaSaddleScaleRadius/18 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    linarith [costaSaddleScaleRadius_le])]
  simpa only [add_sub_cancel] using costaSaddleScaleOnCover_eq_position_near_saddle z hz

lemma costaTorusSaddleScale_cover_contDiffAt (z : ℂ) (hz : z-omega ∉ squareLattice) :
    ContDiffAt ℝ ∞ (costaTorusSaddleScale ∘ costaTorusProjection) z := by
  have hc : ContDiffAt ℝ ∞ (fun w ↦ costaPeriodicSaddleScale (w-omega)) z :=
    ContDiffAt.comp (f := fun w : ℂ ↦ w-omega) (g := costaPeriodicSaddleScale) z
      (costaPeriodicSaddleScale_contDiffAt (z-omega) hz) (contDiffAt_id.sub contDiffAt_const)
  exact hc.congr_of_eventuallyEq (Eventually.of_forall costaTorusSaddleScale_coe)

lemma costaTorusSaddleScale_contMDiffAt (q : CostaParameterTorus) (hq : q ≠ costaTorusProjection omega) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ costaTorusSaddleScale q := by
  have hn : Quotient.out q-omega ∉ squareLattice := by
    intro h
    apply hq
    have he : costaTorusProjection (Quotient.out q) = costaTorusProjection omega :=
      QuotientAddGroup.eq_iff_sub_mem.mpr h
    simpa only [costaTorusProjection, Quotient.out_eq] using he
  apply contMDiffAt_iff.mpr
  refine ⟨costaTorusSaddleScale_continuous.continuousAt, ?_⟩
  have h := costaTorusSaddleScale_cover_contDiffAt (Quotient.out q) hn
  apply ContDiffAt.contDiffWithinAt
  convert! h using 1
  · funext w
    change costaTorusSaddleScale ((costaTorusChart q).symm w) = _
    rw [costaTorusChart_symm]
    rfl
  · exact costaTorusChart_apply q

lemma costaTorusSaddleScale_eq_const_outside (q : CostaParameterTorus)
    (hq : q ∉ costaTorusProjection '' ball omega (costaSaddleScaleRadius/4)) :
    costaTorusSaddleScale q = 3*costaSaddleScaleRho := by
  rcases costaPeriodicSaddleScale_local_value (Quotient.out q-omega) with h | ⟨l, hl, _he⟩
  · simpa only [← costaTorusSaddleScale_coe, costaTorusProjection, Quotient.out_eq] using h
  · exfalso
    apply hq
    refine ⟨omega+(Quotient.out q-omega+(l : ℂ)), ?_, ?_⟩
    · simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hl
    · have hperiod := costaTorusProjection_add_period (Quotient.out q) l
      have hnorm : omega+(Quotient.out q-omega+(l : ℂ)) = Quotient.out q+(l : ℂ) := by ring
      rw [hnorm]
      simpa only [costaTorusProjection, Quotient.out_eq] using hperiod


lemma costaTorusSaddleScale_lift_eq_position_germ :
    (costaTorusSaddleScale ∘ costaTorusProjection) =ᶠ[𝓝 omega] (fun z ↦ ‖costaEuclideanCover z‖) := by
  filter_upwards [Metric.ball_mem_nhds omega (show 0 < costaSaddleScaleRadius/18 by positivity [costaSaddleScaleRadius_pos])]
    with z hz
  exact costaTorusSaddleScale_eq_position_near z (Metric.ball_subset_closedBall hz)

end SteklovLean.Costa
