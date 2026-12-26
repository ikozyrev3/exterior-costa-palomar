module

public import SteklovLean.Costa.FlowEndTranslation

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

variable (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)

def costaEndVerticalRegion (z : ℂ) : Prop :=
  z ∈ costaRegularParameters ∧ costaEuclideanCover z ≠ 0 ∧
  2 * D.outerRadius < ‖costaArticleAmbientHorizontalPosition (costaEuclideanCover z)‖ ∧
  (|costaEuclideanCover z 2| < 1 / 2 ∨ 2 < |costaEuclideanCover z 2|)

lemma end_region {f : ℂ → ℂ}
    (hr : ∀ᶠ w in 𝓝[≠] (0 : ℂ), f w ∈ costaRegularParameters)
    (ho : Tendsto (fun w => ‖costaHorizontalPosition (f w)‖) (𝓝[≠] 0) atTop)
    (hh : ∀ᶠ w in 𝓝[≠] (0 : ℂ), |costaVerticalLogPotential (f w)| < 1 / 2 ∨
      2 < |costaVerticalLogPotential (f w)|) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), costaEndVerticalRegion D (f w) := by
  filter_upwards [hr,ho.eventually (eventually_gt_atTop (2 * D.outerRadius)),hh]
    with w hw h h'
  have hp := D.radius_pos
  have hg := D.radius_gap
  refine ⟨hw, ?_, h, h'⟩
  apply norm_pos_iff.mp
  exact lt_of_lt_of_le (lt_trans (by linarith : 0 < 2 * D.outerRadius) h)
    (costaArticleAmbientHorizontalPosition_norm_le (costaEuclideanCover (f w)))

theorem costaEndVerticalRegion_eventually :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), costaEndVerticalRegion D w ∧
      costaEndVerticalRegion D (1 / 2 + w) ∧ costaEndVerticalRegion D (I / 2 + w) := by
  refine Eventually.and (end_region D (f := id) costaRegularParameters_eventually_planar
    tendsto_norm_costaHorizontalPosition_planar ?_) (Eventually.and
      (end_region D (f := fun w => 1 / 2 + w) costaRegularParameters_eventually_half
        tendsto_norm_costaHorizontalPosition_half ?_)
      (end_region D (f := fun w => I / 2 + w) ?_ tendsto_norm_costaHorizontalPosition_I_half ?_))
  · filter_upwards [tendsto_costaVerticalLogPotential_planar.abs.eventually
      (gt_mem_nhds (show |(0 : ℝ)| < 1 / 2 by norm_num))] with w hw using Or.inl hw
  · filter_upwards [tendsto_costaVerticalLogPotential_half.eventually
      (eventually_lt_atBot (-2))] with w hw
    exact Or.inr (lt_of_lt_of_le (by linarith : 2 < -costaVerticalLogPotential (1 / 2 + w))
      (neg_le_abs _))
  · filter_upwards [tendsto_negative_quarter_turn_nhdsNE.eventually
      costaRegularParameters_eventually_half] with w hw
    have he : I / 2 + w = I * (1 / 2 + -I * w) := by
      rw [mul_add, ← mul_assoc I (-I), mul_neg, I_mul_I]
      ring
    rw [he]
    exact (costaRegularParameters_I_mul _).mpr hw
  · filter_upwards [tendsto_costaVerticalLogPotential_I_half.eventually
      (eventually_gt_atTop 2)] with w hw using Or.inr (lt_of_lt_of_le hw (le_abs_self _))


def costaEndNormal (a : ℂ) : ℂ → CostaAmbient :=
  if a = 0 then costaPlanarGaussNormalExtension else costaGaussNormal

def costaEndVerticalFactor (a z : ℂ) : ℝ :=
  ⟪costaVerticalUnitDirection,costaEndNormal a z⟫⁻¹

theorem costaEndVerticalFactor_extension {a : ℂ} (ha : a ∈ ({0, 1 / 2, I / 2} : Set ℂ)) :
    ContDiffAt ℝ ∞ (costaEndVerticalFactor a) a ∧
    costaEndVerticalFactor a a = (if a = 0 then -1 else 1) ∧
    costaEndVerticalFactor a =ᶠ[𝓝[≠] a]
      fun z => ⟪costaVerticalUnitDirection,costaGaussNormal z⟫⁻¹ := by
  have h : ContDiffAt ℝ ∞ (costaEndNormal a) a ∧
      ⟪costaVerticalUnitDirection,costaEndNormal a a⟫ = (if a = 0 then -1 else 1) := by
    rw [real_inner_comm,costaVerticalUnitDirection_inner]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl
    · simp [costaEndNormal,contDiffAt_costaPlanarGaussNormalExtension,
        costaPlanarGaussNormalExtension_zero]
    · norm_num [costaEndNormal,contDiffAt_costaGaussNormal_of_nonlattice half_not_mem_squareLattice,
        costaGaussNormal_half,costaVerticalUnitDirection,
        costaAmbientCoordinates]
    · simp [costaEndNormal,contDiffAt_costaGaussNormal_of_nonlattice I_half_not_mem_squareLattice,
        costaGaussNormal_I_half,costaVerticalUnitDirection,
        costaAmbientCoordinates]
  unfold costaEndVerticalFactor
  refine ⟨(contDiffAt_const.inner ℝ h.1).inv ?_,?_,?_⟩
  · rw [h.2]; split <;> norm_num
  · rw [h.2]; split <;> norm_num
  by_cases h0 : a = 0
  · subst a
    filter_upwards [costaPlanarGaussNormalExtension_germ] with z hz
    simp [costaEndNormal,hz]
  · simp [costaEndNormal,h0]

/-- Only the displacement extends across a pole of the immersion. -/
def costaEndDisplacement (a : ℂ) (p : ℂ × ℝ) : CostaAmbient :=
  (p.2 * costaEndVerticalFactor a p.1) • costaVerticalUnitDirection

include ha in
theorem costaEndDisplacement_smooth_extension {a : ℂ}
    (ha' : a ∈ ({0, 1 / 2, I / 2} : Set ℂ)) :
    (∀ t : ℝ, ContDiffAt ℝ ∞ (costaEndDisplacement a) (a,t)) ∧
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ t : ℝ, |t| < 1 / 6 →
      costaArticleSectionKernel D (a + w,t) - costaEuclideanCover (a + w) =
        costaEndDisplacement a (a + w,t) := by
  obtain ⟨hc,_,he⟩ := costaEndVerticalFactor_extension ha'
  constructor
  · intro t
    unfold costaEndDisplacement
    have hm : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => p.2 * costaEndVerticalFactor a p.1) (a,t) :=
      contDiffAt_snd.mul (hc.comp (f := Prod.fst) (g := costaEndVerticalFactor a) (a,t) contDiffAt_fst)
    exact hm.smul (contDiffAt_const (c := costaVerticalUnitDirection))
  have ht : Tendsto (fun w => a + w) (𝓝[≠] (0 : ℂ)) (𝓝[≠] a) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x := a)).add
        (show Tendsto (fun w : ℂ => w) (𝓝[≠] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simpa using (show w ≠ 0 from hw)
  filter_upwards [ht.eventually he,costaEndVerticalRegion_eventually D] with w hw h
  have hr : costaEndVerticalRegion D (a + w) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha'
    rcases ha' with rfl|rfl|rfl
    · simpa using h.1
    · exact h.2.1
    · exact h.2.2
  intro t ht'
  rw [costaArticleSectionKernel_vertical D ha hr.1 hr.2.1 hr.2.2.1.le (hr.2.2.2.imp_right le_of_lt) ht']
  simp only [costaVerticalSectionKernel,costaEndDisplacement,hw,div_eq_mul_inv,add_sub_cancel_left]

end SteklovLean.Costa
