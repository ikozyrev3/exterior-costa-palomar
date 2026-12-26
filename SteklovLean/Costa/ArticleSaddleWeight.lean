module

public import SteklovLean.Costa.PhysicalSaddleLocalization

@[expose] public section

/-! The article weight at a globally admissible geometric radius. This is a
construction from the actual position germ and the explicit background Costa
embedding theorem, not a structure assuming the requested weight properties. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Manifold
open scoped Topology ContDiff Manifold

lemma costaArticleScaleRadius_exists (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ costaSaddleScaleRho ∧
      (∀ q : costaRegularTorusOpen, ‖costaEuclideanTorusMap q‖ ≤ 6 * ρ →
        q.val ∈ costaInvariantSaddleScaleRegion ∧
          costaInvariantTorusSaddleScale q.val = ‖costaEuclideanTorusMap q‖) ∧
      (∀ q : CostaParameterTorus, costaInvariantTorusSaddleScale q ≤ 6 * ρ →
        q ∈ costaInvariantSaddleScaleRegion ∧ q ∈ costaRegularTorusDomain ∧
          costaInvariantTorusSaddleScale q = costaTorusPositionNorm q) :=
  costa_exists_globally_admissible_saddle_radius hHM
    (costaInvariantSaddleScaleRegion_isOpen.mem_nhds costaInvariantSaddleScaleRegion_saddle)

def costaArticleScaleRadius (hHM : HoffmanMeeks1985CostaEmbeddedness) : ℝ :=
  (costaArticleScaleRadius_exists hHM).choose

lemma costaArticleScaleRadius_pos (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    0 < costaArticleScaleRadius hHM := (costaArticleScaleRadius_exists hHM).choose_spec.1

lemma costaArticleScaleRadius_le (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    costaArticleScaleRadius hHM ≤ costaSaddleScaleRho :=
  (costaArticleScaleRadius_exists hHM).choose_spec.2.1

lemma costaArticleScaleRadius_physical (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (q : costaRegularTorusOpen) (hq : ‖costaEuclideanTorusMap q‖ ≤ 6 * costaArticleScaleRadius hHM) :
    q.val ∈ costaInvariantSaddleScaleRegion ∧
      costaInvariantTorusSaddleScale q.val = ‖costaEuclideanTorusMap q‖ :=
  (costaArticleScaleRadius_exists hHM).choose_spec.2.2.1 q hq

lemma costaArticleScaleRadius_weight (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (q : CostaParameterTorus) (hq : costaInvariantTorusSaddleScale q ≤ 6 * costaArticleScaleRadius hHM) :
    q ∈ costaInvariantSaddleScaleRegion ∧ q ∈ costaRegularTorusDomain ∧
      costaInvariantTorusSaddleScale q = costaTorusPositionNorm q :=
  (costaArticleScaleRadius_exists hHM).choose_spec.2.2.2 q hq

def costaArticleSaddleWeight (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (q : CostaParameterTorus) : ℝ :=
  costaScaleProfile (costaArticleScaleRadius hHM) (costaArticleScaleRadius_pos hHM)
    (costaInvariantTorusSaddleScale q)


/-- The entire physical sublevel on the actual regular torus. -/
def costaArticlePhysicalU2 (hHM : HoffmanMeeks1985CostaEmbeddedness) : Set CostaParameterTorus :=
  {q | q ∈ costaRegularTorusDomain ∧ costaTorusPositionNorm q < 2 * costaArticleScaleRadius hHM}

/-- Every threshold through six radii has the exact physical carrier. -/
lemma costaArticleScaleRadius_sublevel_iff (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (t : ℝ) (ht : t ≤ 6 * costaArticleScaleRadius hHM) (q : CostaParameterTorus) :
    costaInvariantTorusSaddleScale q < t ↔
      q ∈ costaRegularTorusDomain ∧ costaTorusPositionNorm q < t := by
  constructor
  · intro hq
    have hs := costaArticleScaleRadius_weight hHM q (hq.le.trans ht)
    exact ⟨hs.2.1, hs.2.2 ▸ hq⟩
  · rintro ⟨hreg, hq⟩
    have hs := costaArticleScaleRadius_physical hHM ⟨q, hreg⟩ (by
      change costaTorusPositionNorm q ≤ _
      exact hq.le.trans ht)
    have he : costaInvariantTorusSaddleScale q = costaTorusPositionNorm q := hs.2
    rw [he]
    exact hq


lemma costaArticlePhysicalU2_eq_sublevel (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    costaArticlePhysicalU2 hHM =
      {q | costaInvariantTorusSaddleScale q < 2 * costaArticleScaleRadius hHM} := by
  ext q
  exact (costaArticleScaleRadius_sublevel_iff hHM _
    (by linarith [costaArticleScaleRadius_pos hHM]) q).symm

lemma costaArticlePhysicalU2_isOpen (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    IsOpen (costaArticlePhysicalU2 hHM) := by
  rw [costaArticlePhysicalU2_eq_sublevel]
  exact isOpen_lt costaInvariantTorusSaddleScale_continuous continuous_const

lemma costaArticleSaddleWeight_continuous (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    Continuous (costaArticleSaddleWeight hHM) :=
  (costaScaleProfile_contDiff _ _).continuous.comp costaInvariantTorusSaddleScale_continuous

lemma costaArticleSaddleWeight_contMDiffAt (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (q : CostaParameterTorus) (hq : q ≠ costaTorusProjection omega) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (costaArticleSaddleWeight hHM) q :=
  (costaScaleProfile_contDiff _ _).contDiffAt.comp_contMDiffAt
    (costaInvariantTorusSaddleScale_contMDiffAt q hq)

lemma costaArticleSaddleWeight_invariant (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (e : costaArticleSymmetryGroup) (q : CostaParameterTorus) :
    costaArticleSaddleWeight hHM (costaArticleFullTorusAction e q) = costaArticleSaddleWeight hHM q := by
  unfold costaArticleSaddleWeight
  rw [costaInvariantTorusSaddleScale_invariant]

lemma costaArticleSaddleWeight_saddle (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    costaArticleSaddleWeight hHM (costaTorusProjection omega) = 0 := by
  unfold costaArticleSaddleWeight
  rw [costaInvariantTorusSaddleScale_saddle]
  exact costaScaleProfile_eq_self _ _ 0 le_rfl (by positivity [costaArticleScaleRadius_pos hHM])

lemma costaArticleSaddleWeight_pos (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (q : CostaParameterTorus) (hq : q ≠ costaTorusProjection omega) :
    0 < costaArticleSaddleWeight hHM q :=
  costaScaleProfile_pos _ _ _ (costaInvariantTorusSaddleScale_pos q hq)

lemma costaArticleSaddleWeight_zero_iff (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (q : CostaParameterTorus) :
    costaArticleSaddleWeight hHM q = 0 ↔ q = costaTorusProjection omega := by
  constructor
  · intro hz
    by_contra hn
    exact (costaArticleSaddleWeight_pos hHM q hn).ne' hz
  · rintro rfl
    exact costaArticleSaddleWeight_saddle hHM

lemma costaArticleSaddleWeight_bounds (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (q : CostaParameterTorus) :
    0 ≤ costaArticleSaddleWeight hHM q ∧
      costaArticleSaddleWeight hHM q ≤ 3 * costaArticleScaleRadius hHM := by
  have hb := costaScaleProfile_bounds (costaArticleScaleRadius hHM)
    (costaArticleScaleRadius_pos hHM) _ (costaInvariantTorusSaddleScale_bounds q).1
  exact ⟨(le_min (costaInvariantTorusSaddleScale_bounds q).1 (by positivity [costaArticleScaleRadius_pos hHM])).trans hb.1, hb.2⟩

lemma costaArticleSaddleWeight_le_one (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (q : CostaParameterTorus) : costaArticleSaddleWeight hHM q ≤ 1 := by
  have hw := (costaArticleSaddleWeight_bounds hHM q).2
  have hscale := costaArticleScaleRadius_le hHM
  have hrho := costaSaddleScaleRho_le_one_forty_eighth
  calc
    costaArticleSaddleWeight hHM q ≤ 3 * costaArticleScaleRadius hHM := hw
    _ ≤ 3 * costaSaddleScaleRho :=
      mul_le_mul_of_nonneg_left hscale (by norm_num)
    _ ≤ 3 * (1 / 48) := mul_le_mul_of_nonneg_left hrho (by norm_num)
    _ ≤ 1 := by norm_num


lemma costaArticleSaddleWeight_eq_position_on_U2 (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (q : CostaParameterTorus) (hq : q ∈ costaArticlePhysicalU2 hHM) :
    costaArticleSaddleWeight hHM q = costaTorusPositionNorm q := by
  have hs := costaArticleScaleRadius_physical hHM ⟨q, hq.1⟩ (by
    change costaTorusPositionNorm q ≤ _
    linarith [hq.2, costaArticleScaleRadius_pos hHM])
  have he : costaInvariantTorusSaddleScale q = costaTorusPositionNorm q := hs.2
  unfold costaArticleSaddleWeight
  rw [he]
  exact costaScaleProfile_eq_self _ _ _ (norm_nonneg _) hq.2.le


/-- The exact article cutoff weight is controlled by the displacement scale
`min(|x|,1)`: it equals `|x|` on `U₂`; outside `U₂`, the transition region
and the global weight bound give the same estimate up to a factor of two. -/
lemma costaArticleSaddleWeight_le_two_mul_min_position_norm_one
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (q : costaRegularTorusOpen) :
    costaArticleSaddleWeight hHM q.val ≤
      2 * min (costaTorusPositionNorm q.val) 1 := by
  by_cases hU2 : q.val ∈ costaArticlePhysicalU2 hHM
  · have hweight := costaArticleSaddleWeight_eq_position_on_U2 hHM q.val hU2
    have hpos : costaTorusPositionNorm q.val < 2 * costaArticleScaleRadius hHM := hU2.2
    have hrad : 2 * costaArticleScaleRadius hHM ≤ 1 := by
      have hs := costaArticleScaleRadius_le hHM
      have hr := costaSaddleScaleRho_le_one_forty_eighth
      nlinarith
    rw [hweight, min_eq_left (hpos.le.trans hrad)]
    have hnn : 0 ≤ costaTorusPositionNorm q.val := by
      dsimp [costaTorusPositionNorm]
      exact norm_nonneg _
    nlinarith
  · have hpos : 2 * costaArticleScaleRadius hHM ≤ costaTorusPositionNorm q.val := by
      apply le_of_not_gt
      intro hlt
      exact hU2 ⟨q.property, hlt⟩
    have hweight := costaArticleSaddleWeight_le_one hHM q.val
    have hweight' := (costaArticleSaddleWeight_bounds hHM q.val).2
    have hscalePos := costaArticleScaleRadius_pos hHM
    by_cases hsmall : costaTorusPositionNorm q.val ≤ 1
    · rw [min_eq_left hsmall]
      nlinarith [hpos, hweight', hscalePos]
    · have hone : 1 ≤ costaTorusPositionNorm q.val := le_of_not_ge hsmall
      rw [min_eq_right hone]
      nlinarith [hweight]


lemma costaArticlePhysicalU2_saddle (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    costaTorusProjection omega ∈ costaArticlePhysicalU2 hHM := by
  rw [costaArticlePhysicalU2_eq_sublevel]
  change costaInvariantTorusSaddleScale _ < _
  rw [costaInvariantTorusSaddleScale_saddle]
  positivity [costaArticleScaleRadius_pos hHM]

lemma costaArticlePhysicalU2_invariant (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (e : costaArticleSymmetryGroup) (q : CostaParameterTorus) :
    costaArticleFullTorusAction e q ∈ costaArticlePhysicalU2 hHM ↔ q ∈ costaArticlePhysicalU2 hHM := by
  rw [costaArticlePhysicalU2_eq_sublevel]
  change costaInvariantTorusSaddleScale _ < _ ↔ costaInvariantTorusSaddleScale _ < _
  rw [costaInvariantTorusSaddleScale_invariant]

lemma costaArticleSaddleWeight_eq_position_germ (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    costaArticleSaddleWeight hHM =ᶠ[𝓝 (costaTorusProjection omega)] costaTorusPositionNorm := by
  filter_upwards [(costaArticlePhysicalU2_isOpen hHM).mem_nhds
    (costaArticlePhysicalU2_saddle hHM)] with q hq
  exact costaArticleSaddleWeight_eq_position_on_U2 hHM q hq

lemma costaArticleSaddleWeight_bounds_outside_U2 (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (q : CostaParameterTorus) (hq : q ∉ costaArticlePhysicalU2 hHM) :
    2 * costaArticleScaleRadius hHM ≤ costaArticleSaddleWeight hHM q ∧
      costaArticleSaddleWeight hHM q ≤ 3 * costaArticleScaleRadius hHM := by
  apply costaScaleProfile_transition_bounds
  rw [costaArticlePhysicalU2_eq_sublevel] at hq
  exact le_of_not_gt hq

def costaArticleSaddleWeightCMap (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    C(CostaParameterTorus, ℝ) :=
  ⟨costaArticleSaddleWeight hHM, costaArticleSaddleWeight_continuous hHM⟩

end SteklovLean.Costa
