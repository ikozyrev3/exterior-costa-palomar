module

public import SteklovLean.Costa.ArticleSaddleWeight

@[expose] public section

/-! The actual compact torus with a physical saddle hole, and its full local
weighted Holder target. Ends remain ordinary points of this compact carrier.
No assertion of boundary smoothness or parameter-uniform inverse is made. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set
open scoped Topology NNReal ENNReal

/-- Closed complement of the saddle sublevel; identified below with the
physical definition for every article hole parameter. -/
def costaPhysicalHoleDomain (ε : ℝ) : Set CostaParameterTorus :=
  {q | ε ≤ costaInvariantTorusSaddleScale q}

lemma costaPhysicalHoleDomain_isClosed (ε : ℝ) : IsClosed (costaPhysicalHoleDomain ε) :=
  isClosed_le continuous_const costaInvariantTorusSaddleScale_continuous

lemma costaPhysicalHoleDomain_isCompact (ε : ℝ) : IsCompact (costaPhysicalHoleDomain ε) :=
  (costaPhysicalHoleDomain_isClosed ε).isCompact

abbrev CostaPhysicalHoleCarrier (ε : ℝ) := ↥(costaPhysicalHoleDomain ε)

instance costaPhysicalHoleCarrier_compactSpace (ε : ℝ) : CompactSpace (CostaPhysicalHoleCarrier ε) :=
  isCompact_iff_compactSpace.mp (costaPhysicalHoleDomain_isCompact ε)

lemma costaPhysicalHoleDomain_eq_physical (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : ε < costaArticleScaleRadius hHM) :
    costaPhysicalHoleDomain ε =
      {q | q ∈ costaRegularTorusDomain ∧ costaTorusPositionNorm q < ε}ᶜ := by
  ext q
  have he := costaArticleScaleRadius_sublevel_iff hHM ε
    (by linarith [costaArticleScaleRadius_pos hHM]) q
  exact (not_lt.symm.trans (not_congr he))


lemma costaPhysicalHoleDomain_regular_iff (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : ε < costaArticleScaleRadius hHM) (q : costaRegularTorusOpen) :
    q.val ∈ costaPhysicalHoleDomain ε ↔ ε ≤ ‖costaEuclideanTorusMap q‖ := by
  rw [costaPhysicalHoleDomain_eq_physical hHM ε hε]
  change ¬ (q.val ∈ costaRegularTorusDomain ∧ costaTorusPositionNorm q.val < ε) ↔ _
  constructor
  · intro h
    exact le_of_not_gt (fun hn => h ⟨q.property, hn⟩)
  · intro h hn
    exact (not_lt.mpr h) hn.2

lemma costaPhysicalHoleDomain_contains_ends (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : ε < costaArticleScaleRadius hHM) (q : CostaParameterTorus)
    (hq : q ∉ costaRegularTorusDomain) : q ∈ costaPhysicalHoleDomain ε := by
  rw [costaPhysicalHoleDomain_eq_physical hHM ε hε]
  exact fun h => hq h.1

lemma costaPhysicalHoleDomain_saddle_not_mem (ε : ℝ) (hε : 0 < ε) :
    costaTorusProjection omega ∉ costaPhysicalHoleDomain ε := by
  change ¬ ε ≤ costaInvariantTorusSaddleScale _
  rw [costaInvariantTorusSaddleScale_saddle]
  exact not_le.mpr hε

lemma costaPhysicalHoleDomain_invariant (ε : ℝ) (e : costaArticleSymmetryGroup)
    (q : CostaParameterTorus) :
    costaArticleFullTorusAction e q ∈ costaPhysicalHoleDomain ε ↔ q ∈ costaPhysicalHoleDomain ε := by
  change ε ≤ costaInvariantTorusSaddleScale _ ↔ ε ≤ costaInvariantTorusSaddleScale _
  rw [costaInvariantTorusSaddleScale_invariant]

def costaPhysicalHoleWeight (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) :
    C(CostaPhysicalHoleCarrier ε, ℝ) :=
  ⟨fun q => costaArticleSaddleWeight hHM q.val,
    (costaArticleSaddleWeight_continuous hHM).comp continuous_subtype_val⟩

lemma costaPhysicalHoleWeight_pos (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (q : CostaPhysicalHoleCarrier ε) :
    0 < costaPhysicalHoleWeight hHM ε q := by
  apply costaArticleSaddleWeight_pos
  intro he
  exact costaPhysicalHoleDomain_saddle_not_mem ε hε (he ▸ q.property)

lemma costaPhysicalHoleWeight_lower_bound (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : ε < costaArticleScaleRadius hHM) (q : CostaPhysicalHoleCarrier ε) :
    ε ≤ costaPhysicalHoleWeight hHM ε q := by
  have hb := costaScaleProfile_bounds (costaArticleScaleRadius hHM)
    (costaArticleScaleRadius_pos hHM) _ (costaInvariantTorusSaddleScale_bounds q.val).1
  exact (le_min q.property (by linarith [costaArticleScaleRadius_pos hHM])).trans hb.1

lemma costaPhysicalHoleWeight_upper_bound (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (q : CostaPhysicalHoleCarrier ε) :
    costaPhysicalHoleWeight hHM ε q ≤ 3 * costaArticleScaleRadius hHM :=
  (costaArticleSaddleWeight_bounds hHM q.val).2

/-- Full local weighted Holder target with the actual quotient flat metric,
actual article weight, and balls of radius weight/(8*pi) in Omega_epsilon. -/
abbrev CostaPhysicalHoleHolderTarget (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (α : ℝ≥0) :=
  ScaledLocalHolderSpace (F := ℝ) α (costaPhysicalHoleWeight hHM ε)

instance costaPhysicalHoleHolderTarget_complete (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (α : ℝ≥0) : CompleteSpace (CostaPhysicalHoleHolderTarget hHM ε α) := inferInstance

def costaPhysicalHoleHolderTargetToContinuous (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    CostaPhysicalHoleHolderTarget hHM ε α →L[ℝ] C(CostaPhysicalHoleCarrier ε, ℝ) :=
  scaledLocalHolderToContinuous α _ (costaPhysicalHoleWeight_pos hHM ε hε)

lemma costaPhysicalHoleHolderTargetToContinuous_injective
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    Function.Injective (costaPhysicalHoleHolderTargetToContinuous hHM ε hε α) :=
  scaledLocalHolderToContinuous_injective α _ (costaPhysicalHoleWeight_pos hHM ε hε)

lemma costaPhysicalHoleHolderTargetToContinuous_range
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    Set.range (costaPhysicalHoleHolderTargetToContinuous hHM ε hε α) =
      {f : C(CostaPhysicalHoleCarrier ε, ℝ) | LocalWeightedHolderMember α
        (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
        (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi)) f} :=
  scaledLocalHolderToContinuous_range α _ (costaPhysicalHoleWeight_pos hHM ε hε)


lemma costaPhysicalHoleHolderTarget_norm_iff (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) (u : CostaPhysicalHoleHolderTarget hHM ε α)
    (K : ℝ) (hK : 0 ≤ K) :
    ‖u‖ ≤ K ↔
      (∀ q, costaPhysicalHoleWeight hHM ε q *
        ‖costaPhysicalHoleHolderTargetToContinuous hHM ε hε α u q‖ ≤ K) ∧
      (∀ p : LocalWeightedHolderPairs (CostaPhysicalHoleCarrier ε)
          (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi)),
        ‖localWeightedHolderDifference α
          (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
          (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))
          (costaPhysicalHoleHolderTargetToContinuous hHM ε hε α u) p‖ ≤ K) :=
  scaledLocalHolderSpace_norm_iff α _ (costaPhysicalHoleWeight_pos hHM ε hε) u K hK


/-- The article sum of the two supremum terms, equivalent to the graph max
norm with the explicit factor two. -/
def costaPhysicalHoleHolderTargetSumSize (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (α : ℝ≥0) (u : CostaPhysicalHoleHolderTarget hHM ε α) : ℝ :=
  localWeightedHolderSumSize α (costaPhysicalHoleWeight hHM ε)
    (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
    (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi)) u

lemma costaPhysicalHoleHolderTargetSumSize_comparison
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (α : ℝ≥0)
    (u : CostaPhysicalHoleHolderTarget hHM ε α) :
    ‖u‖ ≤ costaPhysicalHoleHolderTargetSumSize hHM ε α u ∧
      costaPhysicalHoleHolderTargetSumSize hHM ε α u ≤ 2 * ‖u‖ :=
  localWeightedHolderSumSize_comparison α _ _ _ u


/-- Only containment is asserted: equality and smooth boundary structure
are proved in other files. -/
lemma costaPhysicalHoleDomain_frontier_subset_sphere
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hε : ε < costaArticleScaleRadius hHM) :
    frontier (costaPhysicalHoleDomain ε) ⊆
      {q | q ∈ costaRegularTorusDomain ∧ costaTorusPositionNorm q = ε} := by
  intro q hq
  have he : ε = costaInvariantTorusSaddleScale q :=
    frontier_le_subset_eq continuous_const costaInvariantTorusSaddleScale_continuous hq
  have hs := costaArticleScaleRadius_weight hHM q (by
    rw [← he]
    linarith [costaArticleScaleRadius_pos hHM])
  exact ⟨hs.2.1, hs.2.2.symm.trans he.symm⟩

lemma costaPhysicalHoleWeight_on_frontier
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hε : ε < costaArticleScaleRadius hHM) (q : CostaPhysicalHoleCarrier ε)
    (hq : q.val ∈ frontier (costaPhysicalHoleDomain ε)) :
    costaPhysicalHoleWeight hHM ε q = ε := by
  have hs := costaPhysicalHoleDomain_frontier_subset_sphere hHM ε hε hq
  have hu : q.val ∈ costaArticlePhysicalU2 hHM :=
    ⟨hs.1, by rw [hs.2]; linarith [costaArticleScaleRadius_pos hHM]⟩
  exact (costaArticleSaddleWeight_eq_position_on_U2 hHM q.val hu).trans hs.2

end SteklovLean.Costa
