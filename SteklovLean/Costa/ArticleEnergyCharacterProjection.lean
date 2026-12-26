module

public import SteklovLean.Costa.ArticleActualCharacterAverage
public import SteklovLean.Costa.ArticleBoundaryMeasureSymmetry
public import SteklovLean.Costa.ArticleCharacterEnergySpace
public import SteklovLean.Costa.ArticleEnergyCorrectionSymmetry

@[expose] public section

/-! Passage of the actual character average to the energy closure. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace SteklovLean.Costa
open MeasureTheory
open scoped NNReal BigOperators


/-- The signed energy action intertwines the dense source action. -/
theorem costaArticleEnergyPullback_signed_source
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup)
    (he : MeasurePreserving (costaPhysicalBoundaryAction ε e⁻¹)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha))
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticleCharacter e • costaArticlePhysicalHoleEnergyPullback hHM ε hε ha hn α e⁻¹ he
      (costaPhysicalBoundaryAction_measurableEmbedding ε e⁻¹)
      (costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α u) =
    costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α
      (costaArticleWeightedSignedRepresentation hHM ε hε α e u) := by
  have h := costaArticlePhysicalHoleEnergyPullback_apply hHM ε hε ha hn α e⁻¹ he
    (costaPhysicalBoundaryAction_measurableEmbedding ε e⁻¹) u
  have hs := costaArticleWeightedSignedAction_apply hHM ε hε α e u
  exact (congrArg (fun x => costaArticleCharacter e • x) h).trans
    ((map_smul (costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α)
      (costaArticleCharacter e) _).symm.trans
        (congrArg (costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α) hs.symm))

/-- Signed pullbacks on the completed energy space. -/
noncomputable def costaArticleEnergySignedPullback
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (h : ∀ e : costaArticleSymmetryGroup,
      MeasurePreserving (costaPhysicalBoundaryAction ε e)
        (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
        (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha))
    (e : costaArticleSymmetryGroup) :
    costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α →L[ℝ]
      costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α :=
  costaArticleCharacter e • costaArticlePhysicalHoleEnergyPullback hHM ε hε ha hn α e⁻¹
    (h e⁻¹) (costaPhysicalBoundaryAction_measurableEmbedding ε e⁻¹)

theorem costaArticleEnergySignedPullback_intertwines
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (h : ∀ e : costaArticleSymmetryGroup,
      MeasurePreserving (costaPhysicalBoundaryAction ε e)
        (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
        (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha))
    (e : costaArticleSymmetryGroup) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticleEnergySignedPullback hHM ε hε ha hn α h e
      (costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α u) =
    costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α
      (costaArticleWeightedSignedRepresentation hHM ε hε α e u) :=
  costaArticleEnergyPullback_signed_source hHM ε hε ha hn α e (h e⁻¹) u

/-- The completed character average. -/
noncomputable def costaArticleEnergyAverage
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (h : ∀ e : costaArticleSymmetryGroup,
      MeasurePreserving (costaPhysicalBoundaryAction ε e)
        (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
        (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)) :
    costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α →L[ℝ]
      costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α :=
  (Fintype.card costaArticleSymmetryGroup : ℝ)⁻¹ •
    ∑ e, costaArticleEnergySignedPullback hHM ε hε ha hn α h e

theorem costaArticleEnergyAverage_intertwines
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (h : ∀ e : costaArticleSymmetryGroup,
      MeasurePreserving (costaPhysicalBoundaryAction ε e)
        (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
        (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha))
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticleEnergyAverage hHM ε hε ha hn α h
      (costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α u) =
    costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α
      (costaArticleWeightedSourceAverage hHM ε hε α u) := by
  simp only [costaArticleEnergyAverage, costaArticleWeightedSourceAverage,
    finiteRepresentationAverage, smul_apply,
    sum_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum, costaArticleEnergySignedPullback_intertwines]

theorem costaArticleEnergyAverage_mem
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (h : ∀ e : costaArticleSymmetryGroup,
      MeasurePreserving (costaPhysicalBoundaryAction ε e)
        (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
        (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha))
    (u : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) :
    costaArticleEnergyAverage hHM ε hε ha hn α h u ∈
      costaArticleCharacterEnergySubmodule hHM ε hε ha hn α := by
  let E := costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α
  let P := costaArticleEnergyAverage hHM ε hε ha hn α h
  let S := costaArticleCharacterEnergySubmodule hHM ε hε ha hn α
  have hd : DenseRange E := costaArticlePhysicalHoleEnergySourceToCompletion_denseRange
    hHM ε hε ha hn α
  change P u ∈ S
  refine hd.induction_on u ?_ ?_
  · exact (costaArticleCharacterEnergySubmodule_closed hHM ε hε ha hn α).preimage P.continuous
  · intro v
    change costaArticleEnergyAverage hHM ε hε ha hn α h
      (costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α v) ∈ S
    rw [costaArticleEnergyAverage_intertwines]
    change _ ∈ costaArticleCharacterEnergySubmodule hHM ε hε ha hn α
    apply subset_closure
    exact ⟨⟨_, costaArticleWeightedSourceAverage_reading hHM ε hε hn α v⟩, rfl⟩

theorem costaArticleEnergyAverage_fixed
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (h : ∀ e : costaArticleSymmetryGroup,
      MeasurePreserving (costaPhysicalBoundaryAction ε e)
        (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
        (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha))
    (u : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α)
    (hu : u ∈ costaArticleCharacterEnergySubmodule hHM ε hε ha hn α) :
    costaArticleEnergyAverage hHM ε hε ha hn α h u = u := by
  have hc : IsClosed {x | costaArticleEnergyAverage hHM ε hε ha hn α h x = x} :=
    isClosed_eq (costaArticleEnergyAverage hHM ε hε ha hn α h).continuous continuous_id
  have hs : costaArticleCharacterEnergyRange hHM ε hε ha hn α ⊆
      {x | costaArticleEnergyAverage hHM ε hε ha hn α h x = x} := by
    rintro _ ⟨v, rfl⟩
    change costaArticleEnergyAverage hHM ε hε ha hn α h
      (costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α v.val) = _
    exact (costaArticleEnergyAverage_intertwines hHM ε hε ha hn α h v.val).trans
      (congrArg (costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α)
        (costaArticleWeightedSourceAverage_eq_of_mem hHM ε hε hn α v.val v.property))
  apply closure_minimal hs hc
  rw [← costaArticleCharacterEnergySubmodule_coe]
  exact hu

theorem costaArticleEnergyAverage_commute
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (h : ∀ e : costaArticleSymmetryGroup,
      MeasurePreserving (costaPhysicalBoundaryAction ε e)
        (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
        (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha))
    (u : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) :
    costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε ha hn α
      (costaArticleEnergyAverage hHM ε hε ha hn α h u) =
    costaArticleEnergyAverage hHM ε hε ha hn α h
      (costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε ha hn α u) := by
  simp only [costaArticleEnergyAverage, smul_apply, sum_apply, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  unfold costaArticleEnergySignedPullback
  simp only [smul_apply, map_smul]
  exact congrArg (fun v => costaArticleCharacter e • v)
    (costaArticlePhysicalHoleCompletedMassCorrection_commute
      hHM ε hε ha hn α e⁻¹ (h e⁻¹) (by simpa using h (e⁻¹)⁻¹) u)

theorem costaArticleCompletedMassCorrection_character_mapsTo
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (h : ∀ e : costaArticleSymmetryGroup,
      MeasurePreserving (costaPhysicalBoundaryAction ε e)
        (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
        (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha))
    (u : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α)
    (hu : u ∈ costaArticleCharacterEnergySubmodule hHM ε hε ha hn α) :
    costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε ha hn α u ∈
      costaArticleCharacterEnergySubmodule hHM ε hε ha hn α := by
  have hf := costaArticleEnergyAverage_fixed hHM ε hε ha hn α h u hu
  have hm := costaArticleEnergyAverage_mem hHM ε hε ha hn α h
    (costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε ha hn α u)
  rw [← costaArticleEnergyAverage_commute, hf] at hm
  exact hm

/-- The small-hole boundary theorem supplies the hypotheses for the
completed character projection. -/
theorem costaArticleEnergyCharacter_small
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε : ℝ) (hε : 0 < ε) (_ : ε < ε₀)
      (ha : ε < costaBoundaryAtlasRadius hHM)
      (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
      (u : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α),
      u ∈ costaArticleCharacterEnergySubmodule hHM ε hε ha hn α →
      costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε ha hn α u ∈
        costaArticleCharacterEnergySubmodule hHM ε hε ha hn α := by
  obtain ⟨ε₀, h₀, hp⟩ := costaPhysicalBoundaryAction_measurePreserving_small hHM
  refine ⟨ε₀, h₀, ?_⟩
  intro ε hε hs ha hn α u hu
  exact costaArticleCompletedMassCorrection_character_mapsTo hHM ε hε ha hn α
    (hp ε hε hs ha) u hu

end SteklovLean.Costa
