module

public import SteklovLean.Costa.ArticleEnergyMassSymmetry

@[expose] public section

/-! Invariance of the completed correction under the actual energy action. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace SteklovLean.Costa
open MeasureTheory
open scoped NNReal

/-- A surjective isometry preserving the mass pairing commutes with its
Riesz operator. -/
theorem commute_of_surjective_inner_invariant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P T : E →L[ℝ] E) (hp : Function.Surjective P)
    (hi : ∀ x y, inner ℝ (P x) (P y) = inner ℝ x y)
    (ht : ∀ x y, inner ℝ (T (P x)) (P y) = inner ℝ (T x) y) (x : E) :
    T (P x) = P (T x) := by
  apply ext_inner_right ℝ
  intro z
  obtain ⟨y, rfl⟩ := hp z
  rw [ht, hi]

theorem costaArticlePhysicalHoleEnergyPullback_surjective
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup)
    (he : MeasurePreserving (costaPhysicalBoundaryAction ε e)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha))
    (hi : MeasurePreserving (costaPhysicalBoundaryAction ε e⁻¹)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)) :
    Function.Surjective (costaArticlePhysicalHoleEnergyPullback hHM ε hε ha hn α e he
      (costaPhysicalBoundaryAction_measurableEmbedding ε e)) := by
  let E := costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α
  let P := costaArticlePhysicalHoleEnergyPullback hHM ε hε ha hn α e he
    (costaPhysicalBoundaryAction_measurableEmbedding ε e)
  let Q := costaArticlePhysicalHoleEnergyPullback hHM ε hε ha hn α e⁻¹ hi
    (costaPhysicalBoundaryAction_measurableEmbedding ε e⁻¹)
  have hd : DenseRange E := costaArticlePhysicalHoleEnergySourceToCompletion_denseRange
    hHM ε hε ha hn α
  have hpq (x) : P (Q x) = x := by
    refine hd.induction_on x ?_ ?_
    · exact isClosed_eq (P.continuous.comp Q.continuous) continuous_id
    · intro a
      change costaArticlePhysicalHoleEnergyPullback hHM ε hε ha hn α e he _
        (costaArticlePhysicalHoleEnergyPullback hHM ε hε ha hn α e⁻¹ hi _ (E a)) = E a
      have h₁ := costaArticlePhysicalHoleEnergyPullback_apply hHM ε hε ha hn α e he
        (costaPhysicalBoundaryAction_measurableEmbedding ε e)
        (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e⁻¹ a)
      have h₂ := costaArticlePhysicalHoleEnergyPullback_apply hHM ε hε ha hn α e⁻¹ hi
        (costaPhysicalBoundaryAction_measurableEmbedding ε e⁻¹) a
      calc
        _ = P (E (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e⁻¹ a)) :=
          congrArg P h₂
        _ = E (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e
              (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e⁻¹ a)) := h₁
        _ = E a := congrArg E
          ((costaPhysicalHoleWeightedSourcePullback_mul hHM ε hε α e e⁻¹ a).trans
            ((congrArg (fun f => costaPhysicalHoleWeightedSourcePullback hHM ε hε α f a)
              (inv_mul_cancel e)).trans (costaPhysicalHoleWeightedSourcePullback_one hHM ε hε α a)))

  exact fun x => ⟨Q x, hpq x⟩

theorem costaArticlePhysicalHoleCompletedMassCorrection_commute
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup)
    (he : MeasurePreserving (costaPhysicalBoundaryAction ε e)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha))
    (hi : MeasurePreserving (costaPhysicalBoundaryAction ε e⁻¹)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha))
    (u : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) :
    costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε ha hn α
      (costaArticlePhysicalHoleEnergyPullback hHM ε hε ha hn α e he
        (costaPhysicalBoundaryAction_measurableEmbedding ε e) u) =
    costaArticlePhysicalHoleEnergyPullback hHM ε hε ha hn α e he
      (costaPhysicalBoundaryAction_measurableEmbedding ε e)
        (costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε ha hn α u) := by
  apply commute_of_surjective_inner_invariant
  · exact costaArticlePhysicalHoleEnergyPullback_surjective hHM ε hε ha hn α e he hi
  · exact costaArticlePhysicalHoleEnergyPullback_inner hHM ε hε ha hn α e he
  · exact costaArticlePhysicalHoleEnergyPullback_mass hHM ε hε ha hn α e he

end SteklovLean.Costa
