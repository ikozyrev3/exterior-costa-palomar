module

public import SteklovLean.Costa.ArticleMixedLoadTests

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped NNReal RealInnerProductSpace
set_option maxHeartbeats 3000000

theorem costaArticle_source_character_iff
    (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H s hs α) :
    costaArticlePhysicalHoleEnergyCompletionEmbedding H s hs ha hn α ⟨u⟩ ∈
      costaArticleCharacterEnergySubmodule H s hs ha hn α ↔
      u ∈ costaPhysicalHoleArticleWeightedSource H s hs α := by
  refine ⟨?_,fun h => costaArticle_signed_source_mem_energy H s hs ha hn α ⟨u,h⟩⟩
  intro h
  have hv := costaArticlePhysicalHoleCompletedValueL2_character H s hs ha hn α _ h
  rw [costaArticlePhysicalHoleCompletedValueL2_apply,costaPhysicalHoleL2Character_mem_iff] at hv
  let μ := costaPhysicalHoleFlatAreaMeasure s
  let : IsFiniteMeasure μ := costaPhysicalHoleFlatAreaMeasure_isFinite s
  let : Measure.IsOpenPosMeasure μ := costaArticle_area_open_pos H s hs hn
  have hi : Function.Injective (costaPhysicalHoleValueL2 s) :=
    ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μ
  apply (costaPhysicalHoleArticleWeightedSource_mem H s hs α u).mpr
  intro e q
  specialize hv e
  rw [costaPhysicalHoleSignedL2Pullback_value] at hv
  let f := costaPhysicalHoleWeightedSourceValue H s hs α u
  have he : costaArticleCharacter e * f (costaPhysicalHoleAction s e q) = f q :=
    DFunLike.congr_fun (hi hv) q
  change f (costaPhysicalHoleAction s e q) = costaArticleCharacter e * f q
  rw [← he,← mul_assoc]
  rcases costaArticleCharacter_sign e with h' | h' <;> simp [h']

/-- Once a completed signed solution has any weighted representative, the
representative has the prescribed symmetry and solves both equations. -/
theorem costaArticle_signed_representative (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
        (α : ℝ≥0), α ≤ 1 → ∀ (m : ℝ) (hm : 0 < m)
        (hf : ∀ q : CostaPhysicalHoleBoundary s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular H s ha q)))
        (f : C(CostaPhysicalHoleCarrier s,ℝ)) (g : C(CostaPhysicalHoleBoundary s,ℝ))
        (U : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α),
      let V := costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α
      U ∈ costaArticleCharacterEnergySubmodule H s hs ha hn α →
      (∀ v, inner ℝ U v - (costaCompactifiedPotentialSup + 1) * inner ℝ (V U) (V v) =
        (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α (-f) g).fromCompletion v) →
      ∀ u : CostaPhysicalHoleWeightedSource H s hs α,
        costaArticlePhysicalHoleEnergyCompletionEmbedding H s hs ha hn α ⟨u⟩ = U →
        u ∈ costaPhysicalHoleArticleWeightedSource H s hs α ∧
        costaWeightedHoleJacobiContinuousOperator H s hs α u = f ∧
        costaWeightedSourceBoundaryRobinContinuousOperator H s hs hn α u = g := by
  let K := costaArticle_classical_iff_weak H
  refine ⟨K.choose,K.choose_spec.1,?_⟩
  intro s hs hd ha hn α hl m hm hf f g U V hU he u hu
  subst U
  exact ⟨(costaArticle_source_character_iff H s hs ha hn α u).mp hU,
    (K.choose_spec.2 s hs hd ha hn α hl m hm hf u f g).mpr he⟩

end SteklovLean.Costa
