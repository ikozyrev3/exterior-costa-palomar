module

public import SteklovLean.Costa.ArticleWeakAlternative
public import SteklovLean.Costa.MeridianFlowEquivariance

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped NNReal RealInnerProductSpace
set_option maxHeartbeats 2000000

variable (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
    (α : ℝ≥0) (m : ℝ) (hm : 0 < m)
    (hf : ∀ q : CostaPhysicalHoleBoundary s, m ≤ Real.exp (costaConformalLogFactor
      (costaPhysicalBoundaryToRegular H s ha q)))
    (f : C(CostaPhysicalHoleCarrier s, ℝ)) (g : C(CostaPhysicalHoleBoundary s, ℝ))
    (hV : ∀ e q, f (costaPhysicalHoleAction s e q) = costaArticleCharacter e * f q)
    (hB : ∀ e q, g (costaPhysicalBoundaryAction s e q) = costaArticleCharacter e * g q)
    (hp : ∀ e, MeasurePreserving (costaPhysicalBoundaryAction s e)
      (costaPhysicalHoleBoundaryRiemannianMeasure H s hs ha)
      (costaPhysicalHoleBoundaryRiemannianMeasure H s hs ha))

include hV hB in
theorem costaArticleMixedForcing_pullback (e : costaArticleSymmetryGroup)
    (he : MeasurePreserving (costaPhysicalBoundaryAction s e)
      (costaPhysicalHoleBoundaryRiemannianMeasure H s hs ha)
      (costaPhysicalHoleBoundaryRiemannianMeasure H s hs ha))
    (u : CostaPhysicalHoleWeightedSource H s hs α) :
    let L := costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α f g
    L ⟨costaPhysicalHoleWeightedSourcePullback H s hs α e u⟩ =
      costaArticleCharacter e * L ⟨u⟩ := by
  intro L
  let V := costaPhysicalHoleWeightedSourceValue H s hs α
  let B := costaWeightedSourceBoundaryValue H s hs α
  let D := fun q => Real.exp (costaConformalLogFactor (costaPhysicalBoundaryToRegular H s ha q))
  let w := costaPhysicalHoleWeightedSourcePullback H s hs α e u
  let μ := costaPhysicalHoleFlatAreaMeasure s
  let ν := costaPhysicalHoleBoundaryRiemannianMeasure H s hs ha
  let c := costaArticleCharacter e
  have hc : c*c = 1 := by rw [← sq]; exact costaArticleCharacter_sq e
  change (∫ q, f q * V w q ∂μ) + (∫ q, D q * g q * B w q ∂ν) =
    c * ((∫ q, f q * V u q ∂μ) + (∫ q, D q * g q * B u q ∂ν))
  rw [mul_add,← costaPhysicalHoleAction_integral_comp s e (fun q => f q * V u q),
    ← he.integral_comp (costaPhysicalBoundaryAction_measurableEmbedding s e)
      (fun q => D q * g q * B u q),← integral_const_mul,← integral_const_mul]
  congr 1
  · apply integral_congr_ae
    filter_upwards [] with q
    have hw : V w q = V u (costaPhysicalHoleAction s e q) :=
      congrArg (fun k : C(CostaPhysicalHoleCarrier s,ℝ) => k q)
        (costaPhysicalHoleWeightedSourceValuePullback_eq H s hs α e u)
    rw [hV,← hw]
    change f q * V w q = c * (c * f q * V w q)
    rw [← mul_assoc,← mul_assoc,hc,one_mul]
  · apply integral_congr_ae
    filter_upwards [] with q
    have hd : D (costaPhysicalBoundaryAction s e q) = D q := by
      unfold D
      rw [costaPhysicalBoundaryToRegular_action,costaConformalLogFactor_sourceAction]
    have hw : B w q = B u (costaPhysicalBoundaryAction s e q) :=
      costaWeightedSourceBoundaryValue_pullback_apply H s hs α e u q
    rw [hd,hB,← hw]
    change D q * g q * B w q = c * (D q * (c * g q) * B w q)
    rw [← mul_assoc,← mul_assoc,mul_comm c (D q),mul_assoc (D q) c,← mul_assoc c c,hc,one_mul]

include hV hB hp in
theorem costaArticleMixedWeakSolution_character :
    costaArticlePhysicalHoleMixedWeakSolution H s hs ha hn m hm hf α f g ∈
      costaArticleCharacterEnergySubmodule H s hs ha hn α := by
  let y := costaArticlePhysicalHoleMixedWeakSolution H s hs ha hn m hm hf α f g
  let E := costaArticlePhysicalHoleEnergySourceToCompletion H s hs ha hn α
  have hd : DenseRange E := costaArticlePhysicalHoleEnergySourceToCompletion_denseRange
    H s hs ha hn α
  have hfix (e : costaArticleSymmetryGroup) :
      costaArticleEnergySignedPullback H s hs ha hn α hp e y = y := by
    let P := costaArticlePhysicalHoleEnergyPullback H s hs ha hn α e⁻¹ (hp e⁻¹)
      (costaPhysicalBoundaryAction_measurableEmbedding s e⁻¹)
    have hcov (v) : inner ℝ y (P v) = costaArticleCharacter e⁻¹ * inner ℝ y v := by
      refine hd.induction_on v ?_ ?_
      · exact isClosed_eq (continuous_const.inner P.continuous)
          (continuous_const.mul (continuous_const.inner continuous_id))
      intro u
      have hpu : P (E u) = E (costaPhysicalHoleWeightedSourcePullback H s hs α e⁻¹ u) :=
        costaArticlePhysicalHoleEnergyPullback_apply H s hs ha hn α e⁻¹ (hp e⁻¹)
          (costaPhysicalBoundaryAction_measurableEmbedding s e⁻¹) u
      have hy (w) : inner ℝ y (E w) =
          costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α f g ⟨w⟩ :=
        costaArticlePhysicalHoleMixedWeakSolution_weakEquation H s hs ha hn m hm hf α f g ⟨w⟩
      rw [hpu,hy,hy]
      exact costaArticleMixedForcing_pullback H s hs ha hn α m hm hf f g hV hB e⁻¹ (hp e⁻¹) u
    have he : costaArticleCharacter e * costaArticleCharacter e⁻¹ = 1 :=
      (map_mul costaArticleCharacterHom e e⁻¹).symm.trans (by rw [mul_inv_cancel,map_one])
    apply ext_inner_right ℝ
    intro v
    obtain ⟨w,rfl⟩ := costaArticlePhysicalHoleEnergyPullback_surjective H s hs ha hn α
      e⁻¹ (hp e⁻¹) (hp _) v
    change inner ℝ (costaArticleCharacter e • P y) (P w) = inner ℝ y (P w)
    rw [real_inner_smul_left,hcov]
    have hi : inner ℝ (P y) (P w) = inner ℝ y w :=
      costaArticlePhysicalHoleEnergyPullback_inner H s hs ha hn α e⁻¹ (hp e⁻¹) y w
    have heq : costaArticleCharacter e = costaArticleCharacter e⁻¹ := by
      linear_combination costaArticleCharacter e⁻¹ * (costaArticleCharacter_sq e) -
        costaArticleCharacter e * he
    rw [hi,heq]
  have hmem := costaArticleEnergyAverage_mem H s hs ha hn α hp y
  have hav : costaArticleEnergyAverage H s hs ha hn α hp y = y := by
    simp only [costaArticleEnergyAverage,smul_apply,sum_apply,hfix,Finset.sum_const,
      Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ]
    exact inv_smul_smul₀ (by positivity) y
  rwa [hav] at hmem

/-- For pointwise character data the sole obstruction to weak solvability
is the homogeneous character kernel, with tests in the full completion. -/
theorem costaArticle_signed_mixed_solvability
    (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H) (α : ℝ≥0)
        (m : ℝ) (hm : 0 < m)
        (hf : ∀ q : CostaPhysicalHoleBoundary s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular H s ha q)))
        (f : C(CostaPhysicalHoleCarrier s, ℝ)) (g : C(CostaPhysicalHoleBoundary s, ℝ)),
      (∀ e q, f (costaPhysicalHoleAction s e q) = costaArticleCharacter e * f q) →
      (∀ e q, g (costaPhysicalBoundaryAction s e q) = costaArticleCharacter e * g q) →
      let S := costaArticleCharacterEnergySubmodule H s hs ha hn α
      let V := costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α
      let L := (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α f g).fromCompletion
      let Q := fun u v => inner ℝ u v - (costaCompactifiedPotentialSup + 1) * inner ℝ (V u) (V v)
      (∃ u ∈ S, ∀ v, Q u v = L v) ↔
        ∀ u ∈ S, (∀ v, Q u v = 0) → L u = 0 := by
  obtain ⟨a,ha',h⟩ := costaArticleCharacterEnergy_mixed_solvability H
  obtain ⟨b,hb,hp'⟩ := costaPhysicalBoundaryAction_measurePreserving_small H
  refine ⟨min a b,lt_min ha' hb,?_⟩
  intro s hs hδ ha hn α m hm hf f g hV hB S V L Q
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hδ
  have hy := costaArticleMixedWeakSolution_character H s hs ha hn α m hm hf f g
    hV hB (hp' s hs h₂ ha)
  refine (h s hs h₁ ha hn α m hm hf f g).trans (and_iff_right ?_)
  intro v hv
  have hz := (S.mem_orthogonal v).mp hv _ hy
  exact InnerProductSpace.toDual_symm_apply.symm.trans hz

end SteklovLean.Costa
