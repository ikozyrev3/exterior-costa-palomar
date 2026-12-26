module

public import SteklovLean.Costa.ArticleGlobalFlowInjectivity
public import SteklovLean.Costa.ArticleWeightedSourceClosedEmbedding
public import SteklovLean.Costa.ArticleWeightedSourceSymmetry
public import SteklovLean.Costa.Statement.ChallengeBackground

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set CostaChallenge
open scoped NNReal ContDiff

variable (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)

/-- Only values on the physical exterior are used by the range identity. -/
def costaChallengeWeightedValue (p : CostaSquareTorus) : ℝ := by
  classical
  exact if h : (p : CostaParameterTorus) ∈ costaPhysicalHoleDomain ε then
    costaPhysicalHoleWeightedSourceValue hHM ε hε α u ⟨p,h⟩ else 0

include hscale in
theorem costaChallengeWeightedValue_exterior (q : CostaArticleExteriorDomain ε) :
    costaChallengeWeightedValue hHM ε hε α u q.val.val =
      costaPhysicalHoleWeightedSourceValue hHM ε hε α u
        (costaArticleExteriorSourceCarrierPoint hHM ε hscale q) := by
  unfold costaChallengeWeightedValue
  split
  · rfl
  · rename_i hn
    exact False.elim (hn (costaArticleExteriorSourceCarrierPoint hHM ε hscale q).property)

variable (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
local notation "v" => costaChallengeWeightedValue hHM ε hε α u
local notation "Φ" => costaArticleWeightedSourceActualFlowMap hHM ε hε hscale α u
  D.radius D.outerRadius D.radius_pos D.radius_gap D.normalExtension D.normalExtension_smooth

include ha in
theorem costaChallengeWeightedValue_flow (q : CostaArticleExteriorDomain ε) :
    D.deform v q.val.val = Φ q := by
  obtain ⟨hp,hn,_,_,_,hf,hflow,hθ⟩ := ha
  unfold CostaBackground.deform
  erw [costaChallengeWeightedValue_exterior hHM ε hε hscale,
    hθ,hflow,hf,hp,hn]
  rfl

include ha in
theorem costaChallengeWeightedValue_range :
    D.deform v '' {p | p ∈ costaRegular ∧ ε ≤ ‖D.position p‖} = range Φ := by
  ext x
  constructor
  · rintro ⟨p,⟨hp,hr⟩,rfl⟩
    rw [costaChallenge_regular] at hp
    rw [ha.1] at hr
    exact ⟨⟨⟨p,hp⟩,hr⟩,(costaChallengeWeightedValue_flow hHM ε hε hscale α u D ha _).symm⟩
  · rintro ⟨q,rfl⟩
    refine ⟨q.val.val,⟨?_,?_⟩,costaChallengeWeightedValue_flow hHM ε hε hscale α u D ha q⟩
    · rw [costaChallenge_regular]; exact q.val.property
    · rw [ha.1]; exact q.property

include ha hscale in
theorem costaChallengeWeightedValue_bound {C : ℝ} (hu : ‖u‖ ≤ C * ε)
    (p : CostaSquareTorus) (hp : p ∈ costaRegular) (hr : ε ≤ ‖D.position p‖) :
    |v p| ≤ (2*C) * ε * min ‖D.position p‖ 1 := by
  rw [costaChallenge_regular] at hp
  rw [ha.1] at hr ⊢
  let q : CostaArticleExteriorDomain ε := ⟨⟨p,hp⟩,hr⟩
  have hw := costaArticleSaddleWeight_le_two_mul_min_position_norm_one hHM q.val
  rw [show v p = _ from costaChallengeWeightedValue_exterior hHM ε hε hscale α u q,
    ← Real.norm_eq_abs]
  apply (costaPhysicalHoleWeightedSourceValue_norm_le hHM ε hε α u _).trans
  apply (mul_le_mul hw hu (norm_nonneg _) (by unfold costaTorusPositionNorm; positivity)).trans
  change 2 * min ‖costaChallengePosition p‖ 1 * (C * ε) ≤ _
  exact le_of_eq (by ring)

include ha hscale in
theorem costaChallengeWeightedValue_symmetry (he : costaChallengeEquivariantExtension D)
    (hu : u ∈ costaPhysicalHoleArticleWeightedSource hHM ε hε α)
    {M : Type} (Y : M → Space)
    (hr : range (fun p => ε • Y p) =
      D.deform v '' {p | p ∈ costaRegular ∧ ε ≤ ‖D.position p‖}) :
    IsCostaSymmetric (range Y) := by
  rw [costaChallengeWeightedValue_range hHM ε hε hscale α u D ha] at hr
  have hinv (e : costaArticleSymmetryGroup) : e.val '' range Y = range Y := by
    have h : e.val '' range Φ = range Φ :=
      costaArticleWeightedSourceFlowImage_invariant hHM ε hε hscale α u hu D.radius
        D.outerRadius D.radius_pos D.radius_gap D.normalExtension D.normalExtension_smooth he e
    rw [← hr] at h
    apply (smul_right_injective Space hε.ne').image_injective
    rw [← image_comp,← range_comp,← range_comp]
    simpa only [Function.comp_def,map_smul,← range_comp] using h
  unfold IsCostaSymmetric
  rw [show costaSigmaOne = _ from funext costaChallenge_sigmaOne,
    show costaSigmaTwo = _ from funext costaChallenge_sigmaTwo,
    show costaTau = _ from funext costaChallenge_tau]
  exact ⟨hinv ⟨_,Subgroup.subset_closure (by simp [costaAmbientSigmaOne,costaAmbientSigmaTwo,costaAmbientTau])⟩,
    hinv ⟨_,Subgroup.subset_closure (by simp [costaAmbientSigmaOne,costaAmbientSigmaTwo,costaAmbientTau])⟩,hinv ⟨_,Subgroup.subset_closure (by simp [costaAmbientSigmaOne,costaAmbientSigmaTwo,costaAmbientTau])⟩⟩


def costaChallengeWeightedSurface (q : CostaArticleExteriorDomain ε) : Space :=
  ε⁻¹ • D.deform v q.val.val

include ha hscale in
theorem costaChallengeWeightedSurface_range :
    range (fun q => ε • costaChallengeWeightedSurface hHM ε hε α u D q) =
      D.deform v '' {p | p ∈ costaRegular ∧ ε ≤ ‖D.position p‖} := by
  rw [costaChallengeWeightedValue_range hHM ε hε hscale α u D ha]
  apply congrArg range
  funext q
  rw [costaChallengeWeightedSurface,smul_inv_smul₀ hε.ne']
  exact costaChallengeWeightedValue_flow hHM ε hε hscale α u D ha q

include ha in
theorem costaChallengeWeightedSurface_embedding (C : ℝ) (hC : 0 < C) :
    ∃ r : ℝ, 0 < r ∧ r ≤ costaArticleScaleRadius hHM ∧
      ∀ s (hs : 0 < s), s < r → ∀ β : ℝ≥0,
      ∀ w : CostaPhysicalHoleWeightedSource hHM s hs β, ‖w‖ ≤ C*s →
      let Y := costaChallengeWeightedSurface hHM s hs β w D
      Topology.IsClosedEmbedding Y ∧ ∀ q, Y q ∈ Exterior ∧
        (‖Y q‖ = 1 ↔ ‖costaEuclideanTorusMap q.val‖ = s) := by
  have ht (q : costaRegularTorusOpen) : 1/2 ≤ inner ℝ
      (costaArticleCutoffField D.radius D.outerRadius D.normalExtension costaArticleEndLabel
        (costaEuclideanTorusMap q)) (costaUnitNormal q) := by
    have h := D.theta_bound q.val (by rw [costaChallenge_regular]; exact q.property)
    obtain ⟨hp,hn,_,_,_,hf,_,hθ⟩ := ha
    rw [hθ,hp,hn,hf] at h
    exact h
  obtain ⟨r,hr,hr',_,hi⟩ :=
    exists_costaArticleWeightedSourceActualFlowMap_injective_global_of_fixed_field hHM C hC
      D.radius D.outerRadius D.radius_pos D.radius_gap D.normalExtension D.normalExtension_smooth ht
  refine ⟨min r (2*D.radius),lt_min hr (mul_pos (by norm_num) D.radius_pos),
    (min_le_left _ _).trans hr',?_⟩
  intro s hs hsr β w hw Y
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hsr
  have hsc := h1.trans_le hr'
  have hproper := costaArticleWeightedSourceFlow_isProper hHM s hs hsc β w
    D.radius D.outerRadius D.radius_pos D.radius_gap D.normalExtension D.normalExtension_smooth
    ht C hC.le hw
  have hc := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    hproper.continuous (hi s hs hsc h1 β w hw) hproper.isClosedMap
  constructor
  · let E : Space ≃ₜ Space := Homeomorph.smulOfNeZero (s⁻¹ : ℝ) (inv_ne_zero hs.ne')
    have he := E.isClosedEmbedding.comp hc
    convert he using 1
    funext q
    change s⁻¹ • D.deform _ _ = s⁻¹ • _
    rw [costaChallengeWeightedValue_flow hHM s hs hsc β w D ha]
    rfl
  intro q
  unfold Y costaChallengeWeightedSurface
  rw [costaChallengeWeightedValue_flow hHM s hs hsc β w D ha]
  exact costaArticleWeightedSourceActualFlowMap_rescaled_exterior hHM s hs hsc β w
    D.radius D.outerRadius D.radius_pos D.radius_gap D.normalExtension D.normalExtension_smooth h2.le q

end SteklovLean.Costa
