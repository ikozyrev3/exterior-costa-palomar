module

public import SteklovLean.Costa.ArticleBoundaryNormalTests
public import SteklovLean.Costa.ArticlePlaneWeakTests
public import SteklovLean.Costa.ArticleWeakRepresentative

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Filter
open scoped NNReal RealInnerProductSpace
set_option maxHeartbeats 3000000

local notation "B" => CostaPhysicalHoleBoundary
local notation "V" => costaArticlePhysicalHoleCompletedValueL2
local notation "Tr" => costaArticleCompletedTrace
local notation "Mix" => costaArticlePhysicalHoleMixedForcing

theorem costaArticle_zero_solution_of_zero_value (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
        (α : ℝ≥0), α ≤ 1 → ∀ (m : ℝ) (hm : 0 < m)
        (hf : ∀ q : B s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular H s ha q)))
        (f : C(CostaPhysicalHoleCarrier s,ℝ)) (g : C(B s,ℝ))
        (U : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α),
      let W := V H s hs ha hn α
      (∀ v, inner ℝ U v - (costaCompactifiedPotentialSup + 1) * inner ℝ (W U) (W v) =
        (Mix H s hs ha hn m hm hf α (-f) g).fromCompletion v) →
      W U = 0 → U = 0 := by
  let A := costaArticle_interior_weak_jacobi H
  let T := costaArticle_boundary_transposition H
  refine ⟨min A.choose T.choose,lt_min A.choose_spec.1 T.choose_spec.1,?_⟩
  intro s hs hd ha hn α hl m hm hf f g U W he hv
  have hi := A.choose_spec.2 s hs (lt_min_iff.mp hd).1 ha hn α m hm hf f g U he
  have hz : f = 0 := by
    apply ContinuousMap.ext
    intro q
    refine (costaPhysicalHoleInteriorReading_denseRange H s hs hn).induction_on q
      (isClosed_eq f.continuous (ContinuousMap.continuous 0)) ?_
    intro z
    have hv' : ∀ᵐ q ∂costaPhysicalHoleFlatAreaMeasure s,
        q.val ∈ interior (costaPhysicalHoleDomain s) →
        W U q = (0 : costaCompactC2ScalarDomain).val q.val := by
      rw [hv]
      filter_upwards [Lp.coeFn_zero ℝ 2 (costaPhysicalHoleFlatAreaMeasure s)] with q hq
      exact fun _ => hq
    have h := costaArticle_interior_pointwise s _ (Subset.refl _) α hl (W U) f hi 0 hv'
      (costaPhysicalHoleInteriorReading s z) (by rw [interior_interior]; exact z.property)
    rw [map_zero] at h
    exact h.symm
  have ht : Tr H s hs ha hn α m hm hf U = 0 := by
    apply costaArticle_normal_tests_total H s hs ha hn α hl
    intro w hw
    have h := T.choose_spec.2 s hs (lt_min_iff.mp hd).2 ha hn α m hm hf f g U he w
    change V H s hs ha hn α U = 0 at hv
    simp only [hv,inner_zero_right,hz,map_zero,inner_zero_left,sub_zero,hw] at h
    exact h.symm
  have h := he U
  change V H s hs ha hn α U = 0 at hv
  unfold W at h
  simp only [hv,mul_zero,sub_zero,costaArticleCompletedTrace_mixed,ht,
    inner_zero_right,add_zero] at h
  exact inner_self_eq_zero.mp h

lemma subtract_equations {a b c d k l r p q : ℝ}
    (h : a - k*c = l+r) (h' : b - k*d = p+q) :
    a-b-k*(c-d) = (l-p) + (r-q) := by linarith

theorem costaArticle_mixed_solution_sub (H : HoffmanMeeks1985CostaEmbeddedness)
    (s : ℝ) (hs : 0 < s) (ha : s < costaBoundaryAtlasRadius H)
    (hn : s < costaBoundaryNormalRadius H) (α : ℝ≥0) (m : ℝ) (hm : 0 < m)
    (hf : ∀ q : B s, m ≤ Real.exp (costaConformalLogFactor
      (costaPhysicalBoundaryToRegular H s ha q)))
    (f f' : C(CostaPhysicalHoleCarrier s,ℝ)) (g g' : C(B s,ℝ))
    (U U' : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α) :
    let W := V H s hs ha hn α
    let eqn := fun (x : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α)
        (a : C(CostaPhysicalHoleCarrier s,ℝ)) (b : C(B s,ℝ)) =>
      ∀ v, inner ℝ x v - (costaCompactifiedPotentialSup + 1)*inner ℝ (W x) (W v) =
        (Mix H s hs ha hn m hm hf α (-a) b).fromCompletion v
    eqn U f g → eqn U' f' g' → eqn (U-U') (f-f') (g-g') := by
  intro W eqn h h' v
  have hx := h v
  have hy := h' v
  rw [costaArticleCompletedTrace_mixed] at hx hy
  rw [inner_sub_left,map_sub W,inner_sub_left,costaArticleCompletedTrace_mixed,
    show -(f-f') = -f - -f' by abel, map_sub (costaPhysicalHoleValueL2 s),mul_sub _ g g',
    map_sub (costaBoundaryPhysicalL2 H s hs ha),inner_sub_left,inner_sub_left]
  exact subtract_equations hx hy

theorem costaArticle_value_representative (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
        (α : ℝ≥0), α ≤ 1 → ∀ (m : ℝ) (hm : 0 < m)
        (hf : ∀ q : CostaPhysicalHoleBoundary s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular H s ha q)))
        (f : C(CostaPhysicalHoleCarrier s,ℝ)) (g : C(CostaPhysicalHoleBoundary s,ℝ))
        (U : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α),
      let W := costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α
      U ∈ costaArticleCharacterEnergySubmodule H s hs ha hn α →
      (∀ v, inner ℝ U v - (costaCompactifiedPotentialSup + 1) * inner ℝ (W U) (W v) =
        (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α (-f) g).fromCompletion v) →
      ∀ u : CostaPhysicalHoleWeightedSource H s hs α,
        costaPhysicalHoleValueL2 s (costaPhysicalHoleWeightedSourceValue H s hs α u) = W U →
        costaArticlePhysicalHoleEnergyCompletionEmbedding H s hs ha hn α ⟨u⟩ = U ∧
        u ∈ costaPhysicalHoleArticleWeightedSource H s hs α ∧
        costaWeightedHoleJacobiContinuousOperator H s hs α u = f ∧
        costaWeightedSourceBoundaryRobinContinuousOperator H s hs hn α u = g := by
  let A := costaArticle_zero_solution_of_zero_value H
  let D := costaArticle_classical_weak_equation H
  let K := costaArticle_signed_representative H
  refine ⟨min A.choose (min D.choose K.choose),
    lt_min A.choose_spec.1 (lt_min D.choose_spec.1 K.choose_spec.1),?_⟩
  intro s hs hd ha hn α hl m hm hf f g U W hU he u hv
  obtain ⟨ha',hd'⟩ := lt_min_iff.mp hd
  obtain ⟨hd'',hk⟩ := lt_min_iff.mp hd'
  let X := costaArticlePhysicalHoleEnergyCompletionEmbedding H s hs ha hn α ⟨u⟩
  have hx := D.choose_spec.2 s hs hd'' ha hn α m hm hf u
  have hdif := costaArticle_mixed_solution_sub H s hs ha hn α m hm hf f _ g _ U X he hx
  have hz := A.choose_spec.2 s hs ha' ha hn α hl m hm hf _ _ (U - X) hdif (by
    unfold X
    rw [map_sub,costaArticlePhysicalHoleCompletedValueL2_apply]
    exact sub_eq_zero.mpr hv.symm)
  have hu := (sub_eq_zero.mp hz).symm
  exact ⟨hu,K.choose_spec.2 s hs hk ha hn α hl m hm hf f g U hU he u hu⟩

end SteklovLean.Costa
