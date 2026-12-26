module

public import SteklovLean.Costa.ArticleClassicalWeakBridge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set
open scoped NNReal RealInnerProductSpace
set_option maxHeartbeats 3000000
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

theorem costaArticle_interior_test_boundary
    (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (hn : s < costaBoundaryNormalRadius H) (α : ℝ≥0)
    (u : costaCompactC2ScalarDomain) (hh : MemHolder α (costaCompactC2Hessian u))
    (hu : tsupport u.val ⊆ interior (costaPhysicalHoleDomain s)) :
    let w := costaArticleCompactTest H s hs α u hh
    costaWeightedSourceBoundaryValue H s hs α w = 0 ∧
    costaWeightedSourceBoundaryRobinContinuousOperator H s hs hn α w = 0 := by
  intro w
  have hout (q : CostaPhysicalHoleBoundary s) : q.val ∉ tsupport u.val :=
    fun h => q.property.2 (hu h)
  have hz (q : CostaPhysicalHoleBoundary s) : u.val q.val = 0 :=
    image_eq_zero_of_notMem_tsupport (hout q)
  constructor
  · exact ContinuousMap.ext (fun q =>
      (costaArticleCompactTest_value H s hs α u hh (costaPhysicalBoundaryToHole s q)).trans (hz q))
  · ext q
    have hd (v : ℂ) : costaCompactC2Gradient u q.val v = 0 :=
      image_eq_zero_of_notMem_tsupport (f := costaCompactScalarDirectionalDerivative u.val v)
        (fun h => hout q (costaCompactScalarDirectionalDerivative_tsupport_subset
          (costaCompactC2ContinuousInclusion u) v h))
    unfold w
    rw [costaArticleCompactTest_robin,hd,hz,mul_zero,mul_zero,add_zero]
    rfl

theorem costaArticle_interior_weak_jacobi (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
        (α : ℝ≥0) (m : ℝ) (hm : 0 < m)
        (hf : ∀ q : CostaPhysicalHoleBoundary s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular H s ha q)))
        (f : C(CostaPhysicalHoleCarrier s,ℝ)) (g : C(CostaPhysicalHoleBoundary s,ℝ))
        (U : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α),
      let V := costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α
      (∀ v, inner ℝ U v - (costaCompactifiedPotentialSup + 1) * inner ℝ (V U) (V v) =
        (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α (-f) g).fromCompletion v) →
      ∀ u : costaCompactC2ScalarDomain, MemHolder α (costaCompactC2Hessian u) →
        tsupport u.val ⊆ interior (costaPhysicalHoleDomain s) →
        inner ℝ (costaContinuousToHaarL2 (costaCompactJacobiContinuousOperator u))
          (costaPhysicalHoleZeroExtension s (V U)) =
        inner ℝ (costaCompactC2ToHaarL2 u)
          (costaPhysicalHoleZeroExtension s (costaPhysicalHoleValueL2 s f)) := by
  let K := costaArticle_classical_weak_equation H
  refine ⟨K.choose,K.choose_spec.1,?_⟩
  intro s hs hd ha hn α m hm hf f g U V he u hh hu
  let w := costaArticleCompactTest H s hs α u hh
  let x : costaArticlePhysicalHoleEnergySource H s hs ha hn α := ⟨w⟩
  let W := costaArticlePhysicalHoleEnergyCompletionEmbedding H s hs ha hn α x
  have hw := K.choose_spec.2 s hs hd ha hn α m hm hf w U
  have h := he W
  obtain ⟨hb,hr⟩ := costaArticle_interior_test_boundary H s hs hn α u hh hu
  have hv : costaPhysicalHoleWeightedSourceValue H s hs α w =
      (costaCompactC2ContinuousInclusion u).comp (costaCompactTestInclusion s) :=
    ContinuousMap.ext (costaArticleCompactTest_value H s hs α u hh)
  have hj : costaWeightedHoleJacobiContinuousOperator H s hs α w =
      (costaCompactJacobiContinuousOperator u).comp (costaCompactTestInclusion s) :=
    ContinuousMap.ext (costaArticleCompactTest_jacobi H s hs α u hh)
  change inner ℝ W U - (costaCompactifiedPotentialSup + 1) * inner ℝ (V W) (V U) = _ at hw
  rw [real_inner_comm W U,real_inner_comm (V W) (V U)] at h
  have eq := hw.symm.trans h
  rw [costaArticleCompletedTrace_mixed,costaArticleCompletedTrace_mixed,hr,mul_zero,map_zero,
    inner_zero_left,add_zero,map_neg,map_neg,inner_neg_left,inner_neg_left,hj] at eq
  unfold W x at eq
  rw [costaArticleCompletedTrace_apply,costaArticlePhysicalHoleCompletedValueL2_apply] at eq
  dsimp only at eq
  rw [hb,map_zero,inner_zero_right,add_zero,hv,neg_inj] at eq
  change _ = inner ℝ (costaContinuousToHaarL2 (costaCompactC2ContinuousInclusion u)) _
  rw [costaPhysicalHoleZeroExtension_pairing,costaPhysicalHoleZeroExtension_pairing]
  exact eq.trans (real_inner_comm _ _)

end SteklovLean.Costa
