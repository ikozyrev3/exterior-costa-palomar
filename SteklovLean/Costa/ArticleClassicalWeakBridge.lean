module

public import SteklovLean.Costa.ArticleGreenWeakActual
public import SteklovLean.Costa.ArticleWeakModeLimit

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter
open scoped NNReal RealInnerProductSpace
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000

variable (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
    (α : ℝ≥0)

theorem costaArticle_signed_source_mem_energy (u : costaPhysicalHoleArticleWeightedSource H s hs α) :
    costaArticlePhysicalHoleEnergyCompletionEmbedding H s hs ha hn α ⟨u.val⟩ ∈
      costaArticleCharacterEnergySubmodule H s hs ha hn α := by
  change _ ∈ closure (costaArticleCharacterEnergyRange H s hs ha hn α)
  exact subset_closure ⟨u,rfl⟩


/-- The unshifted Jacobi datum enters the energy equation with negative sign. -/
theorem costaArticle_classical_weak_equation (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
        (α : ℝ≥0) (m : ℝ) (hm : 0 < m)
        (hf : ∀ q : CostaPhysicalHoleBoundary s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular H s ha q)))
        (u : CostaPhysicalHoleWeightedSource H s hs α),
      let V := costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α
      let U := costaArticlePhysicalHoleEnergyCompletionEmbedding H s hs ha hn α ⟨u⟩
      let f := costaWeightedHoleJacobiContinuousOperator H s hs α u
      let g := costaWeightedSourceBoundaryRobinContinuousOperator H s hs hn α u
      ∀ v, inner ℝ U v - (costaCompactifiedPotentialSup + 1) * inner ℝ (V U) (V v) =
        (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α (-f) g).fromCompletion v := by
  obtain ⟨δ,hd,h⟩ := costaArticlePhysicalHoleActualSource_mixedWeakSolution_eq H
  refine ⟨δ,hd,?_⟩
  intro s hs hδ ha hn α m hm hf u V U f g v
  obtain ⟨_,_,he⟩ := h s hs hδ
  let a := costaArticleShiftedVolumeDatum H s hs α u f
  have hr : inner ℝ U v =
      (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α a g).fromCompletion v := by
    unfold U
    rw [← he α u m hm hf]
    exact InnerProductSpace.toDual_symm_apply
  have hv : costaPhysicalHoleValueL2 s a =
      (costaCompactifiedPotentialSup+1) • V U - costaPhysicalHoleValueL2 s f := by
    unfold a costaArticleShiftedVolumeDatum V U
    rw [map_sub,map_smul,costaArticlePhysicalHoleCompletedValueL2_apply]
  rw [hr,costaArticleCompletedTrace_mixed,costaArticleCompletedTrace_mixed,hv,
    inner_sub_left,real_inner_smul_left,map_neg,inner_neg_left]
  unfold V
  ring

theorem costaArticle_classical_kernel_zero (H : HoffmanMeeks1985CostaEmbeddedness)
    (hN : CostaNoEquivariantKernel) (α : ℝ≥0) (hp : 0 < α) (hl : α < 1) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ho : s < costaWeightedRobinOperatorRadius H)
        (hv : s < costaWeightedSourceValueHolderRadius H)
        (u : costaPhysicalHoleArticleWeightedSource H s hs α),
        costaWeightedHoleJacobi H s hs hv α hl.le u.val = 0 →
        costaWeightedSourceBoundaryRobinContinuousOperator H s hs
          (ho.trans_le (costaWeightedRobinOperatorRadius_le H)) α u.val = 0 →
        u = 0 := by
  let K := costaArticle_weak_kernel_zero H hN α hp hl
  let G := costaArticlePhysicalHoleClassicalKernel_satisfies_weakEquation H
  refine ⟨min K.choose G.choose,lt_min K.choose_spec.1 G.choose_spec.1,?_⟩
  intro s hs hd ho hv u hj hr
  let R := G.choose_spec.2 s hs (lt_min_iff.mp hd).2 ho hv α hl.le u.val hj hr
  let hn := R.choose
  let ha := R.choose_spec.choose
  have he := R.choose_spec.choose_spec
  let E := costaArticlePhysicalHoleEnergyCompletionEmbedding H s hs ha hn α
  have hz : E ⟨u.val⟩ = 0 := K.choose_spec.2 s hs (lt_min_iff.mp hd).1 ha hn _
    (costaArticle_signed_source_mem_energy H s hs ha hn α u) he
  have heq : (⟨u.val⟩ : costaArticlePhysicalHoleEnergySource H s hs ha hn α) = 0 :=
    E.injective (hz.trans (map_zero E).symm)
  exact Subtype.ext (congrArg costaArticlePhysicalHoleEnergySource.toSource heq)

attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace
  weightedHoleTargetNormedAddCommGroup weightedHoleTargetNormedSpace

theorem costaArticle_classical_unique (H : HoffmanMeeks1985CostaEmbeddedness)
    (hN : CostaNoEquivariantKernel) (α : ℝ≥0) (hp : 0 < α) (hl : α < 1) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ho : s < costaWeightedRobinOperatorRadius H)
        (hv : s < costaWeightedSourceValueHolderRadius H)
        (u w : costaPhysicalHoleArticleWeightedSource H s hs α),
        costaWeightedHoleJacobi H s hs hv α hl.le u.val =
          costaWeightedHoleJacobi H s hs hv α hl.le w.val →
        costaWeightedSourceBoundaryRobinContinuousOperator H s hs
          (ho.trans_le (costaWeightedRobinOperatorRadius_le H)) α u.val =
        costaWeightedSourceBoundaryRobinContinuousOperator H s hs
          (ho.trans_le (costaWeightedRobinOperatorRadius_le H)) α w.val →
        u = w := by
  let K := costaArticle_classical_kernel_zero H hN α hp hl
  refine ⟨K.choose,K.choose_spec.1,?_⟩
  intro s hs hd ho hv u w hj hr
  apply sub_eq_zero.mp
  refine K.choose_spec.2 s hs hd ho hv (u-w) ?_ ?_
  · rw [Submodule.coe_sub,map_sub,hj,sub_self]
  · rw [Submodule.coe_sub,map_sub,hr,sub_self]

end SteklovLean.Costa
