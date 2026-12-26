module

public import SteklovLean.Costa.ArticleCharacterFredholm
public import SteklovLean.Costa.ArticleEnergyCharacterProjection
public import SteklovLean.Costa.ArticleEnergyWeakKernel
public import SteklovLean.Costa.ArticlePhysicalFiniteCompactness
public import SteklovLean.Costa.ArticleRobinMixedWeakOperator

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open scoped NNReal RealInnerProductSpace

/-- Fredholm alternative in the ambient Hilbert space, keeping the symmetry
condition and the fixed-vector orthogonality as separate conditions. -/
theorem costa_compact_symmetric_alternative
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hc : IsCompactOperator T)
    (ht : ∀ x y, inner ℝ (T x) y = inner ℝ (T y) x)
    (S : Submodule ℝ E) (hs : IsClosed (S : Set E)) (hi : ∀ x ∈ S, T x ∈ S)
    (f : E) :
    (∃ u ∈ S, u - T u = f) ↔
      f ∈ S ∧ ∀ v ∈ S, T v = v → inner ℝ v f = 0 := by
  let K := S ⊓ (ContinuousLinearMap.id ℝ E - T).ker
  have hk (x : E) : x ∈ K ↔ x ∈ S ∧ T x = x := by
    change (x ∈ S ∧ x - T x = 0) ↔ _
    rw [sub_eq_zero,eq_comm (a := x)]
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨S.sub_mem hu (hi u hu),?_⟩
    intro v _ hv
    rw [inner_sub_right,← real_inner_comm v (T u),ht u v,hv,sub_self]
  rintro ⟨hf,horth⟩
  let W := S ⊓ Kᗮ
  have hw : IsClosed (W : Set E) := hs.inter K.isClosed_orthogonal
  have hinv : ∀ x ∈ W, T x ∈ W := by
    intro x hx
    refine ⟨hi x hx.1,(K.mem_orthogonal _).2 ?_⟩
    intro v hv
    rw [← real_inner_comm v (T x),ht x v,((hk v).mp hv).2]
    exact (K.mem_orthogonal x).mp hx.2 v hv
  have hfix : ∀ x ∈ W, T x = x → x = 0 := by
    intro x hx h
    exact inner_self_eq_zero.mp ((K.mem_orthogonal x).mp hx.2 x ((hk x).mpr ⟨hx.1,h⟩))
  have hf' : f ∈ W := by
    refine ⟨hf,(K.mem_orthogonal f).2 ?_⟩
    intro v hv
    exact horth v ((hk v).mp hv).1 ((hk v).mp hv).2
  obtain ⟨u,hu⟩ := (compact_subspace_identity_sub_bijective T hc W hw hinv hfix).2 ⟨f,hf'⟩
  exact ⟨u.val,u.property.1,congrArg Subtype.val hu⟩

/-- Exact solvability criterion on the completed character space for every
sufficiently small physical hole. It does not assume regularity of weak modes. -/
theorem costaArticleCharacterEnergy_weak_alternative
    (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H) (α : ℝ≥0),
      let S := costaArticleCharacterEnergySubmodule H s hs ha hn α
      let T := (costaCompactifiedPotentialSup + 1) •
        costaArticlePhysicalHoleCompletedMassCorrection H s hs ha hn α
      ∀ f, (∃ u ∈ S, u - T u = f) ↔
        f ∈ S ∧ ∀ v ∈ S, T v = v → inner ℝ v f = 0 := by
  obtain ⟨a,ha',hcompact⟩ := costa_exists_smallHole_completedMassCorrection_isCompactOperator H
  obtain ⟨b,hb,hinv⟩ := costaArticleEnergyCharacter_small H
  refine ⟨min a b,lt_min ha' hb,?_⟩
  intro s hs h ha hn α S T f
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  obtain ⟨_,_,hc⟩ := hcompact s hs h₁ α
  apply costa_compact_symmetric_alternative T (hc.smul (costaCompactifiedPotentialSup + 1))
    _ S (costaArticleCharacterEnergySubmodule_closed H s hs ha hn α)
  · intro x hx
    exact S.smul_mem _ (hinv s hs h₂ ha hn α x hx)
  · intro x y
    simp only [T,smul_apply,real_inner_smul_left]
    rw [costaArticlePhysicalHoleCompletedMassCorrection_symmetric H s hs ha hn α x y]

lemma riesz_mem_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (S : Submodule ℝ E) (hs : IsClosed (S : Set E))
    (L : E →L[ℝ] ℝ) :
    (InnerProductSpace.toDual ℝ E).symm L ∈ S ↔ ∀ v ∈ Sᗮ, L v = 0 := by
  let : CompleteSpace S := hs.completeSpace_coe
  conv_lhs => rw [← S.orthogonal_orthogonal]
  rw [Submodule.mem_orthogonal']
  simp only [InnerProductSpace.toDual_symm_apply]

/-- Mixed volume and boundary loads on the full energy completion. The
first compatibility condition imposes the character, the second tests the
weak kernel. The mass term removes the positive shift from the equation. -/
theorem costaArticleCharacterEnergy_mixed_solvability
    (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H) (α : ℝ≥0)
        (m : ℝ) (hm : 0 < m)
        (hf : ∀ q : CostaPhysicalHoleBoundary s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular H s ha q)))
        (f : C(CostaPhysicalHoleCarrier s, ℝ)) (g : C(CostaPhysicalHoleBoundary s, ℝ)),
      let S := costaArticleCharacterEnergySubmodule H s hs ha hn α
      let V := costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α
      let L := (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α f g).fromCompletion
      let Q := fun u v => inner ℝ u v - (costaCompactifiedPotentialSup + 1) * inner ℝ (V u) (V v)
      (∃ u ∈ S, ∀ v, Q u v = L v) ↔
        (∀ v ∈ Sᗮ, L v = 0) ∧ ∀ u ∈ S, (∀ v, Q u v = 0) → L u = 0 := by
  obtain ⟨δ,hd,h⟩ := costaArticleCharacterEnergy_weak_alternative H
  refine ⟨δ,hd,?_⟩
  intro s hs hδ ha hn α m hm hf f g S V L Q
  let T := (costaCompactifiedPotentialSup + 1) •
    costaArticlePhysicalHoleCompletedMassCorrection H s hs ha hn α
  let y := (InnerProductSpace.toDual ℝ _).symm L
  have hy (v) : inner ℝ y v = L v := InnerProductSpace.toDual_symm_apply
  have hQ (u v) : Q u v = inner ℝ (u - T u) v := by
    simp only [T,Q,V,inner_sub_left,smul_apply,real_inner_smul_left,
      costaArticlePhysicalHoleCompletedMassCorrection_inner_eq_valueL2]
  have he (u) : (∀ v, Q u v = L v) ↔ u - T u = y := by
    simp only [hQ,← hy]
    exact ⟨fun a => ext_inner_right ℝ a,fun a v => by rw [a]⟩
  have hk (u) : (∀ v, Q u v = 0) ↔ T u = u := by
    simp only [hQ]
    constructor
    · intro a
      exact (sub_eq_zero.mp (inner_self_eq_zero.mp (a _))).symm
    · intro a v
      rw [a,sub_self,inner_zero_left]
  simp only [he,hk]
  rw [h s hs hδ ha hn α y,riesz_mem_iff S (costaArticleCharacterEnergySubmodule_closed H s hs ha hn α)]
  simp only [← hy,real_inner_comm y]
  rfl

end SteklovLean.Costa
