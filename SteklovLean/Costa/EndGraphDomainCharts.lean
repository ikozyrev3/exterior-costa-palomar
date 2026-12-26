module

public import SteklovLean.Costa.EndFiniteGraphClopen

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Topology

/-- Pull an exact finite graph decomposition through a proper embedding.
The pulled-back graph sets are open, disjoint, have compact complement, and
carry charts whose evaluation agrees with the original graph parametrisation. -/
theorem costaFiniteGraphs_pullbackCharts {M E F : Type*} [TopologicalSpace M]
    [TopologicalSpace E] [TopologicalSpace F] [T2Space F]
    (X : M → F) (hX : IsClosedEmbedding X) (K : Set F) (hK : IsCompact K)
    (U : Set E) (hU : IsOpen U) (g : Fin 3 → E → F) (r : F → E)
    (hr : Continuous r) (hg : ∀ i, ContinuousOn (g i) U)
    (hleft : ∀ i x, x ∈ U → r (g i x) = x)
    (hsep : ∀ i j, i ≠ j → Disjoint (g i '' U) (g j '' U))
    (hdecomp : range X \ K = ⋃ i, g i '' U) :
    let ends : Fin 3 → Set M := fun i => X ⁻¹' (g i '' U)
    (∀ i, IsOpen (ends i)) ∧
    (∀ i j, i ≠ j → Disjoint (ends i) (ends j)) ∧
    (∃ core : Set M, IsCompact core ∧ ∀ p, p ∉ core ↔ ∃ i, p ∈ ends i) ∧
    ∀ i, ∃ chart : U ≃ₜ ends i, ∀ x, X (chart x).val = g i x.val := by
  let A : Set F := ⋃ i, g i '' U
  let B : Set M := (X ⁻¹' K)ᶜ
  have hB : IsOpen B := (hK.isClosed.preimage hX.continuous).isOpen_compl
  have hAin (i : Fin 3) : g i '' U ⊆ range X \ K := by
    rw [hdecomp]
    exact subset_iUnion (fun i => g i '' U) i
  let J : B → A := fun p => ⟨X p.val, by
    change X p.val ∈ ⋃ i, g i '' U
    rw [← hdecomp]
    exact ⟨⟨p.val,rfl⟩,p.property⟩⟩
  have hJ : Continuous J := (hX.continuous.comp continuous_subtype_val).subtype_mk _
  have hopen (i : Fin 3) : IsOpen (X ⁻¹' (g i '' U)) := by
    have hrel : IsOpen {p : B | X p.val ∈ g i '' U} :=
      ((costaFiniteGraphs_clopen U hU g r hr hg hleft hsep i).2).preimage hJ
    have himage : ((↑) : B → M) '' {p : B | X p.val ∈ g i '' U} = X ⁻¹' (g i '' U) := by
      ext p
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact hq
      · intro hp
        exact ⟨⟨p,(hAin i hp).2⟩,hp,rfl⟩
    rw [← himage]
    exact hB.isOpenMap_subtype_val _ hrel
  refine ⟨hopen,?_,?_,?_⟩
  · intro i j hij
    exact (hsep i j hij).preimage X
  · refine ⟨X ⁻¹' K,hX.isProperMap.isCompact_preimage hK,?_⟩
    intro p
    constructor
    · intro hp
      have hh : X p ∈ A := by
        change X p ∈ ⋃ i, g i '' U
        rw [← hdecomp]
        exact ⟨⟨p,rfl⟩,hp⟩
      change ∃ i, X p ∈ g i '' U
      exact mem_iUnion.mp hh
    · rintro ⟨i,hi⟩
      exact (hAin i hi).2
  · intro i
    have hsub : g i '' U ⊆ range X := fun y hy => (hAin i hy).1
    let P : (X ⁻¹' (g i '' U)) ≃ₜ (g i '' U) := hX.toIsEmbedding.homeomorphOfSubsetRange hsub
    let G : U → (g i '' U) := fun x => ⟨g i x.val,x.val,x.property,rfl⟩
    let R : (g i '' U) → U := fun y => ⟨r y.val, by
      obtain ⟨x,hx,he⟩ := y.property
      rw [← he,hleft i x hx]
      exact hx⟩
    let Q : U ≃ₜ (g i '' U) := {
      toFun := G
      invFun := R
      left_inv := by
        intro x
        exact Subtype.ext (hleft i x.val x.property)
      right_inv := by
        intro y
        apply Subtype.ext
        obtain ⟨x,hx,he⟩ := y.property
        change g i (r y.val) = y.val
        rw [← he,hleft i x hx]
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp (hg i)).subtype_mk _
      continuous_invFun := (hr.comp continuous_subtype_val).subtype_mk _ }
    refine ⟨Q.trans P.symm,?_⟩
    intro x
    have he := P.apply_symm_apply (Q x)
    have hh := congrArg Subtype.val he
    change X (P.symm (Q x)).val = g i x.val at hh
    exact hh

open CostaChallenge Complex Filter Metric
open scoped ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 2500000


end SteklovLean.Costa
