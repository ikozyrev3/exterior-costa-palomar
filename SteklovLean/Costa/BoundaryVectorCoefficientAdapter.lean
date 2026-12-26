module

public import SteklovLean.Costa.ExternalObliqueSchauder

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold
open scoped NNReal Topology ContDiff Manifold RealInnerProductSpace

/-- Extend the negative of a boundary vector from the fixed interval to the
real line. Values outside the interval play no role in the flat problem. -/
noncomputable def costaGTBoundaryNegVectorExtension
    (v : costaGTBoundaryInterval → CostaGTPlane) (x : ℝ) : CostaGTPlane :=
  by
    classical
    exact if hx : x ∈ costaGTBoundaryInterval then -v ⟨x,hx⟩ else 0

/-- The component functions used by the flat oblique problem retain the
norm, Hölder and signed normal-component controls of the actual vector. -/
theorem costaGTBoundaryNegVectorExtension_controls
    (v : costaGTBoundaryInterval → CostaGTPlane) (α C : ℝ≥0) (B κ : ℝ)
    (hbound : ∀ x, ‖v x‖ ≤ B)
    (hholder : HolderOnWith C α v Set.univ)
    (hsign : ∀ x, (v x).2 ≤ -κ) :
    (∀ x ∈ costaGTBoundaryInterval,
      ‖(costaGTBoundaryNegVectorExtension v x).1‖ ≤ B ∧
      ‖(costaGTBoundaryNegVectorExtension v x).2‖ ≤ B ∧
      κ ≤ (costaGTBoundaryNegVectorExtension v x).2) ∧
    HolderOnWith C α (fun x => (costaGTBoundaryNegVectorExtension v x).1)
      costaGTBoundaryInterval ∧
    HolderOnWith C α (fun x => (costaGTBoundaryNegVectorExtension v x).2)
      costaGTBoundaryInterval := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    simp only [costaGTBoundaryNegVectorExtension,dif_pos hx,Prod.fst_neg,Prod.snd_neg,norm_neg]
    exact ⟨(norm_fst_le _).trans (hbound ⟨x,hx⟩),
      (norm_snd_le _).trans (hbound ⟨x,hx⟩),by linarith [hsign ⟨x,hx⟩]⟩
  · intro x hx y hy
    simp only [costaGTBoundaryNegVectorExtension,dif_pos hx,dif_pos hy,Prod.fst_neg,edist_neg_neg]
    have hh := hholder ⟨x,hx⟩ (Set.mem_univ _) ⟨y,hy⟩ (Set.mem_univ _)
    have hh' : edist (v ⟨x,hx⟩).1 (v ⟨y,hy⟩).1 ≤ edist (v ⟨x,hx⟩) (v ⟨y,hy⟩) := by
      rw [Prod.edist_eq]
      exact le_max_left _ _
    exact hh'.trans hh
  · intro x hx y hy
    simp only [costaGTBoundaryNegVectorExtension,dif_pos hx,dif_pos hy,Prod.snd_neg,edist_neg_neg]
    have hh := hholder ⟨x,hx⟩ (Set.mem_univ _) ⟨y,hy⟩ (Set.mem_univ _)
    have hh' : edist (v ⟨x,hx⟩).2 (v ⟨y,hy⟩).2 ≤ edist (v ⟨x,hx⟩) (v ⟨y,hy⟩) := by
      rw [Prod.edist_eq]
      exact le_max_right _ _
    exact hh'.trans hh

end SteklovLean.Costa
