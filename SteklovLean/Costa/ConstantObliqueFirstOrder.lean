module

public import SteklovLean.Costa.ExternalObliqueSchauderFirstOrder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set
open scoped NNReal

/-- A constant boundary vector has zero derivative and zero first-order
Hölder seminorm on the flat GT boundary. -/
theorem costaGTBoundaryVectorFirstOrderControls_of_constant
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (a b : ℝ) (h₁ : P.beta1 = fun _ => a) (h₂ : P.beta2 = fun _ => b) :
    CostaGTBoundaryVectorFirstOrderControls K P 0 0 := by
  refine ⟨0,0,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact continuousOn_const
  · exact continuousOn_const
  · intro x hx
    rw [h₁]
    exact hasDerivAt_const x a
  · intro x hx
    rw [h₂]
    exact hasDerivAt_const x b
  · simp
  · simp
  · simp [HolderOnWith]
  · simp [HolderOnWith]

/-- The oblique Schauder estimate applies uniformly to any
family with constant oblique vectors. -/
theorem costa_firstOrderObliqueSchauder_constant_boundary
    (h : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ P : CostaGTFlatObliqueProblem K,
      (∃ a b : ℝ, P.beta1 = (fun _ => a) ∧ P.beta2 = (fun _ => b)) →
      costaGTFlatObliqueConclusion K P C := by
  obtain ⟨C,hC,hest⟩ := h.apply K 0 0
  refine ⟨C,hC,?_⟩
  rintro P ⟨a,b,h₁,h₂⟩
  exact hest P (costaGTBoundaryVectorFirstOrderControls_of_constant K P a b h₁ h₂)

end SteklovLean.Costa
