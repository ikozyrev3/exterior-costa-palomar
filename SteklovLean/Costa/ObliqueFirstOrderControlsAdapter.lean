module

public import SteklovLean.Costa.ExternalObliqueSchauderFirstOrder
public import SteklovLean.Costa.FlowHeightFlatHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Metric
open scoped NNReal Topology
set_option maxHeartbeats 3000000

/-- First-order controls of two explicit boundary functions transfer to a GT
problem whose coefficients agree with them on the closed interval. -/
theorem costaGTBoundaryVectorFirstOrderControls_of_components
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (C : ℝ) (hC : 0 ≤ C) (β₁ β₂ d₁ d₂ : ℝ → ℝ)
    (heq₁ : Set.EqOn P.beta1 β₁ costaGTBoundaryInterval)
    (heq₂ : Set.EqOn P.beta2 β₂ costaGTBoundaryInterval)
    (hder : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt β₁ (d₁ x) x ∧ HasDerivAt β₂ (d₂ x) x ∧ |d₁ x| ≤ C ∧ |d₂ x| ≤ C)
    (hholder : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |d₁ x-d₁ y| ≤ C*|x-y|^(K.alpha:ℝ) ∧ |d₂ x-d₂ y| ≤ C*|x-y|^(K.alpha:ℝ)) :
    CostaGTBoundaryVectorFirstOrderControls K P (Real.toNNReal C) (Real.toNNReal C) := by
  have hH₁ : HolderOnWith (Real.toNNReal C) K.alpha d₁ costaGTBoundaryInterval := by
    apply costaHolderOnWith_of_dist_bound
    intro x hx y hy
    simpa [Real.dist_eq] using (hholder x hx y hy).1
  have hH₂ : HolderOnWith (Real.toNNReal C) K.alpha d₂ costaGTBoundaryInterval := by
    apply costaHolderOnWith_of_dist_bound
    intro x hx y hy
    simpa [Real.dist_eq] using (hholder x hx y hy).2
  refine ⟨d₁,d₂,hH₁.continuousOn K.alpha_pos,hH₂.continuousOn K.alpha_pos,?_,?_,?_,?_,hH₁,hH₂⟩
  · intro x hx
    have hx' : x ∈ costaGTBoundaryInterval := interior_subset hx
    have he : P.beta1 =ᶠ[𝓝 x] β₁ := (mem_of_superset (mem_interior_iff_mem_nhds.mp hx) heq₁)
    exact ((hder x hx').1).congr_of_eventuallyEq he
  · intro x hx
    have hx' : x ∈ costaGTBoundaryInterval := interior_subset hx
    have he : P.beta2 =ᶠ[𝓝 x] β₂ := (mem_of_superset (mem_interior_iff_mem_nhds.mp hx) heq₂)
    exact ((hder x hx').2.1).congr_of_eventuallyEq he
  · intro x hx
    simpa [Real.coe_toNNReal _ hC,Real.norm_eq_abs] using (hder x hx).2.2.1
  · intro x hx
    simpa [Real.coe_toNNReal _ hC,Real.norm_eq_abs] using (hder x hx).2.2.2

end SteklovLean.Costa
