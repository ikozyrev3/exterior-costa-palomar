module

public import SteklovLean.Costa.HaarPotentialMultiplication

@[expose] public section

/-! Self-adjointness of the actual closed Costa Jacobi realization from
formal symmetry, dense domain and proved shifted surjectivity. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped Topology RealInnerProductSpace


set_option backward.isDefEq.respectTransparency false in
lemma costaHaarLaplacianClosedRealization_formal_symmetric :
    costaHaarLaplacianClosedRealization.IsFormalAdjoint costaHaarLaplacianClosedRealization := by
  intro x y
  have hx := costaHaarLaplacianClosedRealization.mem_graph x
  have hy := costaHaarLaplacianClosedRealization.mem_graph y
  rw [← costaHaarLaplacianClosedRealization_graph] at hx hy
  change ((x : CostaTorusHaarL2), costaHaarLaplacianClosedRealization x) ∈
    (costaHaarLaplacianC2Realization.graph.topologicalClosure : Set _) at hx
  change ((y : CostaTorusHaarL2), costaHaarLaplacianClosedRealization y) ∈
    (costaHaarLaplacianC2Realization.graph.topologicalClosure : Set _) at hy
  rw [Submodule.topologicalClosure_coe] at hx hy
  apply inner_graph_pairing_on_closure (H := CostaTorusHaarL2)
    (p := ((x : CostaTorusHaarL2), costaHaarLaplacianClosedRealization x))
    (q := ((y : CostaTorusHaarL2), costaHaarLaplacianClosedRealization y))
    (costaHaarLaplacianC2Realization.graph : Set _) ?_ hx hy
  intro p hp q hq
  obtain ⟨u, hu, hup⟩ := (costaHaarLaplacianC2Realization_mem_graph_iff p.1 p.2).mp hp
  obtain ⟨w, hw, hwq⟩ := (costaHaarLaplacianC2Realization_mem_graph_iff q.1 q.2).mp hq
  rw [← hu, ← hup, ← hw, ← hwq]
  simpa only [costaHaarLaplacianC2Realization_apply] using!
    costaHaarLaplacianC2Realization_formal_symmetric
      (costaJacobiHaarC2DomainEquiv u) (costaJacobiHaarC2DomainEquiv w)


lemma costaHaarJacobiClosedRealization_domain_eq_laplacian :
    costaHaarJacobiClosedRealization.domain = costaHaarLaplacianClosedRealization.domain := by
  ext f
  simp only [LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g - costaHaarPotentialMultiplication f, ?_⟩
    apply (costaHaarJacobiClosed_graph_add_potential_iff f _).mp
    simpa only [sub_add_cancel] using hg
  · rintro ⟨g, hg⟩
    exact ⟨g + costaHaarPotentialMultiplication f,
      (costaHaarJacobiClosed_graph_add_potential_iff f g).mpr hg⟩


end SteklovLean.Costa
