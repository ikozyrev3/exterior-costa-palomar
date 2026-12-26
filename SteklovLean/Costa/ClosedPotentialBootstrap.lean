module

public import SteklovLean.Costa.CompactProductGraphEstimate
public import SteklovLean.Costa.HaarLaplacianResolvent
public import SteklovLean.Costa.HaarPotentialMultiplication

@[expose] public section

/-! Actual smooth-potential multiplication preserves the true closed
Laplacian domain, by extension of its genuine C2 graph estimate. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped Topology

def costaCompactC2ToClosedLaplacianGraph :
    costaCompactC2ScalarDomain →ₗ[ℝ] costaHaarLaplacianClosedRealization.graph :=
  (costaCompactC2ToHaarL2.prod costaCompactLaplacianHaarL2Operator).codRestrict
    costaHaarLaplacianClosedRealization.graph costaHaarLaplacianClosedRealization_graph_contains_C2

lemma costaCompactC2ToClosedLaplacianGraph_denseRange :
    DenseRange costaCompactC2ToClosedLaplacianGraph := by
  apply Metric.denseRange_iff.mpr
  intro p ε hε
  have hp : p.val ∈ closure (costaHaarLaplacianC2Realization.graph :
      Set (CostaTorusHaarL2 × CostaTorusHaarL2)) := by
    rw [← Submodule.topologicalClosure_coe, costaHaarLaplacianClosedRealization_graph]
    exact p.property
  obtain ⟨q, hq, hqp⟩ := Metric.mem_closure_iff.mp hp ε hε
  obtain ⟨u, hI, hD⟩ := (costaHaarLaplacianC2Realization_mem_graph_iff q.1 q.2).mp hq
  refine ⟨u, ?_⟩
  change dist p.val (costaCompactC2ToHaarL2 u, costaCompactLaplacianHaarL2Operator u) < ε
  rw [hI, hD]
  simpa only [Prod.eta, dist_comm] using hqp

def costaClosedLaplacianGraphMultiply (w : costaCompactC2ScalarDomain) :
    costaHaarLaplacianClosedRealization.graph →L[ℝ] costaHaarLaplacianClosedRealization.graph :=
  (costaCompactC2ToClosedLaplacianGraph.comp (costaCompactScalarMultiply w)).extendOfNorm
    costaCompactC2ToClosedLaplacianGraph

lemma costaClosedLaplacianGraphMultiply_on_C2 (w u : costaCompactC2ScalarDomain) :
    costaClosedLaplacianGraphMultiply w (costaCompactC2ToClosedLaplacianGraph u) =
      costaCompactC2ToClosedLaplacianGraph (costaCompactScalarMultiply w u) := by
  apply LinearMap.extendOfNorm_eq costaCompactC2ToClosedLaplacianGraph_denseRange
  exact ⟨2 * costaCompactScalarMultiplyGraphBound w, costaCompactScalarMultiply_graph_norm_bound w⟩


lemma costaCompactPotentialScalarMultiply_toHaarL2 (u : costaCompactC2ScalarDomain) :
    costaCompactC2ToHaarL2 (costaCompactScalarMultiply costaCompactPotentialScalar u) =
      costaHaarPotentialMultiplication (costaCompactC2ToHaarL2 u) := by
  apply Lp.ext
  filter_upwards [costaContinuousToHaarL2_coeFn
      (costaCompactC2ContinuousInclusion (costaCompactScalarMultiply costaCompactPotentialScalar u)),
    costaContinuousToHaarL2_coeFn (costaCompactC2ContinuousInclusion u),
    costaHaarPotentialMultiplication_ae (costaCompactC2ToHaarL2 u)] with q hV hu hM
  change costaCompactC2ToHaarL2 (costaCompactScalarMultiply costaCompactPotentialScalar u) q =
    costaCompactifiedPotential q * u.val q at hV
  change costaCompactC2ToHaarL2 u q = u.val q at hu
  rw [hV, hM, hu]

lemma costaClosedLaplacianGraphMultiply_potential_first
    (p : costaHaarLaplacianClosedRealization.graph) :
    (costaClosedLaplacianGraphMultiply costaCompactPotentialScalar p).val.1 =
      costaHaarPotentialMultiplication p.val.1 := by
  let F := fun p : costaHaarLaplacianClosedRealization.graph ↦
    (costaClosedLaplacianGraphMultiply costaCompactPotentialScalar p).val.1
  let G := fun p : costaHaarLaplacianClosedRealization.graph ↦ costaHaarPotentialMultiplication p.val.1
  have hF : Continuous F := continuous_fst.comp
    (continuous_subtype_val.comp (costaClosedLaplacianGraphMultiply costaCompactPotentialScalar).continuous)
  have hG : Continuous G := costaHaarPotentialMultiplication.continuous.comp
    (continuous_fst.comp continuous_subtype_val)
  have hsub : Set.range costaCompactC2ToClosedLaplacianGraph ⊆ {p | F p = G p} := by
    rintro q ⟨u, rfl⟩
    change (costaClosedLaplacianGraphMultiply costaCompactPotentialScalar
      (costaCompactC2ToClosedLaplacianGraph u)).val.1 = _
    rw [costaClosedLaplacianGraphMultiply_on_C2]
    exact costaCompactPotentialScalarMultiply_toHaarL2 u
  exact closure_minimal hsub (isClosed_eq hF hG)
    (costaCompactC2ToClosedLaplacianGraph_denseRange p)

lemma costaHaarPotentialMultiplication_mem_closedLaplacian_domain
    (f : CostaTorusHaarL2) (hf : f ∈ costaHaarLaplacianClosedRealization.domain) :
    costaHaarPotentialMultiplication f ∈ costaHaarLaplacianClosedRealization.domain := by
  let u : costaHaarLaplacianClosedRealization.domain := ⟨f, hf⟩
  let p : costaHaarLaplacianClosedRealization.graph :=
    ⟨((u : CostaTorusHaarL2), costaHaarLaplacianClosedRealization u),
      costaHaarLaplacianClosedRealization.mem_graph u⟩
  let q := costaClosedLaplacianGraphMultiply costaCompactPotentialScalar p
  have hq := LinearPMap.mem_domain_of_mem_graph q.property
  have he := costaClosedLaplacianGraphMultiply_potential_first p
  change q.val.1 = costaHaarPotentialMultiplication f at he
  rw [he] at hq
  exact hq

lemma costaHaarJacobiClosed_kernel_laplacian_in_domain {f : CostaTorusHaarL2}
    (hJ : (f, 0) ∈ costaHaarJacobiClosedRealization.graph) :
    ∃ u : costaHaarLaplacianClosedRealization.domain,
      (u : CostaTorusHaarL2) = f ∧
        costaHaarLaplacianClosedRealization u ∈ costaHaarLaplacianClosedRealization.domain := by
  have hL : (f, -costaHaarPotentialMultiplication f) ∈ costaHaarLaplacianClosedRealization.graph := by
    apply (costaHaarJacobiClosed_graph_add_potential_iff f _).mp
    simpa only [neg_add_cancel] using hJ
  have hf := LinearPMap.mem_domain_of_mem_graph hL
  have hV := costaHaarPotentialMultiplication_mem_closedLaplacian_domain f hf
  obtain ⟨u, hu⟩ := (costaHaarLaplacianClosedRealization.mem_graph_iff').mp hL
  have hF := congrArg Prod.fst hu
  have hD := congrArg Prod.snd hu
  change costaHaarLaplacianClosedRealization u = -costaHaarPotentialMultiplication f at hD
  refine ⟨u, hF, ?_⟩
  rw [hD]
  exact costaHaarLaplacianClosedRealization.domain.neg_mem hV


end SteklovLean.Costa
