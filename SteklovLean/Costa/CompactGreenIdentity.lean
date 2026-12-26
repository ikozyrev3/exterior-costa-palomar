module

public import SteklovLean.Costa.CompactDirectionalDerivative
public import SteklovLean.Costa.HaarJacobiC2Realization

@[expose] public section

/-! Genuine Green identity and formal symmetry for the actual compact Costa
Jacobi operator with the explicit Haar probability measure. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace

lemma integral_costaCompactScalar_second_directional_by_parts
    (u w : costaCompactC2ScalarDomain) (v : squareLattice) :
    (∫ q, u.val q * costaCompactScalarDirectionalDerivative
      (costaCompactScalarDirectionalDerivative w.val v) v q ∂costaTorusHaarProbability) =
      -(∫ q, costaCompactScalarDirectionalDerivative u.val v q *
        costaCompactScalarDirectionalDerivative w.val v q ∂costaTorusHaarProbability) :=
  integral_costaCompactScalar_directional_by_parts u.val
    (costaCompactScalarDirectionalDerivative w.val v) (u.property.of_le (by norm_num))
    (contMDiff_costaCompactScalarDirectionalDerivative w v) v

lemma integral_costaCompactScalarLaplacian_green (u w : costaCompactC2ScalarDomain) :
    (∫ q, u.val q * costaCompactScalarLaplacian w q ∂costaTorusHaarProbability) =
      -(∫ q, costaCompactScalarDirectionalDerivative u.val 1 q *
        costaCompactScalarDirectionalDerivative w.val 1 q +
        costaCompactScalarDirectionalDerivative u.val I q *
        costaCompactScalarDirectionalDerivative w.val I q ∂costaTorusHaarProbability) := by
  have hCu := u.property.continuous
  have hDu (v : ℂ) := continuous_costaCompactScalarDirectionalDerivative u.val
    (u.property.of_le (by norm_num)) v
  have hDw (v : ℂ) := continuous_costaCompactScalarDirectionalDerivative w.val
    (w.property.of_le (by norm_num)) v
  have hDDw (v : ℂ) := continuous_costaCompactScalarDirectionalDerivative
    (costaCompactScalarDirectionalDerivative w.val v) (contMDiff_costaCompactScalarDirectionalDerivative w v) v
  have hL (v : ℂ) : Integrable (fun q ↦ u.val q * costaCompactScalarDirectionalDerivative
      (costaCompactScalarDirectionalDerivative w.val v) v q) costaTorusHaarProbability :=
    integrable_costaCompactContinuous (hCu.mul (hDDw v))
  have hG (v : ℂ) : Integrable (fun q ↦ costaCompactScalarDirectionalDerivative u.val v q *
      costaCompactScalarDirectionalDerivative w.val v q) costaTorusHaarProbability :=
    integrable_costaCompactContinuous ((hDu v).mul (hDw v))
  have he : (fun q ↦ u.val q * costaCompactScalarLaplacian w q) =
      (fun q ↦ u.val q * costaCompactScalarDirectionalDerivative
        (costaCompactScalarDirectionalDerivative w.val 1) 1 q +
        u.val q * costaCompactScalarDirectionalDerivative
        (costaCompactScalarDirectionalDerivative w.val I) I q) := by
    funext q
    rw [costaCompactScalarLaplacian_eq_directional_trace, mul_add]
  rw [he, integral_add (hL 1) (hL I),
    integral_costaCompactScalar_second_directional_by_parts u w ⟨1, squarePeriods.ω₁_mem_lattice⟩,
    integral_costaCompactScalar_second_directional_by_parts u w ⟨I, squarePeriods.ω₂_mem_lattice⟩,
    integral_add (hG 1) (hG I)]
  ring

lemma integral_costaCompactScalarLaplacian_symmetric (u w : costaCompactC2ScalarDomain) :
    (∫ q, costaCompactScalarLaplacian u q * w.val q ∂costaTorusHaarProbability) =
      ∫ q, u.val q * costaCompactScalarLaplacian w q ∂costaTorusHaarProbability := by
  calc
    _ = ∫ q, w.val q * costaCompactScalarLaplacian u q ∂costaTorusHaarProbability := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun _ ↦ mul_comm _ _)
    _ = _ := integral_costaCompactScalarLaplacian_green w u
    _ = -(∫ q, costaCompactScalarDirectionalDerivative u.val 1 q *
        costaCompactScalarDirectionalDerivative w.val 1 q +
        costaCompactScalarDirectionalDerivative u.val I q *
        costaCompactScalarDirectionalDerivative w.val I q ∂costaTorusHaarProbability) := by
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun _ ↦ by ring)
    _ = _ := (integral_costaCompactScalarLaplacian_green u w).symm

lemma integral_costaCompactJacobiOperator_symmetric (u w : costaCompactC2ScalarDomain) :
    (∫ q, costaCompactJacobiOperator u q * w.val q ∂costaTorusHaarProbability) =
      ∫ q, u.val q * costaCompactJacobiOperator w q ∂costaTorusHaarProbability := by
  have hL : Integrable (fun q ↦ costaCompactScalarLaplacian u q * w.val q) costaTorusHaarProbability :=
    integrable_costaCompactContinuous ((continuous_costaCompactScalarLaplacian u).mul w.property.continuous)
  have hR : Integrable (fun q ↦ u.val q * costaCompactScalarLaplacian w q) costaTorusHaarProbability :=
    integrable_costaCompactContinuous (u.property.continuous.mul (continuous_costaCompactScalarLaplacian w))
  have hPL : Integrable (fun q ↦ (costaCompactifiedPotential q * u.val q) * w.val q)
      costaTorusHaarProbability := integrable_costaCompactContinuous
    ((continuous_costaCompactifiedPotential.mul u.property.continuous).mul w.property.continuous)
  have hPR : Integrable (fun q ↦ u.val q * (costaCompactifiedPotential q * w.val q))
      costaTorusHaarProbability := integrable_costaCompactContinuous
    (u.property.continuous.mul (continuous_costaCompactifiedPotential.mul w.property.continuous))
  change (∫ q, (costaCompactScalarLaplacian u q + costaCompactifiedPotential q * u.val q) * w.val q
    ∂costaTorusHaarProbability) = ∫ q, u.val q *
      (costaCompactScalarLaplacian w q + costaCompactifiedPotential q * w.val q) ∂costaTorusHaarProbability
  simp_rw [add_mul, mul_add]
  rw [integral_add hL hPL, integral_add hR hPR, integral_costaCompactScalarLaplacian_symmetric]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun _ ↦ by ring)

lemma costaContinuousToHaarL2_inner (f g : C(CostaParameterTorus, ℝ)) :
    inner ℝ (costaContinuousToHaarL2 f) (costaContinuousToHaarL2 g) =
      ∫ q, f q * g q ∂costaTorusHaarProbability := by
  have h := ContinuousMap.inner_toLp (μ := costaTorusHaarProbability) f g
  simpa only [costaContinuousToHaarL2, conj_trivial, mul_comm] using h

lemma costaHaarJacobiC2Realization_formal_symmetric :
    costaHaarJacobiC2Realization.IsFormalAdjoint costaHaarJacobiC2Realization := by
  intro x y
  obtain ⟨u, rfl⟩ := costaJacobiHaarC2DomainEquiv.surjective x
  obtain ⟨w, rfl⟩ := costaJacobiHaarC2DomainEquiv.surjective y
  rw [costaHaarJacobiC2Realization_apply, costaHaarJacobiC2Realization_apply]
  change inner ℝ (costaContinuousToHaarL2 (costaCompactJacobiContinuousOperator u))
    (costaContinuousToHaarL2 (costaCompactC2ContinuousInclusion w)) =
    inner ℝ (costaContinuousToHaarL2 (costaCompactC2ContinuousInclusion u))
      (costaContinuousToHaarL2 (costaCompactJacobiContinuousOperator w))
  rw [costaContinuousToHaarL2_inner, costaContinuousToHaarL2_inner]
  exact integral_costaCompactJacobiOperator_symmetric u w

lemma costaHaarJacobiC2Realization_le_adjoint :
    costaHaarJacobiC2Realization ≤ costaHaarJacobiC2Realization.adjoint :=
  costaHaarJacobiC2Realization_formal_symmetric.le_adjoint
    costaHaarJacobiC2Realization_domain_dense

lemma costaHaarJacobiC2Realization_isClosable : costaHaarJacobiC2Realization.IsClosable := by
  apply LinearPMap.isClosable_iff_exists_closed_extension.mpr
  exact ⟨costaHaarJacobiC2Realization.adjoint,
    LinearPMap.adjoint_isClosed costaHaarJacobiC2Realization_domain_dense,
    costaHaarJacobiC2Realization_le_adjoint⟩

def costaHaarJacobiClosedRealization : CostaTorusHaarL2 →ₗ.[ℝ] CostaTorusHaarL2 :=
  costaHaarJacobiC2Realization.closure

lemma costaHaarJacobiClosedRealization_isClosed : costaHaarJacobiClosedRealization.IsClosed :=
  costaHaarJacobiC2Realization_isClosable.closure_isClosed


lemma costaHaarJacobiClosedRealization_graph :
    costaHaarJacobiC2Realization.graph.topologicalClosure = costaHaarJacobiClosedRealization.graph :=
  costaHaarJacobiC2Realization_isClosable.graph_closure_eq_closure_graph

set_option backward.isDefEq.respectTransparency false in
lemma costaHaarJacobiClosedRealization_graph_projection_invariant {f g : CostaTorusHaarL2}
    (h : (f, g) ∈ costaHaarJacobiClosedRealization.graph) :
    (costaHaarL2OrthogonalProjection f, costaHaarL2OrthogonalProjection g) ∈
      costaHaarJacobiClosedRealization.graph := by
  let P : CostaTorusHaarL2 × CostaTorusHaarL2 → CostaTorusHaarL2 × CostaTorusHaarL2 :=
    fun x ↦ (costaHaarL2OrthogonalProjection x.1, costaHaarL2OrthogonalProjection x.2)
  have hc : Continuous P :=
    (costaHaarL2OrthogonalProjection.continuous.comp continuous_fst).prodMk
      (costaHaarL2OrthogonalProjection.continuous.comp continuous_snd)
  have hs : Set.MapsTo P (costaHaarJacobiC2Realization.graph : Set _)
      (costaHaarJacobiC2Realization.graph : Set _) := by
    intro x hx
    exact costaHaarJacobiC2Realization_graph_projection_invariant (f := x.1) (g := x.2) hx
  have hh := hs.closure hc
  rw [← costaHaarJacobiClosedRealization_graph] at h ⊢
  change P (f, g) ∈ (costaHaarJacobiC2Realization.graph.topologicalClosure : Set _)
  change (f, g) ∈ (costaHaarJacobiC2Realization.graph.topologicalClosure : Set _) at h
  rw [Submodule.topologicalClosure_coe] at h ⊢
  exact hh h


end SteklovLean.Costa
