module

public import SteklovLean.Costa.HaarJacobiBounds
public import SteklovLean.Costa.RealFourierDensity

@[expose] public section

/-! The true flat Laplacian on actual Haar L2, initially on actual C2
functions and then closed as an unbounded operator. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped Topology RealInnerProductSpace

def costaCompactLaplacianContinuousOperator :
    costaCompactC2ScalarDomain →ₗ[ℝ] C(CostaParameterTorus, ℝ) where
  toFun u := ⟨costaCompactScalarLaplacian u, continuous_costaCompactScalarLaplacian u⟩
  map_add' u v := ContinuousMap.ext fun q ↦ congrFun (map_add costaCompactScalarLaplacian u v) q
  map_smul' c u := ContinuousMap.ext fun q ↦ congrFun (map_smul costaCompactScalarLaplacian c u) q

def costaCompactLaplacianHaarL2Operator : costaCompactC2ScalarDomain →ₗ[ℝ] CostaTorusHaarL2 :=
  costaContinuousToHaarL2.toLinearMap.comp costaCompactLaplacianContinuousOperator

def costaHaarLaplacianC2Realization : CostaTorusHaarL2 →ₗ.[ℝ] CostaTorusHaarL2 where
  domain := costaJacobiHaarC2Domain
  toFun := costaCompactLaplacianHaarL2Operator.comp costaJacobiHaarC2DomainEquiv.symm.toLinearMap

lemma costaHaarLaplacianC2Realization_apply (u : costaCompactC2ScalarDomain) :
    costaHaarLaplacianC2Realization (costaJacobiHaarC2DomainEquiv u) =
      costaCompactLaplacianHaarL2Operator u := by
  change costaCompactLaplacianHaarL2Operator
    (costaJacobiHaarC2DomainEquiv.symm (costaJacobiHaarC2DomainEquiv u)) = _
  rw [LinearEquiv.symm_apply_apply]

lemma costaHaarLaplacianC2Realization_domain_dense :
    Dense (costaHaarLaplacianC2Realization.domain : Set CostaTorusHaarL2) :=
  costaCompactC2ToHaarL2_denseRange

lemma costaHaarLaplacianC2Realization_mem_graph_iff (f g : CostaTorusHaarL2) :
    (f, g) ∈ costaHaarLaplacianC2Realization.graph ↔
      ∃ u : costaCompactC2ScalarDomain,
        costaCompactC2ToHaarL2 u = f ∧ costaCompactLaplacianHaarL2Operator u = g := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨x, hx, hg⟩
    obtain ⟨u, rfl⟩ := costaJacobiHaarC2DomainEquiv.surjective x
    exact ⟨u, hx, by simpa only [costaHaarLaplacianC2Realization_apply] using hg⟩
  · rintro ⟨u, hu, hg⟩
    exact ⟨costaJacobiHaarC2DomainEquiv u, hu, (costaHaarLaplacianC2Realization_apply u).trans hg⟩

lemma costaHaarLaplacianC2Realization_formal_symmetric :
    costaHaarLaplacianC2Realization.IsFormalAdjoint costaHaarLaplacianC2Realization := by
  intro x y
  obtain ⟨u, rfl⟩ := costaJacobiHaarC2DomainEquiv.surjective x
  obtain ⟨w, rfl⟩ := costaJacobiHaarC2DomainEquiv.surjective y
  rw [costaHaarLaplacianC2Realization_apply, costaHaarLaplacianC2Realization_apply]
  change inner ℝ (costaContinuousToHaarL2 (costaCompactLaplacianContinuousOperator u))
      (costaContinuousToHaarL2 (costaCompactC2ContinuousInclusion w)) =
    inner ℝ (costaContinuousToHaarL2 (costaCompactC2ContinuousInclusion u))
      (costaContinuousToHaarL2 (costaCompactLaplacianContinuousOperator w))
  rw [costaContinuousToHaarL2_inner, costaContinuousToHaarL2_inner]
  exact integral_costaCompactScalarLaplacian_symmetric u w

lemma costaHaarLaplacianC2Realization_isClosable : costaHaarLaplacianC2Realization.IsClosable := by
  apply LinearPMap.isClosable_iff_exists_closed_extension.mpr
  exact ⟨costaHaarLaplacianC2Realization.adjoint,
    LinearPMap.adjoint_isClosed costaHaarLaplacianC2Realization_domain_dense,
    costaHaarLaplacianC2Realization_formal_symmetric.le_adjoint
      costaHaarLaplacianC2Realization_domain_dense⟩

def costaHaarLaplacianClosedRealization : CostaTorusHaarL2 →ₗ.[ℝ] CostaTorusHaarL2 :=
  costaHaarLaplacianC2Realization.closure

lemma costaHaarLaplacianClosedRealization_isClosed : costaHaarLaplacianClosedRealization.IsClosed :=
  costaHaarLaplacianC2Realization_isClosable.closure_isClosed


lemma costaHaarLaplacianClosedRealization_graph :
    costaHaarLaplacianC2Realization.graph.topologicalClosure = costaHaarLaplacianClosedRealization.graph :=
  costaHaarLaplacianC2Realization_isClosable.graph_closure_eq_closure_graph

lemma costaCompactLaplacianHaarL2Operator_quadratic_nonpos (u : costaCompactC2ScalarDomain) :
    inner ℝ (costaCompactLaplacianHaarL2Operator u) (costaCompactC2ToHaarL2 u) ≤ 0 := by
  change inner ℝ (costaContinuousToHaarL2 (costaCompactLaplacianContinuousOperator u))
    (costaContinuousToHaarL2 (costaCompactC2ContinuousInclusion u)) ≤ 0
  rw [costaContinuousToHaarL2_inner]
  exact integral_costaCompactScalarLaplacian_quadratic_nonpos u

set_option backward.isDefEq.respectTransparency false in
lemma costaHaarLaplacianClosedRealization_quadratic_nonpos
    (x : costaHaarLaplacianClosedRealization.domain) :
    inner ℝ (costaHaarLaplacianClosedRealization x) (x : CostaTorusHaarL2) ≤ 0 := by
  have hx := costaHaarLaplacianClosedRealization.mem_graph x
  rw [← costaHaarLaplacianClosedRealization_graph] at hx
  change ((x : CostaTorusHaarL2), costaHaarLaplacianClosedRealization x) ∈
    (costaHaarLaplacianC2Realization.graph.topologicalClosure : Set _) at hx
  rw [Submodule.topologicalClosure_coe] at hx
  have h := inner_graph_upper_bound_on_closure (H := CostaTorusHaarL2)
    (p := ((x : CostaTorusHaarL2), costaHaarLaplacianClosedRealization x))
    (costaHaarLaplacianC2Realization.graph : Set _) 0 ?_ hx
  · simpa only [zero_mul] using h
  intro p hp
  obtain ⟨u, hu, hup⟩ := (costaHaarLaplacianC2Realization_mem_graph_iff p.1 p.2).mp hp
  rw [← hu, ← hup, zero_mul]
  exact costaCompactLaplacianHaarL2Operator_quadratic_nonpos u

lemma costaCompactLaplacianHaarL2Operator_fourierCosine (n : Fin 2 → ℤ) :
    costaCompactLaplacianHaarL2Operator (costaCompactFourierCosine n) =
      -costaFourierLaplacianEigenvalue n • costaHaarFourierCosine n := by
  have he : costaCompactLaplacianContinuousOperator (costaCompactFourierCosine n) =
      -costaFourierLaplacianEigenvalue n •
        costaCompactC2ContinuousInclusion (costaCompactFourierCosine n) := by
    ext q
    exact costaCompactScalarLaplacian_fourierCosine n q
  change costaContinuousToHaarL2
    (costaCompactLaplacianContinuousOperator (costaCompactFourierCosine n)) = _
  rw [he, map_smul]
  rfl

lemma costaCompactLaplacianHaarL2Operator_fourierSine (n : Fin 2 → ℤ) :
    costaCompactLaplacianHaarL2Operator (costaCompactFourierSine n) =
      -costaFourierLaplacianEigenvalue n • costaHaarFourierSine n := by
  have he : costaCompactLaplacianContinuousOperator (costaCompactFourierSine n) =
      -costaFourierLaplacianEigenvalue n •
        costaCompactC2ContinuousInclusion (costaCompactFourierSine n) := by
    ext q
    exact costaCompactScalarLaplacian_fourierSine n q
  change costaContinuousToHaarL2
    (costaCompactLaplacianContinuousOperator (costaCompactFourierSine n)) = _
  rw [he, map_smul]
  rfl

lemma costaHaarLaplacianClosedRealization_graph_contains_C2 (u : costaCompactC2ScalarDomain) :
    (costaCompactC2ToHaarL2 u, costaCompactLaplacianHaarL2Operator u) ∈
      costaHaarLaplacianClosedRealization.graph := by
  rw [← costaHaarLaplacianClosedRealization_graph]
  apply costaHaarLaplacianC2Realization.graph.le_topologicalClosure
  exact (costaHaarLaplacianC2Realization_mem_graph_iff _ _).mpr ⟨u, rfl, rfl⟩

lemma costaHaarLaplacianClosedRealization_fourierCosine_graph (n : Fin 2 → ℤ) :
    (costaHaarFourierCosine n, -costaFourierLaplacianEigenvalue n • costaHaarFourierCosine n) ∈
      costaHaarLaplacianClosedRealization.graph := by
  simpa only [costaCompactLaplacianHaarL2Operator_fourierCosine, costaHaarFourierCosine] using!
    costaHaarLaplacianClosedRealization_graph_contains_C2 (costaCompactFourierCosine n)

lemma costaHaarLaplacianClosedRealization_fourierSine_graph (n : Fin 2 → ℤ) :
    (costaHaarFourierSine n, -costaFourierLaplacianEigenvalue n • costaHaarFourierSine n) ∈
      costaHaarLaplacianClosedRealization.graph := by
  simpa only [costaCompactLaplacianHaarL2Operator_fourierSine, costaHaarFourierSine] using!
    costaHaarLaplacianClosedRealization_graph_contains_C2 (costaCompactFourierSine n)

def costaCompactShiftedLaplacianHaarL2 (s : ℝ) :
    costaCompactC2ScalarDomain →ₗ[ℝ] CostaTorusHaarL2 :=
  s • costaCompactC2ToHaarL2 - costaCompactLaplacianHaarL2Operator

lemma costaCompactShiftedLaplacianHaarL2_fourierCosine (s : ℝ) (n : Fin 2 → ℤ) :
    costaCompactShiftedLaplacianHaarL2 s (costaCompactFourierCosine n) =
      (s + costaFourierLaplacianEigenvalue n) • costaHaarFourierCosine n := by
  change s • costaHaarFourierCosine n -
    costaCompactLaplacianHaarL2Operator (costaCompactFourierCosine n) = _
  rw [costaCompactLaplacianHaarL2Operator_fourierCosine]
  module

lemma costaCompactShiftedLaplacianHaarL2_fourierSine (s : ℝ) (n : Fin 2 → ℤ) :
    costaCompactShiftedLaplacianHaarL2 s (costaCompactFourierSine n) =
      (s + costaFourierLaplacianEigenvalue n) • costaHaarFourierSine n := by
  change s • costaHaarFourierSine n -
    costaCompactLaplacianHaarL2Operator (costaCompactFourierSine n) = _
  rw [costaCompactLaplacianHaarL2Operator_fourierSine]
  module

lemma costaRealTrigonometricSpan_le_shiftedLaplacianRange (s : ℝ) (hs : 0 < s) :
    costaRealTrigonometricSpan ≤ (costaCompactShiftedLaplacianHaarL2 s).range := by
  apply Submodule.span_le.mpr
  intro u hu
  rcases hu with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · refine ⟨(s + costaFourierLaplacianEigenvalue n)⁻¹ • costaCompactFourierCosine n, ?_⟩
    rw [map_smul, costaCompactShiftedLaplacianHaarL2_fourierCosine, smul_smul,
      inv_mul_cancel₀ (ne_of_gt (add_pos_of_pos_of_nonneg hs
        (costaFourierLaplacianEigenvalue_nonneg n))), one_smul]
  · refine ⟨(s + costaFourierLaplacianEigenvalue n)⁻¹ • costaCompactFourierSine n, ?_⟩
    rw [map_smul, costaCompactShiftedLaplacianHaarL2_fourierSine, smul_smul,
      inv_mul_cancel₀ (ne_of_gt (add_pos_of_pos_of_nonneg hs
        (costaFourierLaplacianEigenvalue_nonneg n))), one_smul]

lemma costaCompactShiftedLaplacianHaarL2_denseRange (s : ℝ) (hs : 0 < s) :
    DenseRange (costaCompactShiftedLaplacianHaarL2 s) := by
  have h := Submodule.topologicalClosure_mono
    (costaRealTrigonometricSpan_le_shiftedLaplacianRange s hs)
  rw [costaRealTrigonometricSpan_dense] at h
  have ht : (costaCompactShiftedLaplacianHaarL2 s).range.topologicalClosure = ⊤ := top_unique h
  intro u
  change u ∈ closure ((costaCompactShiftedLaplacianHaarL2 s).range : Set CostaTorusHaarL2)
  rw [← Submodule.topologicalClosure_coe, ht]
  trivial

end SteklovLean.Costa
