module

public import SteklovLean.Costa.CompactGreenIdentity

@[expose] public section

/-! Formal symmetry of the actual closed graph and upper bounds derived from
the actual geometric potential. No self-adjointness is asserted. -/
noncomputable section
namespace SteklovLean.Costa
open Manifold MeasureTheory
open scoped Topology RealInnerProductSpace

lemma inner_graph_pairing_on_closure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Set (H × H))
    (hS : ∀ p ∈ S, ∀ q ∈ S, inner ℝ p.2 q.1 = inner ℝ p.1 q.2)
    {p q : H × H} (hp : p ∈ closure S) (hq : q ∈ closure S) :
    inner ℝ p.2 q.1 = inner ℝ p.1 q.2 := by
  have hfirst (r : H × H) (hr : r ∈ S) :
      closure S ⊆ {s : H × H | inner ℝ s.2 r.1 = inner ℝ s.1 r.2} := by
    apply closure_minimal (fun s hs ↦ hS s hs r hr)
    exact isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
  have hsecond : closure S ⊆ {r : H × H | inner ℝ p.2 r.1 = inner ℝ p.1 r.2} := by
    apply closure_minimal (fun r hr ↦ hfirst r hr hp)
    exact isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
  exact hsecond hq


def costaCompactifiedPotentialSup : ℝ :=
  ‖(⟨costaCompactifiedPotential, continuous_costaCompactifiedPotential⟩ : C(CostaParameterTorus, ℝ))‖

lemma costaCompactifiedPotentialSup_nonneg : 0 ≤ costaCompactifiedPotentialSup := norm_nonneg _

lemma costaCompactifiedPotential_le_sup (q : CostaParameterTorus) :
    costaCompactifiedPotential q ≤ costaCompactifiedPotentialSup :=
  ContinuousMap.apply_le_norm ⟨costaCompactifiedPotential, continuous_costaCompactifiedPotential⟩ q

lemma integral_costaCompactScalarLaplacian_quadratic_nonpos (u : costaCompactC2ScalarDomain) :
    (∫ q, costaCompactScalarLaplacian u q * u.val q ∂costaTorusHaarProbability) ≤ 0 := by
  have hn : 0 ≤ ∫ q, costaCompactScalarDirectionalDerivative u.val 1 q *
      costaCompactScalarDirectionalDerivative u.val 1 q +
      costaCompactScalarDirectionalDerivative u.val Complex.I q *
      costaCompactScalarDirectionalDerivative u.val Complex.I q ∂costaTorusHaarProbability :=
    integral_nonneg (fun _ ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have he : (fun q ↦ costaCompactScalarLaplacian u q * u.val q) =
      (fun q ↦ u.val q * costaCompactScalarLaplacian u q) := funext (fun _ ↦ mul_comm _ _)
  rw [he, integral_costaCompactScalarLaplacian_green]
  exact neg_nonpos.mpr hn

lemma costaCompactJacobiHaarL2Operator_upper_bound (u : costaCompactC2ScalarDomain) :
    inner ℝ (costaCompactJacobiHaarL2Operator u) (costaCompactC2ToHaarL2 u) ≤
      costaCompactifiedPotentialSup * ‖costaCompactC2ToHaarL2 u‖ ^ 2 := by
  have hN := costaContinuousToHaarL2_inner (costaCompactC2ContinuousInclusion u)
    (costaCompactC2ContinuousInclusion u)
  change inner ℝ (costaCompactC2ToHaarL2 u) (costaCompactC2ToHaarL2 u) =
    ∫ q, u.val q * u.val q ∂costaTorusHaarProbability at hN
  rw [real_inner_self_eq_norm_sq] at hN
  have hL : Integrable (fun q ↦ costaCompactScalarLaplacian u q * u.val q) costaTorusHaarProbability :=
    integrable_costaCompactContinuous ((continuous_costaCompactScalarLaplacian u).mul u.property.continuous)
  have hV : Integrable (fun q ↦ (costaCompactifiedPotential q * u.val q) * u.val q)
      costaTorusHaarProbability := integrable_costaCompactContinuous
    ((continuous_costaCompactifiedPotential.mul u.property.continuous).mul u.property.continuous)
  have hB : Integrable (fun q ↦ costaCompactifiedPotentialSup * (u.val q * u.val q))
      costaTorusHaarProbability := integrable_costaCompactContinuous
    (continuous_const.mul (u.property.continuous.mul u.property.continuous))
  have hVB := integral_mono hV hB (fun q ↦ by
    nlinarith [mul_le_mul_of_nonneg_right (costaCompactifiedPotential_le_sup q) (sq_nonneg (u.val q))])
  rw [integral_const_mul] at hVB
  change inner ℝ (costaContinuousToHaarL2 (costaCompactJacobiContinuousOperator u))
    (costaContinuousToHaarL2 (costaCompactC2ContinuousInclusion u)) ≤ _
  rw [costaContinuousToHaarL2_inner, hN]
  change (∫ q, (costaCompactScalarLaplacian u q + costaCompactifiedPotential q * u.val q) * u.val q
    ∂costaTorusHaarProbability) ≤ _
  simp_rw [add_mul]
  rw [integral_add hL hV]
  linarith [integral_costaCompactScalarLaplacian_quadratic_nonpos u]

lemma inner_graph_upper_bound_on_closure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Set (H × H)) (C : ℝ)
    (hS : ∀ p ∈ S, inner ℝ p.2 p.1 ≤ C * ‖p.1‖ ^ 2)
    {p : H × H} (hp : p ∈ closure S) : inner ℝ p.2 p.1 ≤ C * ‖p.1‖ ^ 2 := by
  have hc : IsClosed {p : H × H | inner ℝ p.2 p.1 ≤ C * ‖p.1‖ ^ 2} :=
    isClosed_le (continuous_snd.inner continuous_fst) (continuous_const.mul (continuous_fst.norm.pow 2))
  exact closure_minimal (fun p hp ↦ hS p hp) hc hp

set_option backward.isDefEq.respectTransparency false in
lemma costaHaarJacobiClosedRealization_upper_bound (x : costaHaarJacobiClosedRealization.domain) :
    inner ℝ (costaHaarJacobiClosedRealization x) (x : CostaTorusHaarL2) ≤
      costaCompactifiedPotentialSup * ‖(x : CostaTorusHaarL2)‖ ^ 2 := by
  have hx := costaHaarJacobiClosedRealization.mem_graph x
  rw [← costaHaarJacobiClosedRealization_graph] at hx
  change ((x : CostaTorusHaarL2), costaHaarJacobiClosedRealization x) ∈
    (costaHaarJacobiC2Realization.graph.topologicalClosure : Set _) at hx
  rw [Submodule.topologicalClosure_coe] at hx
  apply inner_graph_upper_bound_on_closure (H := CostaTorusHaarL2)
    (p := ((x : CostaTorusHaarL2), costaHaarJacobiClosedRealization x))
    (costaHaarJacobiC2Realization.graph : Set _) costaCompactifiedPotentialSup ?_ hx
  intro p hp
  obtain ⟨u, hu, hup⟩ := (costaHaarJacobiC2Realization_mem_graph_iff p.1 p.2).mp hp
  rw [← hu, ← hup]
  exact costaCompactJacobiHaarL2Operator_upper_bound u

lemma costaHaarJacobiClosedRealization_shift_lower_bound (s : ℝ)
    (x : costaHaarJacobiClosedRealization.domain) :
    (s - costaCompactifiedPotentialSup) * ‖(x : CostaTorusHaarL2)‖ ^ 2 ≤
      inner ℝ (s • (x : CostaTorusHaarL2) - costaHaarJacobiClosedRealization x) (x : CostaTorusHaarL2) := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  nlinarith [costaHaarJacobiClosedRealization_upper_bound x]

lemma costaHaarJacobiClosedRealization_shift_norm_bound (s : ℝ)
    (x : costaHaarJacobiClosedRealization.domain) :
    (s - costaCompactifiedPotentialSup) * ‖(x : CostaTorusHaarL2)‖ ≤
      ‖s • (x : CostaTorusHaarL2) - costaHaarJacobiClosedRealization x‖ := by
  have h := costaHaarJacobiClosedRealization_shift_lower_bound s x
  have hi : ((s - costaCompactifiedPotentialSup) * ‖(x : CostaTorusHaarL2)‖) * ‖(x : CostaTorusHaarL2)‖ ≤
      ‖s • (x : CostaTorusHaarL2) - costaHaarJacobiClosedRealization x‖ * ‖(x : CostaTorusHaarL2)‖ := by
    nlinarith [real_inner_le_norm (s • (x : CostaTorusHaarL2) - costaHaarJacobiClosedRealization x)
      (x : CostaTorusHaarL2)]
  by_cases hz : ‖(x : CostaTorusHaarL2)‖ = 0
  · rw [hz, mul_zero]
    exact norm_nonneg _
  · exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp hi


end SteklovLean.Costa
