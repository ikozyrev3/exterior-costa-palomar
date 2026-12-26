module

public import SteklovLean.Costa.ClosedPotentialBootstrap
public import SteklovLean.Costa.FourierCharacterDerivativeBounds

@[expose] public section

/-! Actual intrinsic C2 representatives from the iterated true closed
Laplacian domain, including the genuine closed Jacobi kernel. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold MeasureTheory
open scoped Topology ContDiff ENNReal

lemma summable_costaClosed_second_derivative_weight
    (u : costaHaarLaplacianClosedRealization.domain)
    (hD : costaHaarLaplacianClosedRealization u ∈ costaHaarLaplacianClosedRealization.domain) :
    Summable (fun n ↦ (1 + 2 * costaFourierLaplacianEigenvalue n) *
      ‖costaRealHaarFourierCoefficients (u : CostaTorusHaarL2) n‖) := by
  have h0 := summable_norm_costaRealHaarFourierCoefficients (u : CostaTorusHaarL2) u.property
  have h1 := summable_norm_costaRealHaarFourierCoefficients (costaHaarLaplacianClosedRealization u) hD
  have he (n : Fin 2 → ℤ) :
      ‖costaRealHaarFourierCoefficients (costaHaarLaplacianClosedRealization u) n‖ =
      costaFourierLaplacianEigenvalue n * ‖costaRealHaarFourierCoefficients (u : CostaTorusHaarL2) n‖ := by
    rw [costaHaarLaplacianClosed_fourierCoefficients, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (costaFourierLaplacianEigenvalue_nonneg n)]
  have h1' := h1.congr he
  apply (h0.add (h1'.mul_left 2)).congr
  intro n
  ring

lemma costaClosedDomainComplexRepresentative_cover_tsum (f : CostaTorusHaarL2)
    (hf : f ∈ costaHaarLaplacianClosedRealization.domain) (z : ℂ) :
    costaClosedDomainComplexRepresentative f (costaTorusProjection z) =
      ∑' n, costaRealHaarFourierCoefficients f n •
        costaComplexFourierCharacter n (costaTorusProjection z) := by
  have h := (ContinuousMap.evalCLM (R := ℂ) (costaTorusProjection z)).map_tsum
    (summable_costaContinuousFourierSeries f hf)
  simpa only [costaClosedDomainComplexRepresentative, ContinuousMap.evalCLM_apply,
    ContinuousMap.smul_apply] using! h

lemma contDiff_costaClosedDomainComplexRepresentative_cover
    (u : costaHaarLaplacianClosedRealization.domain)
    (hD : costaHaarLaplacianClosedRealization u ∈ costaHaarLaplacianClosedRealization.domain) :
    ContDiff ℝ 2 (costaClosedDomainComplexRepresentative (u : CostaTorusHaarL2) ∘ costaTorusProjection) := by
  have hs := summable_costaClosed_second_derivative_weight u hD
  have hc : ContDiff ℝ 2 (fun z ↦ ∑' n,
      costaRealHaarFourierCoefficients (u : CostaTorusHaarL2) n •
        costaComplexFourierCharacter n (costaTorusProjection z)) := by
    apply contDiff_tsum (𝕜 := ℝ) (N := 2)
      (v := fun _ n ↦ (1 + 2 * costaFourierLaplacianEigenvalue n) *
        ‖costaRealHaarFourierCoefficients (u : CostaTorusHaarL2) n‖)
    · intro n
      exact ((contDiff_costaComplexFourierCharacter_cover n).of_le (by norm_num)).const_smul _
    · intro k hk
      exact hs
    · intro k n z hk
      exact norm_iteratedFDeriv_smul_costaFourier_cover _ n k hk z
  have he : (costaClosedDomainComplexRepresentative (u : CostaTorusHaarL2) ∘ costaTorusProjection) =
      fun z ↦ ∑' n, costaRealHaarFourierCoefficients (u : CostaTorusHaarL2) n •
        costaComplexFourierCharacter n (costaTorusProjection z) :=
    funext (costaClosedDomainComplexRepresentative_cover_tsum _ u.property)
  rwa [he]

lemma contDiff_costaClosedDomainContinuousRepresentative_cover
    (u : costaHaarLaplacianClosedRealization.domain)
    (hD : costaHaarLaplacianClosedRealization u ∈ costaHaarLaplacianClosedRealization.domain) :
    ContDiff ℝ 2 (costaClosedDomainContinuousRepresentative (u : CostaTorusHaarL2) ∘ costaTorusProjection) :=
  Complex.reCLM.contDiff.comp (contDiff_costaClosedDomainComplexRepresentative_cover u hD)

lemma contMDiff_costaClosedDomainContinuousRepresentative
    (u : costaHaarLaplacianClosedRealization.domain)
    (hD : costaHaarLaplacianClosedRealization u ∈ costaHaarLaplacianClosedRealization.domain) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 (costaClosedDomainContinuousRepresentative (u : CostaTorusHaarL2)) := by
  intro q
  apply contMDiffAt_iff.mpr
  refine ⟨(costaClosedDomainContinuousRepresentative (u : CostaTorusHaarL2)).continuous.continuousAt, ?_⟩
  have h := (contDiff_costaClosedDomainContinuousRepresentative_cover u hD).contDiffAt (x := Quotient.out q)
  apply ContDiffAt.contDiffWithinAt
  convert! h using 1
  · funext w
    change costaClosedDomainContinuousRepresentative (u : CostaTorusHaarL2) ((costaTorusChart q).symm w) = _
    rw [costaTorusChart_symm]
    rfl
  · exact costaTorusChart_apply q

lemma costaIteratedLaplacianDomain_C2Representative
    (u : costaHaarLaplacianClosedRealization.domain)
    (hD : costaHaarLaplacianClosedRealization u ∈ costaHaarLaplacianClosedRealization.domain) :
    ∃ v : costaCompactC2ScalarDomain, costaCompactC2ToHaarL2 v = (u : CostaTorusHaarL2) := by
  refine ⟨⟨costaClosedDomainContinuousRepresentative (u : CostaTorusHaarL2),
    contMDiff_costaClosedDomainContinuousRepresentative u hD⟩, ?_⟩
  exact costaClosedDomainContinuousRepresentative_toLp _ u.property

lemma costaHaarJacobiClosed_kernel_C2Representative {f : CostaTorusHaarL2}
    (hJ : (f, 0) ∈ costaHaarJacobiClosedRealization.graph) :
    ∃ v : costaCompactC2ScalarDomain, costaCompactC2ToHaarL2 v = f := by
  obtain ⟨u, hu, hD⟩ := costaHaarJacobiClosed_kernel_laplacian_in_domain hJ
  obtain ⟨v, hv⟩ := costaIteratedLaplacianDomain_C2Representative u hD
  exact ⟨v, hv.trans hu⟩

lemma costaHaarJacobiClosed_graph_contains_C2 (u : costaCompactC2ScalarDomain) :
    (costaCompactC2ToHaarL2 u, costaCompactJacobiHaarL2Operator u) ∈
      costaHaarJacobiClosedRealization.graph := by
  rw [← costaHaarJacobiClosedRealization_graph]
  apply costaHaarJacobiC2Realization.graph.le_topologicalClosure
  exact (costaHaarJacobiC2Realization_mem_graph_iff _ _).mpr ⟨u, rfl, rfl⟩

lemma costaHaarJacobiClosed_kernel_iff_C2 (f : CostaTorusHaarL2) :
    (f, 0) ∈ costaHaarJacobiClosedRealization.graph ↔
      ∃ u : costaCompactC2ScalarDomain,
        costaCompactC2ToHaarL2 u = f ∧ costaCompactJacobiHaarL2Operator u = 0 := by
  constructor
  · intro hJ
    obtain ⟨u, hu⟩ := costaHaarJacobiClosed_kernel_C2Representative hJ
    exact ⟨u, hu, costaHaarJacobiClosedRealization.mem_graph_snd_inj
      (costaHaarJacobiClosed_graph_contains_C2 u) hJ hu⟩
  · rintro ⟨u, hu, hJ⟩
    simpa only [hu, hJ] using costaHaarJacobiClosed_graph_contains_C2 u

lemma costaHaarJacobiClosed_equivariant_kernel_zero (hN : CostaNoEquivariantKernel)
    {f : CostaTorusHaarL2} (hf : f ∈ costaHaarL2Invariants)
    (hJ : (f, 0) ∈ costaHaarJacobiClosedRealization.graph) : f = 0 := by
  obtain ⟨u, hu, hJu⟩ := (costaHaarJacobiClosed_kernel_iff_C2 f).mp hJ
  have hInv : costaCompactC2ToHaarL2 u ∈ costaHaarL2Invariants := by rwa [hu]
  have he := (costaCompactC2ToHaarL2_mem_invariants_iff u).mp hInv
  have hu0 : u = 0 := Subtype.ext
    (costaCompactJacobiHaarL2Operator_equivariant_kernel_zero hN u he hJu)
  rw [← hu, hu0, map_zero]

end SteklovLean.Costa
