module

public import SteklovLean.Costa.PeriodicLogWeakEquation
public import SteklovLean.Costa.PoissonGreenKernel

@[expose] public section

/-! Haar zero-mean normalization of the actual logarithmic Green candidate. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory InnerProductSpace Laplacian Filter

lemma costaCompactScalarLaplacian_integral_zero (u : costaCompactC2ScalarDomain) :
    (∫ q, costaCompactScalarLaplacian u q ∂costaTorusHaarProbability) = 0 := by
  have hz := costaClosedPoisson_zero_mode (costaHaarLaplacianClosedRealization_graph_contains_C2 u)
  have h : costaHaarMean (costaCompactLaplacianHaarL2Operator u) = 0 := by
    change (costaRealHaarFourierCoefficients (costaCompactLaplacianHaarL2Operator u) 0).re = 0
    rw [hz]
    rfl
  change costaHaarMean (costaContinuousToHaarL2 (costaCompactLaplacianContinuousOperator u)) = 0 at h
  rw [costaHaarMean_continuous_integral] at h
  exact h

lemma costaTorusHaar_integrable_mul_continuous (f : CostaParameterTorus → ℝ)
    (hf : Integrable f costaTorusHaarProbability) (g : C(CostaParameterTorus, ℝ)) :
    Integrable (fun q ↦ f q * g q) costaTorusHaarProbability :=
  hf.mul_bdd g.continuous.aestronglyMeasurable (Eventually.of_forall g.norm_coe_le_norm)

def costaTorusNormalizedLogGreen (q : CostaParameterTorus) : ℝ :=
  costaTorusLogGreenCandidate q - ∫ r, costaTorusLogGreenCandidate r ∂costaTorusHaarProbability


lemma costaTorusNormalizedLogGreen_integral :
    (∫ q, costaTorusNormalizedLogGreen q ∂costaTorusHaarProbability) = 0 := by
  change (∫ q, costaTorusLogGreenCandidate q -
    (∫ r, costaTorusLogGreenCandidate r ∂costaTorusHaarProbability) ∂costaTorusHaarProbability) = 0
  rw [integral_sub costaTorusLogGreenCandidate_integrable (integrable_const _), integral_const]
  simp

lemma costaTorusNormalizedLogGreen_weak_laplacian (u : costaCompactC2ScalarDomain) :
    (∫ q, costaTorusNormalizedLogGreen q * costaCompactScalarLaplacian u q ∂costaTorusHaarProbability) =
      u.val 0 - ∫ q, u.val q ∂costaTorusHaarProbability := by
  have hG := costaTorusHaar_integrable_mul_continuous _ costaTorusLogGreenCandidate_integrable
    (costaCompactLaplacianContinuousOperator u)
  have hL : Integrable (fun q ↦ (∫ r, costaTorusLogGreenCandidate r ∂costaTorusHaarProbability) *
      costaCompactScalarLaplacian u q) costaTorusHaarProbability :=
    (costaCompactLaplacianContinuousOperator u).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) |>.const_mul _
  simp only [costaTorusNormalizedLogGreen, sub_mul]
  erw [integral_sub hG hL, integral_const_mul, costaCompactScalarLaplacian_integral_zero,
    mul_zero, sub_zero]
  exact costaTorusLogGreenCandidate_weak_laplacian u

lemma costaCompactScalar_eigenfunction_integral_zero (u : costaCompactC2ScalarDomain)
    (τ : ℝ) (hτ : τ ≠ 0) (hu : ∀ q, costaCompactScalarLaplacian u q = -τ * u.val q) :
    (∫ q, u.val q ∂costaTorusHaarProbability) = 0 := by
  have h := costaCompactScalarLaplacian_integral_zero u
  simp_rw [hu] at h
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hτ)

lemma costaComplexFourierCharacter_at_zero (n : Fin 2 → ℤ) : costaComplexFourierCharacter n 0 = 1 := by
  have h := costaComplexFourierCharacter_lift n 0
  simpa [costaTorusProjection] using h

lemma costaTorusNormalizedLogGreen_cosine_integral (n : Fin 2 → ℤ) :
    (∫ q, costaTorusNormalizedLogGreen q * (costaCompactFourierCosine n).val q ∂costaTorusHaarProbability) =
      costaPoissonGreenWeight n := by
  by_cases hn : n = 0
  · subst n
    have hc (q : CostaParameterTorus) : (costaCompactFourierCosine 0).val q = 1 := by
      simp [costaCompactFourierCosine, costaComplexFourierCharacter_zero]
    simp_rw [hc, mul_one]
    rw [costaTorusNormalizedLogGreen_integral, costaPoissonGreenWeight_zero]
  · have hp := costaFourierLaplacianEigenvalue_pos n hn
    have hm := costaCompactScalar_eigenfunction_integral_zero (costaCompactFourierCosine n)
      (costaFourierLaplacianEigenvalue n) hp.ne' (costaCompactScalarLaplacian_fourierCosine n)
    have h0 : (costaCompactFourierCosine n).val 0 = 1 := by
      change (costaComplexFourierCharacter n 0).re = 1
      rw [costaComplexFourierCharacter_at_zero]
      rfl
    have h := costaTorusNormalizedLogGreen_weak_laplacian (costaCompactFourierCosine n)
    simp_rw [costaCompactScalarLaplacian_fourierCosine] at h
    have he (q : CostaParameterTorus) : costaTorusNormalizedLogGreen q *
        (-costaFourierLaplacianEigenvalue n * (costaCompactFourierCosine n).val q) =
          -costaFourierLaplacianEigenvalue n *
            (costaTorusNormalizedLogGreen q * (costaCompactFourierCosine n).val q) := by ring
    simp_rw [he] at h
    rw [integral_const_mul, hm, h0, sub_zero] at h
    calc
      _ = (-costaFourierLaplacianEigenvalue n)⁻¹ *
          (-costaFourierLaplacianEigenvalue n *
            (∫ q, costaTorusNormalizedLogGreen q * (costaCompactFourierCosine n).val q
              ∂costaTorusHaarProbability)) := by field_simp
      _ = (-costaFourierLaplacianEigenvalue n)⁻¹ := by rw [h, mul_one]
      _ = _ := by simp [costaPoissonGreenWeight]

lemma costaTorusNormalizedLogGreen_sine_integral (n : Fin 2 → ℤ) :
    (∫ q, costaTorusNormalizedLogGreen q * (costaCompactFourierSine n).val q ∂costaTorusHaarProbability) = 0 := by
  by_cases hn : n = 0
  · subst n
    have hc (q : CostaParameterTorus) : (costaCompactFourierSine 0).val q = 0 := by
      simp [costaCompactFourierSine, costaComplexFourierCharacter_zero]
    simp_rw [hc, mul_zero]
    exact integral_zero _ _
  · have hp := costaFourierLaplacianEigenvalue_pos n hn
    have hm := costaCompactScalar_eigenfunction_integral_zero (costaCompactFourierSine n)
      (costaFourierLaplacianEigenvalue n) hp.ne' (costaCompactScalarLaplacian_fourierSine n)
    have h0 : (costaCompactFourierSine n).val 0 = 0 := by
      change (costaComplexFourierCharacter n 0).im = 0
      rw [costaComplexFourierCharacter_at_zero]
      rfl
    have h := costaTorusNormalizedLogGreen_weak_laplacian (costaCompactFourierSine n)
    simp_rw [costaCompactScalarLaplacian_fourierSine] at h
    have he (q : CostaParameterTorus) : costaTorusNormalizedLogGreen q *
        (-costaFourierLaplacianEigenvalue n * (costaCompactFourierSine n).val q) =
          -costaFourierLaplacianEigenvalue n *
            (costaTorusNormalizedLogGreen q * (costaCompactFourierSine n).val q) := by ring
    simp_rw [he] at h
    rw [integral_const_mul, hm, h0, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hp.ne')

end SteklovLean.Costa
