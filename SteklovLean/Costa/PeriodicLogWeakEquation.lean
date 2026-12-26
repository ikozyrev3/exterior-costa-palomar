module

public import SteklovLean.Costa.PeriodicLogCorrection
public import SteklovLean.Costa.PlaneLogUnrestrictedTests
public import SteklovLean.Costa.TorusHaarPairings

@[expose] public section

/-! The genuine Haar weak Laplacian identity for the periodic logarithmic parametrix. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory InnerProductSpace Laplacian

lemma costaTorusLocalLogPotential_laplacian_test_integrable (u : costaCompactC2ScalarDomain) :
    Integrable (fun q ↦ costaTorusLocalLogPotential q * costaCompactScalarLaplacian u q)
      costaTorusHaarProbability := by
  apply costaTorusPeriodization_integrable_pair_small_support _
    (fun z hz ↦ costaPlaneLocalizedLogPotential_zero_outside z hz.le)
  have h := costaPlaneLocalizedLogPotential_mul_continuous_integrable _
    (continuous_costaCompactScalarCoverLaplacian u)
  simpa only [costaCompactScalarLaplacian_lift] using h

lemma costaTorusLocalLogResidual_test_integrable (u : costaCompactC2ScalarDomain) :
    Integrable (fun q ↦ costaTorusLocalLogResidual q * u.val q) costaTorusHaarProbability := by
  apply costaTorusPeriodization_integrable_pair_small_support _ costaPlaneLogResidual_zero_outside
  exact costaPlaneLogResidual_mul_continuous_integrable _ (contDiff_costaCompactC2Cover u).continuous

lemma costaTorusLocalLogPotential_laplacian_pairing (u : costaCompactC2ScalarDomain) :
    (∫ q, costaTorusLocalLogPotential q * costaCompactScalarLaplacian u q ∂costaTorusHaarProbability) =
      ∫ z : ℂ, costaPlaneLocalizedLogPotential z * laplacian (u.val ∘ costaTorusProjection) z := by
  have h := costaTorusPeriodization_integral_pair_small_support costaPlaneLocalizedLogPotential
    (fun z hz ↦ costaPlaneLocalizedLogPotential_zero_outside z hz.le) (costaCompactScalarLaplacian u)
  simpa only [costaTorusLocalLogPotential, costaCompactScalarLaplacian_lift] using h

lemma costaTorusLocalLogResidual_test_pairing (u : costaCompactC2ScalarDomain) :
    (∫ q, costaTorusLocalLogResidual q * u.val q ∂costaTorusHaarProbability) =
      ∫ z : ℂ, costaPlaneLogResidual z * (u.val ∘ costaTorusProjection) z :=
  costaTorusPeriodization_integral_pair_small_support costaPlaneLogResidual
    costaPlaneLogResidual_zero_outside u.val

lemma costaTorusLocalLogPotential_weak_laplacian (u : costaCompactC2ScalarDomain) :
    (∫ q, costaTorusLocalLogPotential q * costaCompactScalarLaplacian u q ∂costaTorusHaarProbability) =
      u.val 0 + ∫ q, costaTorusLocalLogResidual q * u.val q ∂costaTorusHaarProbability := by
  rw [costaTorusLocalLogPotential_laplacian_pairing, costaTorusLocalLogResidual_test_pairing]
  have h := costaPlaneLocalizedLogPotential_unrestricted_test (u.val ∘ costaTorusProjection)
    (contDiff_costaCompactC2Cover u)
  simpa only [Function.comp_apply, costaTorusProjection, QuotientAddGroup.mk_zero] using h

lemma costaTorusLogCorrectionContinuous_weak_laplacian (u : costaCompactC2ScalarDomain) :
    (∫ q, costaTorusLogCorrectionContinuous q * costaCompactScalarLaplacian u q ∂costaTorusHaarProbability) =
      ∫ q, costaTorusLogCorrectionForcing q * u.val q ∂costaTorusHaarProbability := by
  obtain ⟨v, hv⟩ := (costaHaarLaplacianClosedRealization.mem_graph_iff').mp
    costaTorusLogCorrection_closed_graph
  obtain ⟨w, hw⟩ := (costaHaarLaplacianClosedRealization.mem_graph_iff').mp
    (costaHaarLaplacianClosedRealization_graph_contains_C2 u)
  have h := costaHaarLaplacianClosedRealization_formal_symmetric v w
  have hv0 := congrArg Prod.fst hv
  have hv1 := congrArg Prod.snd hv
  have hw0 := congrArg Prod.fst hw
  have hw1 := congrArg Prod.snd hw
  dsimp only at hv0 hv1 hw0 hw1
  rw [hv0, hv1, hw0, hw1] at h
  change inner ℝ (costaContinuousToHaarL2 costaTorusLogCorrectionForcing)
      (costaContinuousToHaarL2 (costaCompactC2ContinuousInclusion u)) =
    inner ℝ costaTorusLogCorrection (costaContinuousToHaarL2 (costaCompactLaplacianContinuousOperator u)) at h
  rw [← costaTorusLogCorrectionContinuous_toLp, costaContinuousToHaarL2_inner,
    costaContinuousToHaarL2_inner] at h
  exact h.symm

def costaTorusLogGreenCandidate (q : CostaParameterTorus) : ℝ :=
  costaTorusLocalLogPotential q + costaTorusLogCorrectionContinuous q

lemma costaTorusLogGreenCandidate_integrable :
    Integrable costaTorusLogGreenCandidate costaTorusHaarProbability :=
  costaTorusLocalLogPotential_integrable.add
    (costaTorusLogCorrectionContinuous.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

lemma costaTorusLogGreenCandidate_weak_laplacian (u : costaCompactC2ScalarDomain) :
    (∫ q, costaTorusLogGreenCandidate q * costaCompactScalarLaplacian u q ∂costaTorusHaarProbability) =
      u.val 0 - ∫ q, u.val q ∂costaTorusHaarProbability := by
  have hC : Integrable (fun q ↦ costaTorusLogCorrectionContinuous q * costaCompactScalarLaplacian u q)
      costaTorusHaarProbability :=
    (costaTorusLogCorrectionContinuous.continuous.mul (continuous_costaCompactScalarLaplacian u)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu : Integrable u.val costaTorusHaarProbability :=
    (costaCompactC2ContinuousInclusion u).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hf : (∫ q, costaTorusLogCorrectionForcing q * u.val q ∂costaTorusHaarProbability) =
      -(∫ q, u.val q ∂costaTorusHaarProbability) -
        ∫ q, costaTorusLocalLogResidual q * u.val q ∂costaTorusHaarProbability := by
    change (∫ q, (-1 - costaTorusLocalLogResidual q) * u.val q ∂costaTorusHaarProbability) = _
    simp_rw [sub_mul, neg_one_mul]
    erw [integral_sub hu.neg (costaTorusLocalLogResidual_test_integrable u), integral_neg]
  have hs : (∫ q, costaTorusLogGreenCandidate q * costaCompactScalarLaplacian u q ∂costaTorusHaarProbability) =
      (∫ q, costaTorusLocalLogPotential q * costaCompactScalarLaplacian u q ∂costaTorusHaarProbability) +
        ∫ q, costaTorusLogCorrectionContinuous q * costaCompactScalarLaplacian u q ∂costaTorusHaarProbability := by
    simp only [costaTorusLogGreenCandidate, add_mul]
    exact integral_add (costaTorusLocalLogPotential_laplacian_test_integrable u) hC
  rw [hs, costaTorusLocalLogPotential_weak_laplacian,
    costaTorusLogCorrectionContinuous_weak_laplacian, hf]
  ring

end SteklovLean.Costa
