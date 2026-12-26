module

public import SteklovLean.Costa.NormalizedLogGreenCandidate
public import SteklovLean.Costa.PlaneLogSquareIntegrability

@[expose] public section

/-! Identification of the actual normalized logarithmic Green representative with the Haar Fourier kernel. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

lemma costaTorusLogGreenCandidate_memLp_two :
    MemLp costaTorusLogGreenCandidate 2 costaTorusHaarProbability := by
  have h := costaTorusLocalLogPotential_memLp_two.add
    (ContinuousMap.memLp (p := 2) costaTorusHaarProbability ℝ costaTorusLogCorrectionContinuous)
  exact h

lemma costaTorusNormalizedLogGreen_memLp_two :
    MemLp costaTorusNormalizedLogGreen 2 costaTorusHaarProbability :=
  costaTorusLogGreenCandidate_memLp_two.sub (memLp_const _)

def costaTorusNormalizedLogGreenL2 : CostaTorusHaarL2 :=
  costaTorusNormalizedLogGreen_memLp_two.toLp costaTorusNormalizedLogGreen

lemma costaTorusNormalizedLogGreenL2_ae :
    costaTorusNormalizedLogGreenL2 =ᵐ[costaTorusHaarProbability] costaTorusNormalizedLogGreen :=
  costaTorusNormalizedLogGreen_memLp_two.coeFn_toLp

lemma costaTorusNormalizedLogGreenL2_cosine (n : Fin 2 → ℤ) :
    inner ℝ (costaHaarFourierCosine n) costaTorusNormalizedLogGreenL2 = costaPoissonGreenWeight n := by
  rw [L2.inner_def]
  have he : (∫ q, inner ℝ (costaHaarFourierCosine n q) (costaTorusNormalizedLogGreenL2 q)
      ∂costaTorusHaarProbability) =
      ∫ q, costaTorusNormalizedLogGreen q * (costaCompactFourierCosine n).val q
        ∂costaTorusHaarProbability := by
    apply integral_congr_ae
    filter_upwards [costaTorusNormalizedLogGreenL2_ae, costaHaarFourierCosine_ae n] with q hG hC
    simp only [Real.inner_apply, hG, hC, costaCompactFourierCosine]
    ring
  rw [he]
  exact costaTorusNormalizedLogGreen_cosine_integral n

lemma costaTorusNormalizedLogGreenL2_sine (n : Fin 2 → ℤ) :
    inner ℝ (costaHaarFourierSine n) costaTorusNormalizedLogGreenL2 = 0 := by
  rw [L2.inner_def]
  have he : (∫ q, inner ℝ (costaHaarFourierSine n q) (costaTorusNormalizedLogGreenL2 q)
      ∂costaTorusHaarProbability) =
      ∫ q, costaTorusNormalizedLogGreen q * (costaCompactFourierSine n).val q
        ∂costaTorusHaarProbability := by
    apply integral_congr_ae
    filter_upwards [costaTorusNormalizedLogGreenL2_ae, costaHaarFourierSine_ae n] with q hG hS
    simp only [Real.inner_apply, hG, hS, costaCompactFourierSine]
    ring
  rw [he]
  exact costaTorusNormalizedLogGreen_sine_integral n

lemma costaTorusNormalizedLogGreenL2_fourier (n : Fin 2 → ℤ) :
    costaRealHaarFourierCoefficients costaTorusNormalizedLogGreenL2 n = (costaPoissonGreenWeight n : ℂ) := by
  apply Complex.ext
  · rw [costaRealHaarFourierCoefficients_re, costaTorusNormalizedLogGreenL2_cosine]
    rfl
  · rw [costaRealHaarFourierCoefficients_im, costaTorusNormalizedLogGreenL2_sine, neg_zero]
    rfl

lemma costaTorusNormalizedLogGreenL2_eq_FourierKernel :
    costaHaarL2Complexification costaTorusNormalizedLogGreenL2 = costaComplexPoissonGreenKernel := by
  apply costaHaarComplexFourierBasis.repr.injective
  apply lp.ext
  funext n
  change costaRealHaarFourierCoefficients costaTorusNormalizedLogGreenL2 n =
    costaHaarComplexFourierBasis.repr costaComplexPoissonGreenKernel n
  rw [costaTorusNormalizedLogGreenL2_fourier, costaComplexPoissonGreenKernel_fourier]

lemma costaComplexPoissonGreenKernel_log_representative_ae :
    costaComplexPoissonGreenKernel =ᵐ[costaTorusHaarProbability]
      (fun q ↦ (costaTorusNormalizedLogGreen q : ℂ)) := by
  rw [← costaTorusNormalizedLogGreenL2_eq_FourierKernel]
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL costaTorusNormalizedLogGreenL2,
    costaTorusNormalizedLogGreenL2_ae] with q hC hG
  change costaHaarL2Complexification costaTorusNormalizedLogGreenL2 q =
    (costaTorusNormalizedLogGreenL2 q : ℂ) at hC
  rw [hC, hG]


end SteklovLean.Costa
