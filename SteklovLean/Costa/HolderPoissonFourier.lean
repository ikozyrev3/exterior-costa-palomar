module

public import SteklovLean.Costa.CompactHolderBanach
public import SteklovLean.Costa.HolderFourierDecay
public import SteklovLean.Costa.HolderFourierDifferences

@[expose] public section

/-! Genuine closed Poisson equations gain two Fourier orders. These individual
coefficient estimates do not assert Schauder regularity. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped NNReal

lemma costaFourierLaplacianEigenvalue_max_frequency_lower (n : Fin 2 → ℤ) :
    (2 * Real.pi) ^ 2 * costaFourierMaxFrequency n ^ 2 ≤ costaFourierLaplacianEigenvalue n := by
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg (2 * Real.pi))
  change (max |(n 0 : ℝ)| |(n 1 : ℝ)|) ^ 2 ≤ (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2
  by_cases hc : |(n 1 : ℝ)| ≤ |(n 0 : ℝ)|
  · rw [max_eq_left hc, sq_abs]
    nlinarith [sq_nonneg (n 1 : ℝ)]
  · rw [max_eq_right (le_of_not_ge hc), sq_abs]
    nlinarith [sq_nonneg (n 0 : ℝ)]

lemma costaFourierLaplacianEigenvalue_pos (n : Fin 2 → ℤ) (hn : n ≠ 0) :
    0 < costaFourierLaplacianEigenvalue n := by
  have hm := costaFourierMaxFrequency_pos n hn
  have hp : 0 < (2 * Real.pi) ^ 2 * costaFourierMaxFrequency n ^ 2 :=
    mul_pos (sq_pos_of_pos (mul_pos (by norm_num) Real.pi_pos)) (sq_pos_of_pos hm)
  exact hp.trans_le (costaFourierLaplacianEigenvalue_max_frequency_lower n)

lemma costaClosedPoisson_fourier_norm {u g : CostaTorusHaarL2}
    (h : (u, g) ∈ costaHaarLaplacianClosedRealization.graph) (n : Fin 2 → ℤ) :
    ‖costaRealHaarFourierCoefficients g n‖ =
      costaFourierLaplacianEigenvalue n * ‖costaRealHaarFourierCoefficients u n‖ := by
  have he := (costaHaarLaplacianClosed_mem_graph_iff_fourier u g).mp h n
  rw [he, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (costaFourierLaplacianEigenvalue_nonneg n)]


lemma costaClosedPoisson_zero_mode {u g : CostaTorusHaarL2}
    (h : (u, g) ∈ costaHaarLaplacianClosedRealization.graph) :
    costaRealHaarFourierCoefficients g 0 = 0 := by
  have he := (costaHaarLaplacianClosed_mem_graph_iff_fourier u g).mp h 0
  simpa only [costaFourierLaplacianEigenvalue, Pi.zero_apply, Int.cast_zero,
    zero_pow (by norm_num : 2 ≠ 0), zero_add, mul_zero, Complex.ofReal_zero,
    neg_zero, zero_mul] using he


lemma costaComplexFourierCharacter_zero (q : CostaParameterTorus) :
    costaComplexFourierCharacter 0 q = 1 := by
  refine Quotient.inductionOn q ?_
  intro z
  change costaComplexFourierCharacter 0 (costaTorusProjection z) = 1
  rw [costaComplexFourierCharacter_phase]
  simp [costaFourierPhase]

lemma costaContinuousFourierIntegral_zero (f : C(CostaParameterTorus, ℝ)) :
    costaContinuousFourierIntegral 0 f = ∫ q, (f q : ℂ) ∂costaTorusHaarProbability := by
  simp only [costaContinuousFourierIntegral, costaComplexFourierCharacter_zero, map_one, one_mul]

lemma costaHolderPoisson_integral_zero {u : CostaTorusHaarL2} (α : ℝ≥0)
    (f : CostaCompactHolderTarget α)
    (h : (u, costaHolderTargetToHaarL2 α f) ∈ costaHaarLaplacianClosedRealization.graph) :
    ∫ q, costaHolderTargetToContinuous α f q ∂costaTorusHaarProbability = 0 := by
  let g := costaHolderTargetToContinuous α f
  have he : (∫ q, (g q : ℂ) ∂costaTorusHaarProbability) = 0 := by
    exact (costaContinuousFourierIntegral_zero g).symm.trans
      ((costaContinuousFourierIntegral_actual 0 g).trans (costaClosedPoisson_zero_mode h))
  have hint : Integrable (fun q ↦ (g q : ℂ)) costaTorusHaarProbability := by
    simpa only [costaComplexFourierCharacter_zero, map_one, one_mul, zero_add] using
      costaFourierShiftIntegrand_integrable 0 g 0
  have hr := congrArg Complex.re he
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint] at hr
  simpa only [Complex.reCLM_apply, Complex.ofReal_re, Complex.zero_re] using hr

end SteklovLean.Costa
