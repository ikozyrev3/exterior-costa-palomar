module

public import SteklovLean.Costa.FourierContinuousRegularity
public import SteklovLean.Costa.MeanZeroPoissonInverse

@[expose] public section

/-! The actual complex Haar L2 Green kernel and its exact relation to the
normalized real Poisson inverse. Convolution and Schauder bounds are separate. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped ENNReal

def costaPoissonGreenWeight (n : Fin 2 → ℤ) : ℝ := -(costaFourierLaplacianEigenvalue n)⁻¹

lemma costaPoissonGreenWeight_zero : costaPoissonGreenWeight 0 = 0 := by
  simp [costaPoissonGreenWeight, costaFourierLaplacianEigenvalue]


lemma costaPoissonGreenWeight_abs_le_shift (n : Fin 2 → ℤ) :
    |costaPoissonGreenWeight n| ≤ 2 * (1 + costaFourierLaplacianEigenvalue n)⁻¹ := by
  by_cases hn : n = 0
  · subst n; rw [costaPoissonGreenWeight_zero]; simp [costaFourierLaplacianEigenvalue]
  · have hp := costaFourierLaplacianEigenvalue_pos n hn
    have hg := costaFourierLaplacianEigenvalue_gap n hn
    rw [costaPoissonGreenWeight, abs_neg, abs_of_pos (inv_pos.mpr hp)]
    have h : 1 / costaFourierLaplacianEigenvalue n ≤
        2 / (1 + costaFourierLaplacianEigenvalue n) :=
      (div_le_div_iff₀ hp (by positivity)).mpr (by nlinarith)
    simpa only [one_div, div_eq_mul_inv, one_mul] using h

lemma memℓp_costaPoissonGreenWeight :
    Memℓp (fun n : Fin 2 → ℤ ↦ (costaPoissonGreenWeight n : ℂ)) 2 := by
  apply (memℓp_costaFourier_unitShift_inv.const_smul (2 : ℂ)).mono'
  intro n
  have hp : 0 < 1 + costaFourierLaplacianEigenvalue n :=
    add_pos_of_pos_of_nonneg zero_lt_one (costaFourierLaplacianEigenvalue_nonneg n)
  change ‖(costaPoissonGreenWeight n : ℂ)‖ ≤
    ‖(2 : ℂ) • (((1 + costaFourierLaplacianEigenvalue n)⁻¹ : ℝ) : ℂ)‖
  rw [norm_smul, Complex.norm_real, Complex.norm_real]
  simpa only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] using costaPoissonGreenWeight_abs_le_shift n

def costaPoissonGreenWeights : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
  ⟨_, memℓp_costaPoissonGreenWeight⟩

def costaComplexPoissonGreenKernel : CostaTorusComplexHaarL2 :=
  costaHaarComplexFourierBasis.repr.symm costaPoissonGreenWeights

lemma costaComplexPoissonGreenKernel_fourier (n : Fin 2 → ℤ) :
    costaHaarComplexFourierBasis.repr costaComplexPoissonGreenKernel n =
      (costaPoissonGreenWeight n : ℂ) := by
  change costaHaarComplexFourierBasis.repr
    (costaHaarComplexFourierBasis.repr.symm costaPoissonGreenWeights) n = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl


lemma costaMeanZeroPoissonInverse_fourier_zero (f : CostaTorusHaarL2) :
    costaRealHaarFourierCoefficients (costaMeanZeroPoissonInverse f) 0 = 0 := by
  apply Complex.ext
  · exact costaMeanZeroPoissonInverse_mean f
  · exact costaRealHaarFourierCoefficients_zero_im _

lemma costaMeanZeroPoissonInverse_green_multiplier (f : CostaTorusHaarL2) (n : Fin 2 → ℤ) :
    costaRealHaarFourierCoefficients (costaMeanZeroPoissonInverse f) n =
      (costaPoissonGreenWeight n : ℂ) * costaRealHaarFourierCoefficients f n := by
  by_cases hn : n = 0
  · subst n
    rw [costaMeanZeroPoissonInverse_fourier_zero, costaPoissonGreenWeight_zero]
    simp
  · have hN : (costaFourierLaplacianEigenvalue n : ℂ) ≠ 0 := by
      exact_mod_cast (costaFourierLaplacianEigenvalue_pos n hn).ne'
    calc
      _ = (-(costaFourierLaplacianEigenvalue n : ℂ))⁻¹ *
          (-(costaFourierLaplacianEigenvalue n : ℂ) *
            costaRealHaarFourierCoefficients (costaMeanZeroPoissonInverse f) n) := by
        rw [← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hN), one_mul]
      _ = _ := by
        rw [costaMeanZeroPoissonInverse_fourier f n hn]
        simp [costaPoissonGreenWeight]

lemma costaMeanZeroPoissonInverse_green_kernel_reading (f : CostaTorusHaarL2) (n : Fin 2 → ℤ) :
    costaRealHaarFourierCoefficients (costaMeanZeroPoissonInverse f) n =
      costaHaarComplexFourierBasis.repr costaComplexPoissonGreenKernel n *
        costaRealHaarFourierCoefficients f n := by
  rw [costaComplexPoissonGreenKernel_fourier]
  exact costaMeanZeroPoissonInverse_green_multiplier f n


lemma costaComplexPoissonGreenKernel_integrable :
    Integrable costaComplexPoissonGreenKernel costaTorusHaarProbability :=
  MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.memLp costaComplexPoissonGreenKernel)


end SteklovLean.Costa
