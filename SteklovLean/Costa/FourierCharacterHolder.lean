module

public import SteklovLean.Costa.CompactHolderSourceLipschitz
public import SteklovLean.Costa.FourierCharacterDerivativeBounds
public import SteklovLean.Costa.HolderFourierDifferences

@[expose] public section

/-! Full two-point Holder estimates for the actual torus Fourier characters. -/
noncomputable section
namespace SteklovLean.Costa
open scoped NNReal

lemma boundedUnitLipschitz_holder {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    (f : X → F) (C : ℝ≥0) (hL : LipschitzWith C f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (α : ℝ≥0) (hα : α ≤ 1) :
    HolderWith ⟨2 * (C : ℝ) ^ (α : ℝ), by positivity⟩ α f := by
  apply compactHolderWith_of_dist_bound
  intro x y
  have hd := hL.dist_le_mul x y
  have ht : 0 ≤ (C : ℝ) * dist x y := mul_nonneg C.coe_nonneg dist_nonneg
  change dist (f x) (f y) ≤ (2 * (C : ℝ) ^ (α : ℝ)) * dist x y ^ (α : ℝ)
  by_cases hz : (C : ℝ) * dist x y = 0
  · exact (hd.trans_eq hz).trans (by positivity)
  have hp : 0 < (C : ℝ) * dist x y := lt_of_le_of_ne ht (Ne.symm hz)
  have he : 2 * ((C : ℝ) * dist x y) ^ (α : ℝ) =
      (2 * (C : ℝ) ^ (α : ℝ)) * dist x y ^ (α : ℝ) := by
    rw [Real.mul_rpow C.coe_nonneg dist_nonneg]
    ring
  rw [← he]
  by_cases hs : (C : ℝ) * dist x y ≤ 1
  · have hpow : (C : ℝ) * dist x y ≤ ((C : ℝ) * dist x y) ^ (α : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hs
        (show (α : ℝ) ≤ 1 by exact_mod_cast hα)
    exact (hd.trans hpow).trans (by nlinarith [Real.rpow_nonneg ht (α : ℝ)])
  · have hpow : 1 ≤ ((C : ℝ) * dist x y) ^ (α : ℝ) := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
        (le_of_not_ge hs) α.coe_nonneg
    have hd2 : dist (f x) (f y) ≤ 2 :=
      (dist_le_norm_add_norm _ _).trans (by linarith [hb x, hb y])
    exact hd2.trans (by linarith)

lemma costaComplexFourierCharacter_lipschitz (n : Fin 2 → ℤ) :
    LipschitzWith ‖costaFourierPhase n‖₊ (costaComplexFourierCharacter n) := by
  apply costaTorus_lipschitz_of_cover
  apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
  · exact (contDiff_costaComplexFourierCharacter_cover n).differentiable (by simp)
  · intro z
    have he : fderiv ℝ (costaComplexFourierCharacter n ∘ costaTorusProjection) z =
        costaComplexFourierCharacter n (costaTorusProjection z) • costaFourierPhase n := by
      rw [costaComplexFourierCharacter_cover_exp, fderiv_exp_realLinear,
        costaComplexFourierCharacter_phase]
    change ‖fderiv ℝ (costaComplexFourierCharacter n ∘ costaTorusProjection) z‖₊ ≤ _
    rw [he]
    have h : ‖costaComplexFourierCharacter n (costaTorusProjection z) • costaFourierPhase n‖ ≤
        ‖costaFourierPhase n‖ := by rw [norm_smul, costaComplexFourierCharacter_norm, one_mul]
    exact_mod_cast h

lemma costaComplexFourierCharacter_holderWith (n : Fin 2 → ℤ) (α : ℝ≥0) (hα : α ≤ 1) :
    HolderWith ⟨2 * ‖costaFourierPhase n‖ ^ (α : ℝ), by positivity⟩ α
      (costaComplexFourierCharacter n) :=
  boundedUnitLipschitz_holder _ _ (costaComplexFourierCharacter_lipschitz n)
    (fun q ↦ (costaComplexFourierCharacter_norm n q).le) α hα

lemma costaFourierPhase_norm_le_sqrt_weight (n : Fin 2 → ℤ) :
    ‖costaFourierPhase n‖ ≤ 2 * Real.sqrt (1 + costaFourierLaplacianEigenvalue n) := by
  have he := costaFourierLaplacianEigenvalue_nonneg n
  have hs := Real.sq_sqrt (show 0 ≤ 1 + costaFourierLaplacianEigenvalue n by positivity)
  have hn := costaFourierPhase_norm_sq_le n
  have hp := Real.sqrt_nonneg (1 + costaFourierLaplacianEigenvalue n)
  nlinarith [norm_nonneg (costaFourierPhase n)]

lemma costaFourierPhase_rpow_le_weight (n : Fin 2 → ℤ) (α : ℝ≥0) :
    ‖costaFourierPhase n‖ ^ (α : ℝ) ≤
      (2 : ℝ) ^ (α : ℝ) * (1 + costaFourierLaplacianEigenvalue n) ^ ((α : ℝ) / 2) := by
  have hb : 0 ≤ 1 + costaFourierLaplacianEigenvalue n := by
    have := costaFourierLaplacianEigenvalue_nonneg n
    positivity
  have h := Real.rpow_le_rpow (norm_nonneg _) (costaFourierPhase_norm_le_sqrt_weight n) α.coe_nonneg
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hb] at h
  simpa only [show (1 / 2 : ℝ) * (α : ℝ) = (α : ℝ) / 2 by ring] using h


end SteklovLean.Costa
