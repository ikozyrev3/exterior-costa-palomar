module

public import SteklovLean.Costa.CompactHolderLinearMap
public import SteklovLean.Costa.FourierCharacterHolder
public import SteklovLean.Costa.FractionalFourierWeights
public import SteklovLean.Costa.InvariantContinuousJacobiInverse

@[expose] public section

/-! Full Holder representatives from actual closed Laplacian Fourier data. -/
noncomputable section
namespace SteklovLean.Costa
open scoped NNReal

def costaFourierCharacterHolder (α : ℝ≥0) (hα : α ≤ 1) (n : Fin 2 → ℤ) :
    CompactHolderSpace (X := CostaParameterTorus) (F := ℂ) α :=
  compactHolderOfMemHolder α (costaComplexFourierCharacter n)
    (costaComplexFourierCharacter_holderWith n α hα).memHolder

lemma costaFourierCharacterHolder_norm_le (α : ℝ≥0) (hα : α ≤ 1) (n : Fin 2 → ℤ) :
    ‖costaFourierCharacterHolder α hα n‖ ≤
      (1 + 2 * (2 : ℝ) ^ (α : ℝ)) *
        (1 + costaFourierLaplacianEigenvalue n) ^ ((α : ℝ) / 2) := by
  have hb : 1 ≤ (1 + costaFourierLaplacianEigenvalue n) ^ ((α : ℝ) / 2) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
      (by have := costaFourierLaplacianEigenvalue_nonneg n; linarith : 1 ≤ 1 + costaFourierLaplacianEigenvalue n)
      (show 0 ≤ (α : ℝ) / 2 by positivity)
  rw [compactHolderSpace_norm_eq]
  apply max_le
  · change ‖costaComplexFourierCharacter n‖ ≤ _
    apply (costaComplexFourierCharacter_norm_le_one n).trans
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (α : ℝ)]
  · have h := (costaComplexFourierCharacter_holderWith n α hα).nnholderNorm_le
    have hh : (nnHolderNorm α (costaComplexFourierCharacter n) : ℝ) ≤
        2 * ‖costaFourierPhase n‖ ^ (α : ℝ) := by exact_mod_cast h
    apply hh.trans
    have hP := mul_le_mul_of_nonneg_left (costaFourierPhase_rpow_le_weight n α) (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith

def costaHolderFourierTerm (α : ℝ≥0) (hα : α ≤ 1) (u : CostaTorusHaarL2) (n : Fin 2 → ℤ) :
    CompactHolderSpace (X := CostaParameterTorus) (F := ℂ) α :=
  compactHolderPost α (ContinuousLinearMap.mul ℝ ℂ (costaRealHaarFourierCoefficients u n))
    (costaFourierCharacterHolder α hα n)

lemma costaHolderFourierTerm_norm_le (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaTorusHaarL2) (n : Fin 2 → ℤ) :
    ‖costaHolderFourierTerm α hα u n‖ ≤
      (1 + 2 * (2 : ℝ) ^ (α : ℝ)) * (‖costaRealHaarFourierCoefficients u n‖ *
        (1 + costaFourierLaplacianEigenvalue n) ^ ((α : ℝ) / 2)) := by
  have h := compactHolderPost_norm_le α
    (ContinuousLinearMap.mul ℝ ℂ (costaRealHaarFourierCoefficients u n)) (costaFourierCharacterHolder α hα n)
  have hm := mul_le_mul_of_nonneg_right
    (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ (costaRealHaarFourierCoefficients u n))
    (norm_nonneg (costaFourierCharacterHolder α hα n))
  apply (h.trans hm).trans
  have hn := mul_le_mul_of_nonneg_left (costaFourierCharacterHolder_norm_le α hα n)
    (norm_nonneg (costaRealHaarFourierCoefficients u n))
  simpa only [mul_assoc, mul_left_comm] using hn

lemma summable_costaHolderFourierTerm (α : ℝ≥0) (hα : α < 1)
    (u : CostaTorusHaarL2) (hu : u ∈ costaHaarLaplacianClosedRealization.domain) :
    Summable (costaHolderFourierTerm α hα.le u) := by
  apply Summable.of_norm_bounded
    ((summable_costaClosedDomain_fractional_coefficients (α : ℝ)
      (by exact_mod_cast hα) u hu).mul_left (1 + 2 * (2 : ℝ) ^ (α : ℝ)))
  exact costaHolderFourierTerm_norm_le α hα.le u

def costaClosedDomainComplexHolderRepresentative (α : ℝ≥0) (hα : α < 1)
    (u : CostaTorusHaarL2) : CompactHolderSpace (X := CostaParameterTorus) (F := ℂ) α :=
  ∑' n, costaHolderFourierTerm α hα.le u n

lemma costaClosedDomainComplexHolderRepresentative_toContinuous (α : ℝ≥0) (hα : α < 1)
    (u : CostaTorusHaarL2) (hu : u ∈ costaHaarLaplacianClosedRealization.domain) :
    compactHolderToContinuous α (costaClosedDomainComplexHolderRepresentative α hα u) =
      costaClosedDomainComplexRepresentative u := by
  have h := (compactHolderToContinuous (X := CostaParameterTorus) (F := ℂ) α).map_tsum
    (summable_costaHolderFourierTerm α hα u hu)
  exact h.trans (tsum_congr (fun n ↦ by apply ContinuousMap.ext; intro q; rfl))

def costaClosedDomainHolderRepresentative (α : ℝ≥0) (hα : α < 1) (u : CostaTorusHaarL2) :
    CostaCompactHolderTarget α :=
  compactHolderPost α Complex.reCLM (costaClosedDomainComplexHolderRepresentative α hα u)

lemma costaClosedDomainHolderRepresentative_toContinuous (α : ℝ≥0) (hα : α < 1)
    (u : CostaTorusHaarL2) (hu : u ∈ costaHaarLaplacianClosedRealization.domain) :
    costaHolderTargetToContinuous α (costaClosedDomainHolderRepresentative α hα u) =
      costaClosedDomainContinuousRepresentative u := by
  apply ContinuousMap.ext
  intro q
  have h := congrArg (fun f : C(CostaParameterTorus, ℂ) ↦ (f q).re)
    (costaClosedDomainComplexHolderRepresentative_toContinuous α hα u hu)
  exact h

lemma costaClosedDomainContinuousRepresentative_memHolder (α : ℝ≥0) (hα : α < 1)
    (u : CostaTorusHaarL2) (hu : u ∈ costaHaarLaplacianClosedRealization.domain) :
    MemHolder α (costaClosedDomainContinuousRepresentative u) := by
  have h := compactHolderSpace_memHolder α (costaClosedDomainHolderRepresentative α hα u)
  change MemHolder α (costaHolderTargetToContinuous α (costaClosedDomainHolderRepresentative α hα u)) at h
  rw [costaClosedDomainHolderRepresentative_toContinuous α hα u hu] at h
  exact h


lemma costaInvariantContinuousJacobiInverse_memHolder (hN : CostaNoEquivariantKernel)
    (α : ℝ≥0) (hα : α < 1) (f : CostaTorusHaarL2) :
    MemHolder α (costaInvariantContinuousJacobiInverse hN f) := by
  obtain ⟨u, hu, _⟩ := costaInvariantJacobiInverse_solves_projected hN f
  have hD : costaInvariantJacobiInverse hN f ∈ costaHaarLaplacianClosedRealization.domain := by
    rw [← costaHaarJacobiClosedRealization_domain_eq_laplacian]
    exact hu ▸ u.property
  have he : costaInvariantContinuousJacobiInverse hN f =
      costaClosedDomainContinuousRepresentative (costaInvariantJacobiInverse hN f) := by
    apply costaContinuousToHaarL2_injective
    exact (costaInvariantContinuousJacobiInverse_toLp hN f).trans
      (costaClosedDomainContinuousRepresentative_toLp _ hD).symm
  rw [he]
  exact costaClosedDomainContinuousRepresentative_memHolder α hα _ hD


end SteklovLean.Costa
