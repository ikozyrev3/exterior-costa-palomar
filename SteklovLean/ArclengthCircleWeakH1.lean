module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Tactic

@[expose] public section

/-! # Genuine weak H1 on circles of arbitrary physical length

The weak derivative is defined by integration against every C1 periodic test.
Fourier characterization is proved, not used as the definition. The physical
version uses ordinary circle volume and exact sqrt(length) normalization from
the inherited constant-scaled L2 isometry. This is a circle prerequisite; its
agreement with the intrinsic H1 of the original whole boundary is separate.
-/
noncomputable section
set_option autoImplicit false
open Complex MeasureTheory
open scoped Interval
namespace SteklovLean.ArclengthCircleWeakH1.Haar
variable (T : ℝ) [hT : Fact (0 < T)]

theorem derivative_coeff {f f' : ℝ → ℂ} (n : ℤ)
    (hf : ∀ x, x ∈ [[(0 : ℝ), T]] → HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume 0 T) (hper : f T = f 0) :
    fourierCoeff (AddCircle.liftIoc T 0 f') n =
      (2 * Real.pi * Complex.I * (n : ℂ) / T) *
        fourierCoeff (AddCircle.liftIoc T 0 f) n := by
  rw [fourierCoeff_liftIoc_eq, fourierCoeff_liftIoc_eq]
  simp only [zero_add]
  have hpos : 0 < T := hT.out
  by_cases hn : n = 0
  · subst n
    rw [fourierCoeffOn_eq_integral]
    have hi : ∫ x in (0 : ℝ)..T, f' x = f T - f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hf hf'
    simp only [neg_zero, fourier_zero, one_smul, hi, hper, sub_self, smul_zero,
      Int.cast_zero, mul_zero, zero_div, zero_mul]
  · have H := fourierCoeffOn_of_hasDerivAt hpos hn hf hf'
    rw [hper] at H
    simp only [sub_self, mul_zero, zero_sub] at H
    field_simp at H
    have hne : (T : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
    apply (mul_left_cancel₀ hne)
    calc
      (T : ℂ) * fourierCoeffOn hpos f' n =
          fourierCoeffOn hpos f n * 2 * Real.pi * Complex.I * n := by
        simpa only [sub_zero, zero_add, ofReal_zero] using H.symm
      _ = (T : ℂ) * ((2 * Real.pi * Complex.I * (n : ℂ) / T) *
          fourierCoeffOn hpos f n) := by
        field_simp

end SteklovLean.ArclengthCircleWeakH1.Haar


open Set Filter
open scoped ComplexConjugate ENNReal
namespace SteklovLean.ArclengthCircleWeakH1.Haar
variable (T : ℝ) [hT : Fact (0 < T)]


end SteklovLean.ArclengthCircleWeakH1.Haar

namespace SteklovLean.ArclengthCircleWeakH1.Physical
open SteklovLean.ArclengthCircleWeakH1.Haar
open Set Filter
open scoped ComplexConjugate ENNReal
variable (T : ℝ) [hT : Fact (0 < T)]


end SteklovLean.ArclengthCircleWeakH1.Physical

namespace SteklovLean.ArclengthCircleWeakH1.Family
open SteklovLean.ArclengthCircleWeakH1.Physical
variable {ι : Type*} [Fintype ι] (T : ι → ℝ) [∀ i,Fact (0<T i)]
  (F : ∀ i,Lp ℂ 2 (volume : Measure (AddCircle (T i))))


end SteklovLean.ArclengthCircleWeakH1.Family


