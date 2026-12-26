module

public import Mathlib.Analysis.Distribution.Sobolev

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

@[expose] public section

/-!
# Interior elliptic regularity for the Laplacian

* `memSobolev_of_laplacian` — if `u` and `Δu` both lie in `H^s`, then `u` lies in `H^{s+2}`.

The proof uses that `1 - (2π)⁻²Δ` is the Bessel potential of order two (`besselPotential_two_eq`), because the
symbols `(1 + ‖ξ‖²)⁻¹` and `‖ξ‖²(1 + ‖ξ‖²)⁻¹` add up to one. Only the constant-coefficient case is treated.
-/

open TemperedDistribution FourierTransform MeasureTheory
open scoped Real Laplacian SchwartzMap

noncomputable section

namespace SteklovLean.Elliptic

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℂ F]

/-- the Fourier multiplier is additive in its symbol -/
theorem fourierMultiplierCLM_add {g₁ g₂ : E → ℂ}
    (h₁ : g₁.HasTemperateGrowth) (h₂ : g₂.HasTemperateGrowth) :
    fourierMultiplierCLM F (fun x ↦ g₁ x + g₂ x)
      = fourierMultiplierCLM F g₁ + fourierMultiplierCLM F g₂ := by
  have h := fourierMultiplierCLM_sum F (g := ![g₁, g₂]) (s := (Finset.univ : Finset (Fin 2)))
    (by
      intro i _
      fin_cases i
      · exact h₁
      · exact h₂)
  simpa [Fin.sum_univ_two] using h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The symbol identity behind ellipticity**: the symbol of the Bessel potential of order `-2`
and the symbol of the Laplacian part add up to one. -/
theorem symbol_add_eq_one (x : E) :
    (((1 + ‖x‖ ^ 2) ^ ((-2 : ℝ) / 2) : ℝ) : ℂ)
        + ((‖x‖ ^ 2 * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) = 1 := by
  have hpos : (0:ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  rw [← Complex.ofReal_add, show ((-2 : ℝ) / 2) = (-1 : ℝ) by norm_num,
    Real.rpow_neg_one]
  norm_cast
  field_simp

/-- **`1 - (2π)⁻²Δ` is the Bessel potential of order two.**  This is where ellipticity enters: the
symbol `1 + ‖ξ‖²` is invertible, and its inverse is again a multiplier. -/
theorem besselPotential_two_eq (f : 𝓢'(E, F)) :
    besselPotential E F 2 f = f - (((2 * π) ^ 2 : ℝ))⁻¹ • Δ f := by
  have h₁ : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((-2 : ℝ) / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have h₂ : (fun x : E ↦ ((‖x‖ ^ 2 * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  -- the two multipliers add up to the identity
  have hsum : besselPotential E F (-2)
      + fourierMultiplierCLM F (fun x : E ↦ ((‖x‖ ^ 2 * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ))
      = ContinuousLinearMap.id ℂ 𝓢'(E, F) := by
    rw [besselPotential, ← fourierMultiplierCLM_add h₁ h₂,
      show (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((-2 : ℝ) / 2) : ℝ) : ℂ)
          + ((‖x‖ ^ 2 * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ)) = (fun _ : E ↦ (1 : ℂ)) from
        funext symbol_add_eq_one]
    simp
  -- so the Bessel potential of order two is `1 - (2π)⁻²Δ`
  rw [← besselPotential_neg_apply_eq_iff]
  rw [map_sub, ContinuousLinearMap.map_smul_of_tower, besselPotential_neg_two_laplacian_eq,
    smul_smul]
  have hscalar : (((2 * π) ^ 2 : ℝ))⁻¹ * (-(2 * π) ^ 2) = -1 := by
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hscalar, neg_one_smul, sub_neg_eq_add]
  exact congrArg (fun A : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) ↦ A f) hsum

variable [CompleteSpace F]

/-- **Interior elliptic regularity, for the model operator.**  If `u` and `Δ u` both lie in the
Sobolev space of order `s`, then `u` lies in the Sobolev space of order `s + 2`: solving the
equation gains exactly the two derivatives the Laplacian costs.

Mathlib proves the other half (`TemperedDistribution.MemSobolev.laplacian`); this is the one that
carries the ellipticity. -/
theorem memSobolev_of_laplacian {s : ℝ} {f : 𝓢'(E, F)}
    (hf : MemSobolev s 2 f) (hΔ : MemSobolev s 2 (Δ f)) : MemSobolev (2 + s) 2 f := by
  rw [← memSobolev_besselPotential_iff (r := 2), besselPotential_two_eq]
  have hcast : (((2 * π) ^ 2 : ℝ))⁻¹ • Δ f = (((((2 * π) ^ 2 : ℝ))⁻¹ : ℝ) : ℂ) • Δ f :=
    (Complex.coe_smul _ _).symm
  rw [hcast]
  exact hf.sub (MemSobolev.smul _ hΔ)

end SteklovLean.Elliptic

section AxiomCheck


end AxiomCheck
