module

public import SteklovLean.Costa.WeierstrassInitialData

@[expose] public section

/-!
# Nonvanishing of the real half-period value

If e₁ were zero, ℘ at 1/2 and at ω would have equal value and first derivative.
Local analytic ODE uniqueness would then force period i/2. Analytic continuation
on the complement of the two discrete pole sets contradicts the pole at zero.
-/
noncomputable section
namespace SteklovLean.Costa
open Complex Filter
open scoped Topology

lemma e₁_ne_zero : e₁ ≠ 0 := by
  intro he
  have hlat := weierstrass_initial_data_period squarePeriods half_not_mem_squareLattice
    omega_not_mem_squareLattice
    (by change e₁ = wp omega; rw [he, wp_omega])
    (by change wpPrime (1 / 2) = wpPrime omega; rw [wpPrime_half, wpPrime_omega])
  have hdiff : omega - (1 / 2 : ℂ) = Complex.I / 2 := by unfold omega; ring
  rw [hdiff] at hlat
  exact squarePeriods.ω₂_div_two_notMem_lattice hlat

lemma square_g₂_eq : squarePeriods.g₂ = 4 * e₁ ^ 2 := by
  have h := (mul_eq_zero.mp e₁_invariant_relation).resolve_left e₁_ne_zero
  linear_combination -h

lemma wpPrime_sq_article (z : ℂ) (hz : z ∉ squareLattice) :
    wpPrime z ^ 2 = 4 * wp z ^ 3 - 4 * e₁ ^ 2 * wp z := by
  simpa [square_g₂_eq] using wpPrime_sq z hz

lemma deriv_wpPrime_omega_article : deriv wpPrime omega = -2 * e₁ ^ 2 := by
  rw [deriv_wpPrime_omega, square_g₂_eq]
  ring


lemma costaA_sq : costaA ^ 2 = (8 * Real.pi : ℝ) * e₁ ^ 2 := by
  unfold costaA
  have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi :=
    Real.sq_sqrt (by positivity)
  calc
    ((2 * Real.sqrt (2 * Real.pi) : ℝ) * e₁ : ℂ) ^ 2 =
        (4 : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 * e₁ ^ 2 := by
      push_cast
      ring
    _ = (8 * Real.pi : ℝ) * e₁ ^ 2 := by
      have hc : (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = ((2 * Real.pi : ℝ) : ℂ) := by
        exact_mod_cast hsq
      rw [hc]
      push_cast
      ring

end SteklovLean.Costa
