module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Tactic

@[expose] public section

/-!
# Square-lattice Costa data

These are the meromorphic coefficient formulas, not an integrated immersion.
Division is totalized in Lean: values at zeros of ℘′ are not asserted to be
values of the removable extensions. Those extensions, the periods, and the integral of the differential are
treated in other files.
-/

noncomputable section

namespace SteklovLean.Costa

/-- The actual periods 1 and i, with real linear independence. -/
def squarePeriods : PeriodPair where
  ω₁ := 1
  ω₂ := Complex.I
  indep := by
    simpa only [Complex.coe_basisOneI] using Complex.basisOneI.linearIndependent

/-- The square period lattice, as a subgroup of the complex plane. -/
abbrev squareLattice := squarePeriods.lattice

/-- The Weierstrass function supplied by Mathlib, not a surrogate function. -/
def wp (z : ℂ) : ℂ := squarePeriods.weierstrassP z

/-- Mathlib's globally totalized derivative of the Weierstrass function. -/
def wpPrime (z : ℂ) : ℂ := squarePeriods.derivWeierstrassP z

/-- The saddle parameter in the square torus. -/
def omega : ℂ := (1 + Complex.I) / 2


/-- The half-period value.  -/
def e₁ : ℂ := wp (1 / 2)

/-- The period constant of the article; the period equation is not assumed. -/
def costaA : ℂ := (2 * Real.sqrt (2 * Real.pi) : ℝ) * e₁

/-- Coefficients of the Weierstrass differential in the coordinate dz.
The formula alone makes no claim at a zero of its displayed denominator. -/
def differentialCoefficients (z : ℂ) : Fin 3 → ℂ :=
  ![(wp z - costaA ^ 2 * wp z / wpPrime z ^ 2) / 2,
    Complex.I * (wp z + costaA ^ 2 * wp z / wpPrime z ^ 2) / 2,
    costaA * wp z / wpPrime z]

lemma wp_neg (z : ℂ) : wp (-z) = wp z :=
  squarePeriods.weierstrassP_neg z

lemma wpPrime_neg (z : ℂ) : wpPrime (-z) = -wpPrime z :=
  squarePeriods.derivWeierstrassP_neg z

lemma deriv_wp : deriv wp = wpPrime := squarePeriods.deriv_weierstrassP

lemma wp_periodic (l : squareLattice) (z : ℂ) : wp (z + l) = wp z :=
  squarePeriods.weierstrassP_add_coe z l

lemma wpPrime_periodic (l : squareLattice) (z : ℂ) :
    wpPrime (z + l) = wpPrime z :=
  squarePeriods.derivWeierstrassP_add_coe z l


/-- At the saddle half-period the meromorphic derivative vanishes.
The removable coefficient values require more than substituting this identity. -/
lemma wpPrime_omega : wpPrime omega = 0 := by
  have hmem : (1 + Complex.I : ℂ) ∈ squareLattice :=
    squarePeriods.lattice.add_mem squarePeriods.ω₁_mem_lattice
      squarePeriods.ω₂_mem_lattice
  have h := wpPrime_periodic ⟨1 + Complex.I, hmem⟩ (-omega)
  have heq : -omega + (1 + Complex.I) = omega := by unfold omega; ring
  change wpPrime (-omega + (1 + Complex.I)) = wpPrime (-omega) at h
  rw [heq, wpPrime_neg] at h
  have hz : 2 * wpPrime omega = 0 := by linear_combination h
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

end SteklovLean.Costa
