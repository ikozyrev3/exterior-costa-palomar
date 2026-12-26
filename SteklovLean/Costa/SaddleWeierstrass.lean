module

public import SteklovLean.Costa.WeierstrassSymmetry

@[expose] public section

/-!
# Analytic Weierstrass data at the saddle

Source: proof of lem:saddle. The results here establish
analyticity, reflection parity about ω and the vanishing lattice invariant.
The second derivative and the geometric expansion are treated in other files.
-/
noncomputable section
namespace SteklovLean.Costa
open Complex

lemma omega_not_mem_squareLattice : omega ∉ squareLattice := by
  intro hz
  obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hz
  have hr := congrArg Complex.re h
  simp [squarePeriods, omega] at hr
  have hm : (2 : ℝ) * (m : ℝ) = 1 := by linarith
  have hi : (2 : ℤ) * m = 1 := by exact_mod_cast hm
  omega

lemma half_not_mem_squareLattice : (1 / 2 : ℂ) ∉ squareLattice :=
  squarePeriods.ω₁_div_two_notMem_lattice

lemma analyticAt_wp_omega : AnalyticAt ℂ wp omega :=
  squarePeriods.analyticOnNhd_weierstrassP omega omega_not_mem_squareLattice

lemma analyticAt_wpPrime_omega : AnalyticAt ℂ wpPrime omega :=
  squarePeriods.analyticOnNhd_derivWeierstrassP omega omega_not_mem_squareLattice


/-- The cubic invariant vanishes for the square lattice; deduced by evaluating
Mathlib's differential equation at the actual nonsingular half-period ω. -/
lemma square_g₃_zero : squarePeriods.g₃ = 0 := by
  have h := squarePeriods.derivWeierstrassP_sq omega omega_not_mem_squareLattice
  change wpPrime omega ^ 2 = 4 * wp omega ^ 3 - squarePeriods.g₂ * wp omega -
    squarePeriods.g₃ at h
  rw [wpPrime_omega, wp_omega] at h
  simpa using h.symm

/-- The square-lattice equation with its actual Eisenstein invariant.
 -/
lemma wpPrime_sq (z : ℂ) (hz : z ∉ squareLattice) :
    wpPrime z ^ 2 = 4 * wp z ^ 3 - squarePeriods.g₂ * wp z := by
  have h := squarePeriods.derivWeierstrassP_sq z hz
  change wpPrime z ^ 2 = 4 * wp z ^ 3 - squarePeriods.g₂ * wp z -
    squarePeriods.g₃ at h
  simpa [square_g₃_zero] using h

lemma wpPrime_half : wpPrime (1 / 2) = 0 := by
  have h := wpPrime_periodic ⟨1, squarePeriods.ω₁_mem_lattice⟩ (-(1 / 2))
  change wpPrime (-(1 / 2) + (1 : ℂ)) = wpPrime (-(1 / 2)) at h
  have he : -(1 / 2 : ℂ) + 1 = 1 / 2 := by ring
  rw [he, wpPrime_neg] at h
  have hz : 2 * wpPrime (1 / 2) = 0 := by linear_combination h
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

lemma e₁_invariant_relation : e₁ * (4 * e₁ ^ 2 - squarePeriods.g₂) = 0 := by
  have h := wpPrime_sq (1 / 2) half_not_mem_squareLattice
  rw [wpPrime_half] at h
  change (0 : ℂ) ^ 2 = 4 * e₁ ^ 3 - squarePeriods.g₂ * e₁ at h
  linear_combination -h

end SteklovLean.Costa
