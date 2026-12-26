module

public import SteklovLean.Costa.SaddleDifferentialExtension

@[expose] public section

/-! # Global level sets and critical points of the actual square Weierstrass function

All equivalences explicitly exclude the pole lattice. Initial-data ODE
uniqueness proves the level-set classification modulo the actual lattice.
-/
noncomputable section
namespace SteklovLean.Costa
open Complex

lemma I_half_not_mem_squareLattice : (I / 2 : ℂ) ∉ squareLattice :=
  squarePeriods.ω₂_div_two_notMem_lattice

lemma wpPrime_I_half : wpPrime (I / 2) = 0 := by
  have h := wpPrime_I_mul (1 / 2)
  have he : I * (1 / 2 : ℂ) = I / 2 := by ring
  rwa [he, wpPrime_half, mul_zero] at h

lemma wp_zero_iff_saddle_period {z : ℂ} (hz : z ∉ squareLattice) :
    wp z = 0 ↔ z - omega ∈ squareLattice := by
  constructor
  · intro hp
    have hq : wpPrime z = 0 := by
      have he := wpPrime_sq_article z hz
      rw [hp] at he
      simpa using he
    exact weierstrass_initial_data_period squarePeriods omega_not_mem_squareLattice hz
      (by change wp omega = wp z; rw [wp_omega, hp])
      (by change wpPrime omega = wpPrime z; rw [wpPrime_omega, hq])
  · intro hp
    have h := wp_periodic ⟨z - omega, hp⟩ omega
    have he : omega + (z - omega) = z := by ring
    simpa only [he, wp_omega] using h

lemma wp_e₁_iff_half_period {z : ℂ} (hz : z ∉ squareLattice) :
    wp z = e₁ ↔ z - 1 / 2 ∈ squareLattice := by
  constructor
  · intro hp
    have hq : wpPrime z = 0 := by
      have he := wpPrime_sq_article z hz
      rw [hp] at he
      have hzero : wpPrime z ^ 2 = 0 := by linear_combination he
      simpa using hzero
    exact weierstrass_initial_data_period squarePeriods half_not_mem_squareLattice hz
      (by change e₁ = wp z; exact hp.symm)
      (by change wpPrime (1 / 2) = wpPrime z; rw [wpPrime_half, hq])
  · intro hp
    have h := wp_periodic ⟨z - 1 / 2, hp⟩ (1 / 2)
    have he : (1 / 2 : ℂ) + (z - 1 / 2) = z := by ring
    simpa only [he, e₁] using h

lemma wp_neg_e₁_iff_I_half_period {z : ℂ} (hz : z ∉ squareLattice) :
    wp z = -e₁ ↔ z - I / 2 ∈ squareLattice := by
  constructor
  · intro hp
    have hq : wpPrime z = 0 := by
      have he := wpPrime_sq_article z hz
      rw [hp] at he
      have hzero : wpPrime z ^ 2 = 0 := by linear_combination he
      simpa using hzero
    exact weierstrass_initial_data_period squarePeriods I_half_not_mem_squareLattice hz
      (by change wp (I / 2) = wp z; rw [wp_I_half, hp])
      (by change wpPrime (I / 2) = wpPrime z; rw [wpPrime_I_half, hq])
  · intro hp
    have h := wp_periodic ⟨z - I / 2, hp⟩ (I / 2)
    have he : (I / 2 : ℂ) + (z - I / 2) = z := by ring
    simpa only [he, wp_I_half] using h

lemma wpPrime_zero_iff_half_periods {z : ℂ} (hz : z ∉ squareLattice) :
    wpPrime z = 0 ↔ z - omega ∈ squareLattice ∨ z - 1 / 2 ∈ squareLattice ∨
      z - I / 2 ∈ squareLattice := by
  constructor
  · intro hq
    have he := wpPrime_sq_article z hz
    rw [hq] at he
    have hp : wp z * (wp z - e₁) * (wp z + e₁) = 0 := by linear_combination -he / 4
    rcases mul_eq_zero.mp hp with hp | hp
    · rcases mul_eq_zero.mp hp with hp | hp
      · exact Or.inl ((wp_zero_iff_saddle_period hz).mp hp)
      · exact Or.inr (Or.inl ((wp_e₁_iff_half_period hz).mp (sub_eq_zero.mp hp)))
    · exact Or.inr (Or.inr ((wp_neg_e₁_iff_I_half_period hz).mp (eq_neg_of_add_eq_zero_left hp)))
  · intro hp
    rcases hp with hp | hp | hp
    · have h := wpPrime_periodic ⟨z - omega, hp⟩ omega
      have he : omega + (z - omega) = z := by ring
      simpa only [he, wpPrime_omega] using h
    · have h := wpPrime_periodic ⟨z - 1 / 2, hp⟩ (1 / 2)
      have he : (1 / 2 : ℂ) + (z - 1 / 2) = z := by ring
      simpa only [he, wpPrime_half] using h
    · have h := wpPrime_periodic ⟨z - I / 2, hp⟩ (I / 2)
      have he : (I / 2 : ℂ) + (z - I / 2) = z := by ring
      simpa only [he, wpPrime_I_half] using h

lemma saddleDenominator_zero_iff_catenoidal_periods {z : ℂ} (hz : z ∉ squareLattice) :
    saddleDenominator z = 0 ↔ z - 1 / 2 ∈ squareLattice ∨ z - I / 2 ∈ squareLattice := by
  constructor
  · intro hd
    have hp : (wp z - e₁) * (wp z + e₁) = 0 := by
      unfold saddleDenominator at hd
      linear_combination hd / 4
    rcases mul_eq_zero.mp hp with hp | hp
    · exact Or.inl ((wp_e₁_iff_half_period hz).mp (sub_eq_zero.mp hp))
    · exact Or.inr ((wp_neg_e₁_iff_I_half_period hz).mp (eq_neg_of_add_eq_zero_left hp))
  · intro hp
    rcases hp with hp | hp
    · have he := (wp_e₁_iff_half_period hz).mpr hp
      simp only [saddleDenominator, he, sub_self, mul_zero]
    · have he := (wp_neg_e₁_iff_I_half_period hz).mpr hp
      simp only [saddleDenominator, he, neg_sq, sub_self, mul_zero]

/-- The same analytic representative is regular at every non-pole point
except the two catenoidal half-period cosets, including the saddle coset. -/
lemma analyticAt_saddleDifferential_of_regular {z : ℂ} (hz : z ∉ squareLattice)
    (h₁ : z - 1 / 2 ∉ squareLattice) (h₂ : z - I / 2 ∉ squareLattice) (j : Fin 3) :
    AnalyticAt ℂ (fun w ↦ saddleDifferential w j) z := by
  have hd : saddleDenominator z ≠ 0 := by
    intro h
    exact ((saddleDenominator_zero_iff_catenoidal_periods hz).mp h).elim h₁ h₂
  have hp : AnalyticAt ℂ wp z := squarePeriods.analyticOnNhd_weierstrassP z hz
  have hq : AnalyticAt ℂ wpPrime z := squarePeriods.analyticOnNhd_derivWeierstrassP z hz
  have hD : AnalyticAt ℂ saddleDenominator z := by
    unfold saddleDenominator
    fun_prop
  have hH : AnalyticAt ℂ saddleHorizontalRatio z := by
    unfold saddleHorizontalRatio
    fun_prop (disch := exact hd)
  have hV : AnalyticAt ℂ saddleVerticalRatio z := by
    unfold saddleVerticalRatio
    fun_prop (disch := exact hd)
  fin_cases j
  · change AnalyticAt ℂ (fun w ↦ (wp w - costaA ^ 2 * saddleHorizontalRatio w) / 2) z
    fun_prop
  · change AnalyticAt ℂ (fun w ↦ I * (wp w + costaA ^ 2 * saddleHorizontalRatio w) / 2) z
    fun_prop
  · change AnalyticAt ℂ (fun w ↦ costaA * saddleVerticalRatio w) z
    fun_prop

end SteklovLean.Costa
