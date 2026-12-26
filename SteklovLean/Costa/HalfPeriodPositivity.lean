module

public import SteklovLean.Costa.HalfPeriodNonvanishing

@[expose] public section

/-!
# Positivity of the real half-period value

The actual square-lattice ℘ has no zeros on the real interval (0,1).
Near zero its real sign follows from the positive 1/t² principal part;
continuity then determines the sign at the half-period.
-/
noncomputable section
namespace SteklovLean.Costa
open Complex Filter Metric
open scoped Topology

lemma real_unit_interval_not_mem_squareLattice {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    (t : ℂ) ∉ squareLattice := by
  intro h
  obtain ⟨m, n, hm⟩ := PeriodPair.mem_lattice.mp h
  have hr := congrArg Complex.re hm
  simp [squarePeriods] at hr
  have hm₀ : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  have hm₁ : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
  omega

lemma omega_sub_real_not_mem_squareLattice (t : ℝ) :
    omega - (t : ℂ) ∉ squareLattice := by
  intro h
  obtain ⟨m, n, hm⟩ := PeriodPair.mem_lattice.mp h
  have hi := congrArg Complex.im hm
  simp [squarePeriods, omega] at hi
  have hn : (2 : ℝ) * (n : ℝ) = 1 := by linarith
  have hn' : (2 : ℤ) * n = 1 := by exact_mod_cast hn
  omega

lemma wp_real_im_zero (t : ℝ) : (wp (t : ℂ)).im = 0 := by
  have h := wp_conj (t : ℂ)
  have hi := congrArg Complex.im h
  simp at hi
  linarith

lemma wp_real_ne_zero (t : ℝ) (ht : (t : ℂ) ∉ squareLattice) : wp (t : ℂ) ≠ 0 := by
  intro hp
  have hq : wpPrime (t : ℂ) = 0 := by
    have he := wpPrime_sq_article (t : ℂ) ht
    rw [hp] at he
    simpa using he
  have hlat := weierstrass_initial_data_period squarePeriods ht omega_not_mem_squareLattice
    (by change wp (t : ℂ) = wp omega; rw [hp, wp_omega])
    (by change wpPrime (t : ℂ) = wpPrime omega; rw [hq, wpPrime_omega])
  exact omega_sub_real_not_mem_squareLattice t hlat

lemma exists_positive_wp_real_near_zero :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 4 ∧ 0 < (wp (t : ℂ)).re := by
  let E : ℂ → ℂ := squarePeriods.weierstrassPExcept 0
  have ha : AnalyticAt ℂ E 0 := squarePeriods.analyticAt_weierstrassPExcept 0
  have hE₀ : E 0 = 0 := squarePeriods.weierstrassPExcept_zero 0
  have hn : ∀ᶠ z in 𝓝 (0 : ℂ), ‖E z‖ < 1 :=
    ha.continuousAt.norm.eventually (gt_mem_nhds (by simp [hE₀]))
  obtain ⟨r, hr, hbound⟩ := eventually_nhds_iff_ball.mp hn
  let t : ℝ := min (r / 2) (1 / 4)
  have ht₀ : 0 < t := lt_min (by linarith) (by norm_num)
  have ht₁ : t ≤ 1 / 4 := min_le_right _ _
  have htr : t < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hEt : ‖E (t : ℂ)‖ < 1 := hbound _ (by
    simpa [mem_ball, dist_zero_right, Complex.norm_real, abs_of_pos ht₀] using htr)
  have heq : wp (t : ℂ) = E (t : ℂ) + ((1 / t ^ 2 : ℝ) : ℂ) := by
    have he := squarePeriods.weierstrassPExcept_add ⟨0, squarePeriods.lattice.zero_mem⟩ (t : ℂ)
    simpa [wp, E] using he.symm
  have hre : (wp (t : ℂ)).re = (E (t : ℂ)).re + 1 / t ^ 2 := by rw [heq, Complex.add_re, Complex.ofReal_re]
  have hInv : 1 < 1 / t ^ 2 := (one_lt_div (sq_pos_of_pos ht₀)).mpr (by nlinarith)
  have hlo := (abs_le.mp (Complex.abs_re_le_norm (E (t : ℂ)))).1
  refine ⟨t, ht₀, ht₁, ?_⟩
  linarith

lemma e₁_re_pos : 0 < e₁.re := by
  obtain ⟨t, ht₀, ht₁, htpos⟩ := exists_positive_wp_real_near_zero
  by_contra hn
  have he : e₁.re ≤ 0 := le_of_not_gt hn
  have hcont : ContinuousOn (fun x : ℝ ↦ (wp (x : ℂ)).re) (Set.Icc t (1 / 2)) := by
    intro x hx
    have hx₀ : 0 < x := lt_of_lt_of_le ht₀ hx.1
    have hx₁ : x < 1 := by linarith [hx.2]
    have hc : ContinuousAt wp (x : ℂ) :=
      (squarePeriods.analyticOnNhd_weierstrassP _
        (real_unit_interval_not_mem_squareLattice hx₀ hx₁)).continuousAt
    have hcomp : ContinuousAt (fun y : ℝ ↦ wp (y : ℂ)) x := hc.comp (by fun_prop)
    exact (Complex.continuous_re.continuousAt.comp hcomp).continuousWithinAt
  have hab : t ≤ (1 / 2 : ℝ) := by linarith
  have hz := intermediate_value_Icc' hab hcont
    (show (0 : ℝ) ∈ Set.Icc (wp ((1 / 2 : ℝ) : ℂ)).re (wp (t : ℂ)).re by
      constructor
      · simpa [e₁] using he
      · exact htpos.le)
  obtain ⟨x, hx, hzero⟩ := hz
  have hx₀ : 0 < x := lt_of_lt_of_le ht₀ hx.1
  have hx₁ : x < 1 := by linarith [hx.2]
  apply wp_real_ne_zero x (real_unit_interval_not_mem_squareLattice hx₀ hx₁)
  apply Complex.ext
  · simpa using hzero
  · exact wp_real_im_zero x

lemma e₁_eq_ofReal : e₁ = (e₁.re : ℂ) := by
  apply Complex.ext <;> simp [e₁_im]

lemma costaA_re_pos : 0 < costaA.re := by
  unfold costaA
  rw [Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))) e₁_re_pos


end SteklovLean.Costa
