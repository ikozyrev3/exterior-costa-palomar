module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Normed.Module.Connected
public import SteklovLean.Costa.SaddleWeierstrass

@[expose] public section

/-!
# The second-order Weierstrass equation

The first-order equation cannot be cancelled pointwise at a half-period.
We instead use the identity theorem on the connected complement of the lattice,
and rule out an identically zero derivative using its actual pole at zero.
The argument works for every PeriodPair, not only the square lattice.
-/
noncomputable section
namespace SteklovLean.Costa
open Filter
open scoped Topology

lemma weierstrassPrime_order_zero (L : PeriodPair) :
    meromorphicOrderAt L.derivWeierstrassP 0 = (-3 : ℤ) := by
  rw [← L.deriv_weierstrassP]
  have h := meromorphicOrderAt_deriv_eq_sub_one (f := L.weierstrassP)
    (x := 0) (n := -2) (by norm_num)
    (by simpa using L.order_weierstrassP 0 L.lattice.zero_mem)
  simpa using h

lemma weierstrassPrime_not_identically_zero (L : PeriodPair) :
    ¬ ∀ z ∈ (L.lattice : Set ℂ)ᶜ, L.derivWeierstrassP z = 0 := by
  intro h
  have he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.derivWeierstrassP z = 0 := by
    have hn : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ :=
      L.compl_lattice_sdiff_singleton_mem_nhds 0
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with z hz hne
    apply h z
    change z ≠ 0 at hne
    change ¬ (z ∈ L.lattice ∧ z ≠ 0) at hz
    exact fun hm ↦ hz ⟨hm, hne⟩
  have ht := meromorphicOrderAt_eq_top_iff.mpr he
  rw [weierstrassPrime_order_zero] at ht
  norm_num at ht

lemma weierstrass_second_derivative (L : PeriodPair) (z : ℂ)
    (hz : z ∉ L.lattice) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  have hp := L.analyticOnNhd_weierstrassP
  have hq := L.analyticOnNhd_derivWeierstrassP
  have hprod : ∀ w ∈ (L.lattice : Set ℂ)ᶜ,
      L.derivWeierstrassP w *
        (deriv L.derivWeierstrassP w - 6 * L.weierstrassP w ^ 2 + L.g₂ / 2) = 0 := by
    intro w hw
    have hd₁ := (hp w hw).differentiableAt.hasDerivAt
    rw [L.deriv_weierstrassP] at hd₁
    have hd₂ := (hq w hw).differentiableAt.hasDerivAt
    have hl := hd₂.pow 2
    have hr := (((hd₁.pow 3).const_mul 4).sub (hd₁.const_mul L.g₂)).sub
      (hasDerivAt_const w L.g₃)
    have he : (fun v ↦ L.derivWeierstrassP v ^ 2) =ᶠ[𝓝 w]
        (fun v ↦ 4 * L.weierstrassP v ^ 3 - L.g₂ * L.weierstrassP v - L.g₃) := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hw] with v hv
      exact L.derivWeierstrassP_sq v hv
    have hd := hl.unique (hr.congr_of_eventuallyEq he)
    linear_combination hd / 2
  have ha : AnalyticOnNhd ℂ
      (fun w ↦ deriv L.derivWeierstrassP w - 6 * L.weierstrassP w ^ 2 + L.g₂ / 2)
      (L.lattice : Set ℂ)ᶜ := by
    intro w hw
    have h₁ := hp w hw
    have h₂ := (hq w hw).deriv
    fun_prop
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      (countable_of_Lindelof_of_discrete (X := L.lattice))).2
  have he := hq.eq_zero_or_eq_zero_of_mul_eq_zero ha hprod hc
  have hzero := he.resolve_left (weierstrassPrime_not_identically_zero L)
  have heq := hzero z hz
  linear_combination heq

lemma deriv_wpPrime_omega : deriv wpPrime omega = -squarePeriods.g₂ / 2 := by
  have h := weierstrass_second_derivative squarePeriods omega omega_not_mem_squareLattice
  change deriv wpPrime omega = 6 * wp omega ^ 2 - squarePeriods.g₂ / 2 at h
  simpa [wp_omega, neg_div] using h

end SteklovLean.Costa
