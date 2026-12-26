module

public import SteklovLean.Costa.AnalyticODEUniqueness
public import SteklovLean.Costa.WeierstrassSecondDerivative

@[expose] public section

/-!
# Weierstrass initial data determine the point modulo the period lattice

The proof uses the actual differential equation, analytic ODE uniqueness,
continuation off the two countable pole sets, and the pole at zero.
-/
noncomputable section
namespace SteklovLean.Costa
open Filter
open scoped Topology

lemma weierstrass_initial_data_period (L : PeriodPair) {x y : ℂ}
    (hx : x ∉ L.lattice) (hy : y ∉ L.lattice)
    (hpval : L.weierstrassP x = L.weierstrassP y)
    (hqval : L.derivWeierstrassP x = L.derivWeierstrassP y) :
    y - x ∈ L.lattice := by
  by_contra hnot
  let h := y - x
  let f : ℂ → ℂ := fun z ↦ L.weierstrassP (z + h)
  have hsum : x + h = y := by dsimp [h]; ring
  have hp := L.analyticOnNhd_weierstrassP
  have hf : AnalyticAt ℂ f x := by
    have hp' := hp (x + h) (by rw [hsum]; exact hy)
    exact hp'.comp (f := fun z : ℂ ↦ z + h) (x := x) (by fun_prop)
  have hderiv : deriv f = fun z ↦ L.derivWeierstrassP (z + h) := by
    funext z
    dsimp [f]
    rw [deriv_comp_add_const, L.deriv_weierstrassP]
  have hderiv₂ : deriv (deriv f) = fun z ↦ deriv L.derivWeierstrassP (z + h) := by
    rw [hderiv]
    funext z
    exact deriv_comp_add_const L.derivWeierstrassP h z
  have h₀ : L.weierstrassP x = f x := by simpa only [f, hsum] using hpval
  have h₁ : deriv L.weierstrassP x = deriv f x := by
    rw [L.deriv_weierstrassP, hderiv]
    simpa only [hsum] using hqval
  have he₁ : deriv (deriv L.weierstrassP) =ᶠ[𝓝 x]
      (fun z ↦ 6 * L.weierstrassP z ^ 2 - L.g₂ / 2) := by
    rw [L.deriv_weierstrassP]
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hx] with z hz
    exact weierstrass_second_derivative L z hz
  have he₂ : deriv (deriv f) =ᶠ[𝓝 x]
      (fun z ↦ 6 * f z ^ 2 - L.g₂ / 2) := by
    rw [hderiv₂]
    have hc : ContinuousAt (fun z : ℂ ↦ z + h) x := by fun_prop
    have hn : ∀ᶠ z in 𝓝 x, z + h ∉ L.lattice :=
      hc.preimage_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds
        (by rw [hsum]; exact hy))
    filter_upwards [hn] with z hz
    exact weierstrass_second_derivative L (z + h) hz
  have hlocal := analytic_weierstrass_ode_unique (hp x hx) hf h₀ h₁ he₁ he₂
  let U : Set ℂ := ((L.lattice : Set ℂ) ∪
    (fun z : ℂ ↦ z + h) ⁻¹' (L.lattice : Set ℂ))ᶜ
  have hcount : (L.lattice : Set ℂ).Countable :=
    countable_of_Lindelof_of_discrete (X := L.lattice)
  have hc : IsPreconnected U :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      (hcount.union (hcount.preimage (add_left_injective h)))).2
  have hU : x ∈ U := by
    simp only [U, Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or]
    exact ⟨hx, by rw [hsum]; exact hy⟩
  have hpU : AnalyticOnNhd ℂ L.weierstrassP U := fun z hz ↦ hp z (by
    have hh : z ∉ L.lattice ∧ z + h ∉ L.lattice := by simpa [U] using hz
    exact hh.1)
  have hfU : AnalyticOnNhd ℂ f U := by
    intro z hz
    have hh : z ∉ L.lattice ∧ z + h ∉ L.lattice := by simpa [U] using hz
    exact (hp (z + h) hh.2).comp (f := fun z : ℂ ↦ z + h) (x := z) (by fun_prop)
  have hglobal := hpU.eqOn_of_preconnected_of_eventuallyEq hfU hc hU hlocal
  have hhnot : h ∉ L.lattice := hnot
  have hnshift : ∀ᶠ z in 𝓝 (0 : ℂ), z + h ∉ L.lattice := by
    have hcshift : ContinuousAt (fun z : ℂ ↦ z + h) 0 := by fun_prop
    exact hcshift.preimage_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds
      (by simpa using hhnot))
  have hnlattice : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ :=
    L.compl_lattice_sdiff_singleton_mem_nhds 0
  have hnear : L.weierstrassP =ᶠ[𝓝[≠] (0 : ℂ)] f := by
    filter_upwards [hnshift.filter_mono nhdsWithin_le_nhds,
      hnlattice.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hs hne
    apply hglobal
    change z ≠ 0 at hne
    change ¬ (z ∈ L.lattice ∧ z ≠ 0) at hs
    have hzlat : z ∉ L.lattice := fun hlat ↦ hs ⟨hlat, hne⟩
    simpa [U] using And.intro hzlat hz
  have haf : AnalyticAt ℂ f 0 := by
    have hp' := hp ((0 : ℂ) + h) (by simpa using hhnot)
    exact hp'.comp (f := fun z : ℂ ↦ z + h) (x := (0 : ℂ)) (by fun_prop)
  have hnonneg := haf.meromorphicOrderAt_nonneg
  have horder := meromorphicOrderAt_congr hnear
  rw [← horder, L.order_weierstrassP 0 L.lattice.zero_mem] at hnonneg
  change ((0 : ℤ) : WithTop ℤ) ≤ ((-2 : ℤ) : WithTop ℤ) at hnonneg
  have hbad : (0 : ℤ) ≤ -2 := WithTop.coe_le_coe.mp hnonneg
  omega

end SteklovLean.Costa
