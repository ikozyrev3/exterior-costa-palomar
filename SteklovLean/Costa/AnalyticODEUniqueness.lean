module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Tactic

@[expose] public section

/-!
# Local uniqueness for a scalar analytic second-order equation

A nonzero analytic germ with zero value and derivative has finite order n≥2.
Its second derivative has order n−2, so it cannot equal an analytic multiple
of the original germ. This supplies uniqueness without dividing by a function
which vanishes at the initial point.
-/
noncomputable section
namespace SteklovLean.Costa
open Filter
open scoped Topology

lemma analytic_second_order_zero_germ {f a : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (ha : AnalyticAt ℂ a x)
    (h₀ : f x = 0) (h₁ : deriv f x = 0)
    (he : deriv (deriv f) =ᶠ[𝓝 x] fun z ↦ a z * f z) :
    f =ᶠ[𝓝 x] 0 := by
  have hp : 0 < meromorphicOrderAt f x :=
    (tendsto_zero_iff_meromorphicOrderAt_pos hf.meromorphicAt).mp
      (by simpa [h₀] using hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hdp : 0 < meromorphicOrderAt (deriv f) x :=
    (tendsto_zero_iff_meromorphicOrderAt_pos hf.deriv.meromorphicAt).mp
      (by simpa [h₁] using hf.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have htop : meromorphicOrderAt f x = ⊤ := by
    by_contra hne
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
    have hnpos : 0 < n := by simpa [← hn] using hp
    have hd : meromorphicOrderAt (deriv f) x = ((n - 1 : ℤ) : WithTop ℤ) :=
      meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast (ne_of_gt hnpos)) hn.symm
    have hn₂ : 0 < n - 1 := by
      rw [hd] at hdp
      exact_mod_cast hdp
    have hdd : meromorphicOrderAt (deriv (deriv f)) x =
        ((n - 1 - 1 : ℤ) : WithTop ℤ) :=
      meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast (ne_of_gt hn₂)) hd
    have hm := meromorphicOrderAt_mul ha.meromorphicAt hf.meromorphicAt
    change meromorphicOrderAt (fun z ↦ a z * f z) x = _ at hm
    have heq := meromorphicOrderAt_congr (he.filter_mono nhdsWithin_le_nhds)
    have hle : meromorphicOrderAt f x ≤ meromorphicOrderAt (deriv (deriv f)) x := by
      rw [heq, hm]
      exact le_add_of_nonneg_left ha.meromorphicOrderAt_nonneg
    rw [← hn, hdd] at hle
    have hh : n ≤ n - 1 - 1 := by exact_mod_cast hle
    omega
  have hezero := meromorphicOrderAt_eq_top_iff.mp htop
  rw [eventually_nhdsWithin_iff] at hezero
  filter_upwards [hezero] with z hz
  by_cases hzx : z = x
  · simpa [hzx] using h₀
  · exact hz (by simpa using hzx)

/-- Local uniqueness for the nonlinear scalar equation y″=6y²−c. -/
lemma analytic_weierstrass_ode_unique {f g : ℂ → ℂ} {x c : ℂ}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (h₀ : f x = g x) (h₁ : deriv f x = deriv g x)
    (he_f : deriv (deriv f) =ᶠ[𝓝 x] fun z ↦ 6 * f z ^ 2 - c)
    (he_g : deriv (deriv g) =ᶠ[𝓝 x] fun z ↦ 6 * g z ^ 2 - c) :
    f =ᶠ[𝓝 x] g := by
  have hd : deriv (fun z ↦ f z - g z) =ᶠ[𝓝 x]
      (fun z ↦ deriv f z - deriv g z) := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hz hz'
    exact deriv_fun_sub hz.differentiableAt hz'.differentiableAt
  have hdd : deriv (deriv (fun z ↦ f z - g z)) =ᶠ[𝓝 x]
      (fun z ↦ deriv (deriv f) z - deriv (deriv g) z) := by
    filter_upwards [hd.deriv, hf.deriv.eventually_analyticAt,
      hg.deriv.eventually_analyticAt] with z hz hz₁ hz₂
    rw [hz]
    exact deriv_fun_sub hz₁.differentiableAt hz₂.differentiableAt
  have he : deriv (deriv (fun z ↦ f z - g z)) =ᶠ[𝓝 x]
      (fun z ↦ (6 * (f z + g z)) * (f z - g z)) := by
    filter_upwards [hdd, he_f, he_g] with z hz hz₁ hz₂
    rw [hz, hz₁, hz₂]
    ring
  have ha : AnalyticAt ℂ (fun z ↦ 6 * (f z + g z)) x := by fun_prop
  have hz := analytic_second_order_zero_germ (hf.sub hg) ha
    (sub_eq_zero.mpr h₀) (by
      change deriv (fun z ↦ f z - g z) x = 0
      rw [hd.eq_of_nhds, h₁, sub_self]) he
  filter_upwards [hz] with z hz
  exact sub_eq_zero.mp hz

end SteklovLean.Costa
