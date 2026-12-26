module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import SteklovLean.Costa.TorusTopology

@[expose] public section

/-! Changes of actual quotient covering charts are locally lattice translations. -/
noncomputable section
namespace SteklovLean.Costa
open Set Filter Topology Manifold
open scoped Topology Manifold ContDiff

lemma costaTorusProjection_add_period (z : ℂ) (l : squareLattice) :
    costaTorusProjection (z + l) = costaTorusProjection z := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change z + (l : ℂ) - z ∈ squareLattice
  simpa only [add_sub_cancel_left] using l.property

lemma costa_lifts_eventually_translation {X : Type*} [TopologicalSpace X]
    {f g : X → ℂ} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (he : (costaTorusProjection ∘ f) =ᶠ[nhds x] (costaTorusProjection ∘ g)) :
    ∃ l : squareLattice, f x = g x + l ∧ f =ᶠ[nhds x] (fun y ↦ g y + l) := by
  have hx := he.eq_of_nhds
  have hm : f x - g x ∈ squareLattice := QuotientAddGroup.eq_iff_sub_mem.mp hx
  let l : squareLattice := ⟨f x - g x, hm⟩
  have hbase : f x = g x + l := by dsimp [l]; ring
  obtain ⟨U, hU, hxU, hinj⟩ := isLocalHomeomorph_costaTorusProjection.isLocallyInjective (f x)
  have hg' : ContinuousAt (fun y ↦ g y + (l : ℂ)) x := hg.add continuousAt_const
  have hgU : ∀ᶠ y in nhds x, g y + l ∈ U :=
    hg'.eventually (by change U ∈ nhds (g x + (l : ℂ)); rw [← hbase]; exact hU.mem_nhds hxU)
  refine ⟨l, hbase, ?_⟩
  filter_upwards [hf.eventually (hU.mem_nhds hxU), hgU, he] with y hy hy' he'
  apply hinj hy hy'
  exact he'.trans (costaTorusProjection_add_period (g y) l).symm

lemma costa_torus_inverse_local_translation (a z : ℂ)
    (hz : costaTorusProjection z ∈ (isLocalHomeomorph_costaTorusProjection.localInverseAt a).source) :
    ∃ l : squareLattice,
      (fun w ↦ isLocalHomeomorph_costaTorusProjection.localInverseAt a (costaTorusProjection w))
        =ᶠ[nhds z] (fun w ↦ w + l) := by
  let e := isLocalHomeomorph_costaTorusProjection.localInverseAt a
  have hc : Continuous costaTorusProjection := QuotientAddGroup.continuous_mk
  have he : ContinuousAt (fun w ↦ e (costaTorusProjection w)) z :=
    (e.continuousOn.continuousAt (e.open_source.mem_nhds hz)).comp hc.continuousAt
  have hp : (costaTorusProjection ∘ fun w ↦ e (costaTorusProjection w)) =ᶠ[nhds z]
      (costaTorusProjection ∘ fun w : ℂ ↦ w) := by
    filter_upwards [hc.continuousAt.eventually (e.open_source.mem_nhds hz)] with w hw
    exact isLocalHomeomorph_costaTorusProjection.apply_localInverseAt_of_mem hw
  obtain ⟨l, _, hl⟩ := costa_lifts_eventually_translation he continuousAt_id hp
  exact ⟨l, hl⟩

lemma contDiffAt_costa_torus_inverse_readout (a z : ℂ)
    (hz : costaTorusProjection z ∈ (isLocalHomeomorph_costaTorusProjection.localInverseAt a).source)
    (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun w ↦ isLocalHomeomorph_costaTorusProjection.localInverseAt a
      (costaTorusProjection w)) z := by
  obtain ⟨l, hl⟩ := costa_torus_inverse_local_translation a z hz
  exact (show ContDiffAt ℝ n (fun w : ℂ ↦ w + (l : ℂ)) z by fun_prop).congr_of_eventuallyEq hl

def costaTorusChart (q : CostaParameterTorus) : OpenPartialHomeomorph CostaParameterTorus ℂ :=
  isLocalHomeomorph_costaTorusProjection.localInverseAt (Quotient.out q)

lemma costaTorusChart_symm (q : CostaParameterTorus) :
    (costaTorusChart q).symm = costaTorusProjection :=
  isLocalHomeomorph_costaTorusProjection.localInverseAt_symm (Quotient.out q)

lemma mem_costaTorusChart_source (q : CostaParameterTorus) : q ∈ (costaTorusChart q).source := by
  have h := isLocalHomeomorph_costaTorusProjection.apply_self_mem_localInverseAt_source (x := Quotient.out q)
  simpa only [costaTorusChart, costaTorusProjection, Quotient.out_eq] using h

instance costaTorusChartedSpace : ChartedSpace ℂ CostaParameterTorus where
  atlas := range costaTorusChart
  chartAt := costaTorusChart
  mem_chart_source := mem_costaTorusChart_source
  chart_mem_atlas q := mem_range_self q

instance costaTorusIsManifold : IsManifold 𝓘(ℝ, ℂ) ∞ CostaParameterTorus := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨q, rfl⟩ := he
  obtain ⟨q', rfl⟩ := he'
  intro z hz
  have hz' : costaTorusProjection z ∈ (costaTorusChart q').source := by
    have hh := hz.1.2
    change (costaTorusChart q).symm z ∈ (costaTorusChart q').source at hh
    rwa [costaTorusChart_symm] at hh
  have h := contDiffAt_costa_torus_inverse_readout (Quotient.out q') z hz' ∞
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℝ ∞ (fun w ↦ costaTorusChart q' ((costaTorusChart q).symm w)) z
  rw [costaTorusChart_symm]
  exact h

end SteklovLean.Costa
