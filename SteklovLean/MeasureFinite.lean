module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import SteklovLean.WeightedL2

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Pointwise
end SteklovLean.Pointwise

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# Local finiteness of the weighted Riemannian measure

This file proves a measure-theoretic premise used by
`SteklovLean.ContGrad.mem_C1d_of_contMDiff`.

For a second-countable, finite-dimensional `C¹` manifold with corners and a continuous Riemannian
metric, the named `riemannianMeasure` is locally finite and therefore finite on compact sets.  The
proof takes an open chart neighbourhood whose image lies in a closed ball, bounds `√det g` there,
and uses that the model Haar measure is finite on the compact ball.  A continuous strictly positive
weight remains locally finite after any real power, including a negative one.

## Limitations

The weighted theorem requires `ρ` to be continuous and strictly positive.  Without positivity, a
negative power of `ENNReal.ofReal ρ` can be `⊤`, so local finiteness would be false.  The measure is constructed in
`SteklovLean.RiemannianVolume`.
-/

open MeasureTheory Set Filter Bundle
open scoped Topology ENNReal Manifold

noncomputable section

namespace SteklovLean

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)

/-- **The Riemannian volume is locally finite.**

LIMITATION: this proves a property of the already constructed measure; it does not construct the
metric or manifold required by the statement. -/
theorem isLocallyFiniteMeasure_riemannianMeasure :
    IsLocallyFiniteMeasure (riemannianMeasure (M := M) I μ b) := by
  refine ⟨fun p ↦ ?_⟩
  let e := extChartAt I p
  let y := e p
  let d := riemannianChartDensity I b p
  let g : E → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (Real.sqrt (chartGram I b p ((extChartAt I p).symm z)).det)
  have hp_src : p ∈ e.source := mem_extChartAt_source p
  have hy_tgt : y ∈ e.target := e.map_source hp_src
  have hdeq : ∀ z ∈ e.target, d z = g z := by
    intro z hz
    change riemannianChartDensity I b p z = _
    rw [riemannianChartDensity_of_mem I b p (by simpa [e] using hz)]
  have hdy : d y ≠ ∞ := by
    rw [hdeq y hy_tgt]
    exact ENNReal.ofReal_ne_top
  have hgy : g y ≠ ∞ := by
    rw [← hdeq y hy_tgt]
    exact hdy
  have hcont : ContinuousWithinAt g e.target y :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_sqrt_det_chartGram I b p)) y (by simpa [e] using hy_tgt)
  have hevent : ∀ᶠ z in 𝓝[e.target] y, g z ≤ g y + 1 :=
    hcont.tendsto.eventually_le_const (ENNReal.lt_add_right hgy one_ne_zero)
  have hevent' : {z | g z ≤ g y + 1} ∈ 𝓝[e.target] y := hevent
  obtain ⟨o, ho, hoo⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hevent'
  obtain ⟨r, hr, hro⟩ := Metric.mem_nhds_iff.mp ho
  let s : Set M := e.source ∩ e ⁻¹' Metric.ball y r
  have hs_open : IsOpen s := isOpen_extChartAt_preimage' p Metric.isOpen_ball
  have hps : p ∈ s := by
    refine ⟨hp_src, ?_⟩
    change e p ∈ Metric.ball y r
    simpa [y] using hr
  have hs_meas : MeasurableSet s := hs_open.measurableSet
  have hs_sub : s ⊆ (chartAt H p).source := by
    intro z hz
    simpa [e, extChartAt_source] using hz.1
  have himage_sub : e '' s ⊆ Metric.closedBall y r := by
    rintro z ⟨w, hw, rfl⟩
    exact Metric.ball_subset_closedBall hw.2
  have hμball : μ (Metric.closedBall y r) ≠ ∞ :=
    (isCompact_closedBall y r).measure_ne_top
  have hμimage : μ (e '' s) ≠ ∞ :=
    ne_top_of_le_ne_top hμball (measure_mono himage_sub)
  have hbound : ∀ z ∈ e '' s, d z ≤ ↑(d y + 1).toNNReal := by
    intro z hz
    have hzt : z ∈ e.target := by
      rcases hz with ⟨w, hw, rfl⟩
      exact e.map_source hw.1
    have hzb : z ∈ Metric.ball y r := by
      rcases hz with ⟨w, hw, rfl⟩
      exact hw.2
    have hle : g z ≤ g y + 1 := hoo ⟨hro hzb, hzt⟩
    rw [← hdeq z hzt, ← hdeq y hy_tgt] at hle
    rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.mpr ⟨hdy, ENNReal.one_ne_top⟩)]
    exact hle
  have hint : ∫⁻ z in e '' s, d z ∂μ < ∞ :=
    setLIntegral_lt_top_of_le_nnreal hμimage ⟨(d y + 1).toNNReal, hbound⟩
  refine ⟨s, hs_open.mem_nhds hps, ?_⟩
  rw [riemannianMeasure_apply I μ b p hs_meas hs_sub]
  simpa [e, d] using hint


/-- The constructed Riemannian measure is positive on every nonempty open set, including at
boundary and corner points.

Unlike `isOpenPosMeasure_riemannianMeasure`, this proof uses the model-with-corners fact that the
extended-chart target is the closure of its interior.  A relative chart neighbourhood of a boundary
point therefore contains a nonempty honest Euclidean open subset of that interior.   -/
theorem isOpenPosMeasure_riemannianMeasure_of_manifold :
    Measure.IsOpenPosMeasure (riemannianMeasure (M := M) I μ b) := by
  refine ⟨?_ ⟩
  intro U hU hUne hzero
  obtain ⟨p, hpU⟩ := hUne
  let e := extChartAt I p
  let s : Set M := (chartAt H p).source ∩ U
  have hs_open : IsOpen s := (chartAt H p).open_source.inter hU
  have hps : p ∈ s := ⟨mem_chart_source H p, hpU⟩
  have hs_mem : s ∈ nhds p := hs_open.mem_nhds hps
  have hs_meas : MeasurableSet s := hs_open.measurableSet
  have hs_sub : s ⊆ (chartAt H p).source := inter_subset_left
  have hsU : s ⊆ U := inter_subset_right
  have hzero_s : riemannianMeasure (M := M) I μ b s = 0 :=
    measure_mono_null hsU hzero
  have hzero_density : (μ.withDensity (riemannianChartDensity I b p)) (e '' s) = 0 := by
    rw [withDensity_apply _ (measurableSet_extChartAt_image (I := I) p hs_meas hs_sub)]
    simpa [e] using (show ∫⁻ y in e '' s, riemannianChartDensity I b p y ∂μ = 0 from by
      rw [← riemannianMeasure_apply I μ b p hs_meas hs_sub]
      exact hzero_s)
  have hzero_support : μ ({y | riemannianChartDensity I b p y ≠ 0} ∩ e '' s) = 0 :=
    (MeasureTheory.withDensity_apply_eq_zero
      (measurable_riemannianChartDensity I b p)).mp hzero_density
  have himage_nhds : e '' s ∈ nhdsWithin (e p) (range I) := by
    rw [← map_extChartAt_nhds (I := I) p, Filter.mem_map]
    exact Filter.mem_of_superset hs_mem (subset_preimage_image e s)
  obtain ⟨o, ho, hoo⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp himage_nhds
  obtain ⟨V, hVo, hVopen, hepV⟩ := mem_nhds_iff.mp ho
  have hep_closure : e p ∈ closure (interior e.target) :=
    extChartAt_target_subset_closure_interior (mem_extChartAt_target (I := I) p)
  obtain ⟨z, hzV, hzint⟩ :=
    (mem_closure_iff_nhds.mp hep_closure) V (hVopen.mem_nhds hepV)
  have hWopen : IsOpen (V ∩ interior e.target) := hVopen.inter isOpen_interior
  have hWne : (V ∩ interior e.target).Nonempty := ⟨z, hzV, hzint⟩
  have hW_support : V ∩ interior e.target ⊆
      {y | riemannianChartDensity I b p y ≠ 0} ∩ e '' s := by
    intro y hy
    refine ⟨ne_of_gt (riemannianChartDensity_pos I b p (interior_subset hy.2)), ?_⟩
    exact hoo ⟨hVo hy.1, extChartAt_target_subset_range p (interior_subset hy.2)⟩
  exact hWopen.measure_ne_zero μ hWne (measure_mono_null hW_support hzero_support)


set_option linter.style.haveILetI false in
/-- **The Riemannian volume is finite on every compact set.**

 -/
theorem isFiniteMeasureOnCompacts_riemannianMeasure :
    IsFiniteMeasureOnCompacts (riemannianMeasure (M := M) I μ b) := by
  letI := isLocallyFiniteMeasure_riemannianMeasure (M := M) I μ b
  infer_instance


end SteklovLean

namespace SteklovLean.MS

open SteklovLean SteklovLean.Pointwise

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
  (rho : M → ℝ) (δ : ℝ)


end SteklovLean.MS

section AxiomCheck


end AxiomCheck
