module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import SteklovLean.ChartTransport
public import SteklovLean.Costa.CostaPotentialIntegrability

@[expose] public section

/-! # The actual Costa area measure in the saddle chart

This file connects the canonical Riemannian area on the regular quotient
carrier to the genuine local saddle chart. The chart is kept distinct from
the preferred `chartAt` coordinates used to define the manifold measure.
-/

noncomputable section
set_option linter.style.haveILetI false
namespace SteklovLean.Costa

open Bundle Filter MeasureTheory Manifold Metric Set
open scoped Topology ENNReal
open SteklovLean.ImmersionPullbackMetric

local notation "J" => 𝓘(ℝ, ℂ)
local notation "b" => Complex.basisOneI

local instance costaIndexChartMeasureRiemannianBundle :
    RiemannianBundle (fun q : costaRegularTorusOpen => TangentSpace J q) :=
  costaIntrinsicRiemannianBundle

local instance costaIndexChartMeasureContinuousRiemannianBundle :
    IsContinuousRiemannianBundle ℂ (fun q : costaRegularTorusOpen => TangentSpace J q) := by
  exact costaIntrinsicContinuousRiemannianBundle

/-- The canonical Costa area measure evaluates on every measurable subset of
a preferred manifold chart by the actual metric density in that chart. -/
theorem costaInducedAreaMeasure_apply_chart (p : costaRegularTorusOpen)
    {s : Set costaRegularTorusOpen} (hs : MeasurableSet s)
    (hsub : s ⊆ (chartAt ℂ p).source) :
    costaInducedAreaMeasure s =
      ∫⁻ y in extChartAt J p '' s,
        SteklovLean.riemannianChartDensity J b p y ∂(Module.Basis.addHaar b) := by
  letI := costaIndexChartMeasureRiemannianBundle
  letI := costaIndexChartMeasureContinuousRiemannianBundle
  obtain ⟨ν, hν, happly⟩ := SteklovLean.exists_riemannianMeasure_apply
    (M := costaRegularTorusOpen) J
    (Module.Basis.addHaar b) b
  have hν' : ∀ x : costaRegularTorusOpen,
      ν.restrict (chartAt ℂ x).source =
        (Measure.map (extChartAt J x).symm
          (((Module.Basis.addHaar b).withDensity
            (SteklovLean.riemannianChartDensity J b x)).restrict
              (extChartAt J x).target)).restrict (chartAt ℂ x).source := by
    intro x
    rw [hν x, SteklovLean.chartPullback_eq]
  have harea : ∀ x : costaRegularTorusOpen,
      costaInducedAreaMeasure.restrict (chartAt ℂ x).source =
        (Measure.map (extChartAt J x).symm
          (((Module.Basis.addHaar b).withDensity
            (SteklovLean.riemannianChartDensity J b x)).restrict
              (extChartAt J x).target)).restrict (chartAt ℂ x).source := by
    intro x
    exact (SteklovLean.existsUnique_riemannianMeasure (M := costaRegularTorusOpen) J
      (Module.Basis.addHaar b) b).choose_spec.1 x
  have hmeasure : ν = costaInducedAreaMeasure :=
    (SteklovLean.existsUnique_riemannianMeasure (M := costaRegularTorusOpen) J
      (Module.Basis.addHaar b) b).unique hν' harea
  rw [← hmeasure]
  exact happly p s hs hsub

/-- Nonnegative integrands on an actual Costa chart patch can be evaluated
in the preferred manifold coordinates with the canonical Riemannian density.
This is the integral-level chart transport; it does not yet rewrite the
preferred-coordinate Jacobian as the saddle graph density. -/
theorem costaInducedAreaMeasure_lintegral_chart (p : costaRegularTorusOpen)
    {s : Set costaRegularTorusOpen} (hs : MeasurableSet s)
    (hsub : s ⊆ (chartAt ℂ p).source)
    (f : costaRegularTorusOpen → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x in s, f x ∂costaInducedAreaMeasure =
      ∫⁻ y in (extChartAt J p).target,
        (s.indicator f) ((extChartAt J p).symm y) *
          SteklovLean.riemannianChartDensity J b p y ∂(Module.Basis.addHaar b) := by
  letI : RiemannianBundle (fun q : costaRegularTorusOpen => TangentSpace J q) :=
    costaIntrinsicRiemannianBundle
  letI : IsContinuousRiemannianBundle ℂ
      (fun q : costaRegularTorusOpen => TangentSpace J q) := by
    exact costaIntrinsicContinuousRiemannianBundle
  have hindicator : Measurable (s.indicator f) := hf.indicator hs
  have hmeasure : costaInducedAreaMeasure =
      SteklovLean.riemannianMeasure (M := costaRegularTorusOpen) J
        (Module.Basis.addHaar b) b := rfl
  have hleft :
      ∫⁻ x in (chartAt ℂ p).source, (s.indicator f) x ∂costaInducedAreaMeasure =
        ∫⁻ x in s, f x ∂costaInducedAreaMeasure := by
    rw [setLIntegral_indicator hs, inter_eq_left.mpr hsub]
  calc
    ∫⁻ x in s, f x ∂costaInducedAreaMeasure =
        ∫⁻ x in (chartAt ℂ p).source, (s.indicator f) x ∂costaInducedAreaMeasure := hleft.symm
    _ = ∫⁻ y in (extChartAt J p).target,
        (s.indicator f) ((extChartAt J p).symm y) *
          SteklovLean.riemannianChartDensity J b p y
          ∂(Module.Basis.addHaar b) := by
      rw [hmeasure]
      exact SteklovLean.ChartTransport.lintegral_riemannianMeasure_chart
        J (Module.Basis.addHaar b) b p hindicator

set_option backward.isDefEq.respectTransparency false in
/-- The preferred Costa chart has the identity tangent frame because its
covering readout differs locally from the chosen lift by a lattice translation. -/
lemma costaIndex_preferredChartFrame_identity (q p : costaRegularTorusOpen)
    (hp : p ∈ (chartAt ℂ q).source) :
    SteklovLean.chartFrame J q p = (1 : ℂ →L[ℝ] ℂ) := by
  letI := costaIndexChartMeasureRiemannianBundle
  letI := costaIndexChartMeasureContinuousRiemannianBundle
  have hcoord : tangentCoordChange J p q p = (1 : ℂ →L[ℝ] ℂ) := by
    ext v
    rw [← mfderiv_chartAt_eq_tangentCoordChange (hsrc := hp)]
    exact mvfderiv_costa_source_chart q p hp v
  have hp' : p ∈ (extChartAt J q).source := by
    simpa only [extChartAt_source] using hp
  have hleft := SteklovLean.chartFrame_leftInverse J (x := q) (p := p) hp'
  rw [hcoord] at hleft
  simpa [ContinuousLinearMap.one_def] using hleft

/-- In preferred Costa coordinates, the actual Riemannian chart density is
the conformal metric factor. This is the pointwise metric contribution in the
area-coordinate change. -/
lemma costaIndex_preferredChartDensity (q p : costaRegularTorusOpen)
    (hp : p ∈ (chartAt ℂ q).source) :
    SteklovLean.riemannianChartDensity J b q (extChartAt J q p) =
      ENNReal.ofReal (costaConformalMetricFactor p) := by
  letI := costaIndexChartMeasureRiemannianBundle
  letI := costaIndexChartMeasureContinuousRiemannianBundle
  have hframe := costaIndex_preferredChartFrame_identity q p hp
  have hentry (i j : Fin 2) :
      SteklovLean.chartGram J b q p i j =
        costaConformalMetricFactor p * inner ℝ (b i) (b j) := by
    rw [SteklovLean.chartGram_apply]
    simp only [SteklovLean.chartFrameFib_eq, hframe]
    exact costaIntrinsic_inner_eq_flat p (b i) (b j)
  have hdet : (SteklovLean.chartGram J b q p).det =
      (costaConformalMetricFactor p) ^ 2 := by
    rw [Matrix.det_fin_two, hentry 0 0, hentry 1 1, hentry 0 1, hentry 1 0]
    change (costaConformalMetricFactor p * inner ℝ (b 0) (b 0)) *
        (costaConformalMetricFactor p * inner ℝ (b 1) (b 1)) -
      (costaConformalMetricFactor p * inner ℝ (b 0) (b 1)) *
        (costaConformalMetricFactor p * inner ℝ (b 1) (b 0)) = _
    simp [Complex.coe_basisOneI]
    ring
  rw [SteklovLean.riemannianChartDensity_of_mem J b q
    ((extChartAt J q).map_source (by simpa only [extChartAt_source] using hp)),
    (show (extChartAt J q).symm (extChartAt J q p) = p from
      (extChartAt J q).left_inv (by simpa only [extChartAt_source] using hp)),
    hdet]
  rw [Real.sqrt_sq_eq_abs, abs_of_pos (costaConformalMetricFactor_pos p)]


end SteklovLean.Costa


