module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.L2Space

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The derivative is closable

If `Cⁿ` functions tend to zero while their derivatives converge, the limit of the derivatives is zero, in a
finite-dimensional real vector space. The proof integrates by parts against a test function and uses the
fundamental lemma of the calculus of variations.
-/

open MeasureTheory Filter Set Function
open scoped Topology ContDiff

noncomputable section

namespace SteklovLean.EuclideanClosable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ## 1. The test functions -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- the directional derivative of a test function is a test function -/
theorem contDiff_fderiv_apply {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : E) :
    ContDiff ℝ ∞ (fun x ↦ fderiv ℝ φ x v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hφ.fderiv_right (by simp))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasCompactSupport_fderiv_apply {φ : E → ℝ}
    (hφc : HasCompactSupport φ) (v : E) : HasCompactSupport (fun x ↦ fderiv ℝ φ x v) :=
  (hφc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ ↦ L v) rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tsupport_fderiv_apply_subset {φ : E → ℝ} (v : E) :
    tsupport (fun x ↦ fderiv ℝ φ x v) ⊆ tsupport φ := by
  have h1 : support (fun x ↦ fderiv ℝ φ x v) ⊆ tsupport φ := by
    intro x hx
    refine support_fderiv_subset ℝ ?_
    simp only [mem_support] at hx ⊢
    intro hcon
    exact hx (by rw [hcon]; rfl)
  exact closure_minimal h1 isClosed_closure

/-! ## 2. Gluing a locally continuous factor against a compactly supported one -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- a product with a test function supported inside `U` is globally continuous as soon as the
other factor is continuous **on `U`** -- which is all a coordinate representation is -/
theorem continuous_mul_of_continuousOn {U : Set E} (hU : IsOpen U) {f φ : E → ℝ}
    (hf : ContinuousOn f U) (hφ : Continuous φ) (hsupp : tsupport φ ⊆ U) :
    Continuous (fun x ↦ f x * φ x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact ((hf.continuousAt (hU.mem_nhds hx)).mul hφ.continuousAt)
  · have hx' : x ∉ tsupport φ := fun h ↦ hx (hsupp h)
    have hnhds : (tsupport φ)ᶜ ∈ 𝓝 x := (isClosed_tsupport φ).isOpen_compl.mem_nhds hx'
    refine ContinuousAt.congr (continuousAt_const (y := (0:ℝ))) ?_
    filter_upwards [hnhds] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

/-! ## 3. Integration by parts against a test function -/

/-- **Integration by parts.**  The boundary term is absent because the test function has compact
support, and all three integrability side conditions of Mathlib's theorem are automatic.  The
hypotheses on `f` are the ones that actually arise: differentiable, with `f` and the directional
derivative continuous — *not* `ContDiff`, which a function in a Sobolev carrier need not be. -/
theorem integral_fderiv_mul_test (v : E) {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hfd : ∀ x ∈ U, DifferentiableAt ℝ f x) (hfc : ContinuousOn f U)
    (hdfc : ContinuousOn (fun x ↦ fderiv ℝ f x v) U) {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ U) :
    ∫ x, (fderiv ℝ f x v) * φ x ∂μ = - ∫ x, f x * (fderiv ℝ φ x v) ∂μ := by
  have hφcont : Continuous φ := hφ.continuous
  have hdφcont : Continuous (fun x ↦ fderiv ℝ φ x v) := (contDiff_fderiv_apply hφ v).continuous
  have hdφc : HasCompactSupport (fun x ↦ fderiv ℝ φ x v) :=
    hasCompactSupport_fderiv_apply hφc v
  have hdsupp : tsupport (fun x ↦ fderiv ℝ φ x v) ⊆ U :=
    (tsupport_fderiv_apply_subset v).trans hsupp
  have h1 : Integrable (fun x ↦ (fderiv ℝ f x v) * φ x) μ :=
    (continuous_mul_of_continuousOn hU hdfc hφcont hsupp).integrable_of_hasCompactSupport
      hφc.mul_left
  have h2 : Integrable (fun x ↦ f x * (fderiv ℝ φ x v)) μ :=
    (continuous_mul_of_continuousOn hU hfc hdφcont hdsupp).integrable_of_hasCompactSupport
      hdφc.mul_left
  have h3 : Integrable (fun x ↦ f x * φ x) μ :=
    (continuous_mul_of_continuousOn hU hfc hφcont hsupp).integrable_of_hasCompactSupport
      hφc.mul_left
  have hd1 : ∀ x ∈ tsupport φ, DifferentiableAt ℝ f x := fun x hx ↦ hfd x (hsupp hx)
  have hd2 : ∀ x ∈ tsupport f, DifferentiableAt ℝ φ x :=
    fun x _ ↦ (hφ.differentiable (by simp)).differentiableAt
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := μ) (f := f) (g := φ) (v := v) h1 h2 h3 hd1 hd2
  linarith [this]

/-! ## 3. Closability -/


/-! ## 4. The `L²` form

Testing hypotheses are what the proof wants; `L²` convergence is what an application has.  Hölder
turns one into the other. -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- the pairing of an `L²` function with a test function is controlled by the `L²` norm -/
theorem abs_integral_mul_le {g φ : E → ℝ} (hg : MemLp g 2 μ) (hφ : MemLp φ 2 μ) :
    |∫ x, g x * φ x ∂μ| ≤ (eLpNorm g 2 μ).toReal * (eLpNorm φ 2 μ).toReal := by
  have hinner : (inner ℝ (hg.toLp g) (hφ.toLp φ) : ℝ) = ∫ x, g x * φ x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hφ.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
    simp [RCLike.inner_apply, mul_comm]
  rw [← hinner]
  have := abs_real_inner_le_norm (hg.toLp g) (hφ.toLp φ)
  rwa [Lp.norm_toLp, Lp.norm_toLp] at this


/-! ## 5. The localised `L²` form

The shape an application on a manifold meets: the functions live on an open set `U` and the `L²`
bounds are available on a measurable `S ⊇ U` — in practice a compact piece of a chart. -/


end SteklovLean.EuclideanClosable

section AxiomCheck


end AxiomCheck
