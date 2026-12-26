module

public import SteklovLean.RiemannianVolume

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The weighted `L²` space `W^{0,2}_δ` of a Riemannian manifold

* `riemannianMeasure` — the Riemannian measure of a second-countable `C¹` manifold with corners and a continuous metric;
* `weightPow rho s = (ENNReal.ofReal ∘ rho) ^ s` for real `s`; it is finite and positive where `0 < rho`;
* `weightedMeasureOf ν rho δ = ν.withDensity (weightPow rho (2δ))` and the space `WeightedL2`, whose squared norm is
  `∫⁻ |f|² ρ^{2δ} dν`.
-/

open scoped Manifold Topology Bundle ENNReal
open Bundle Set MeasureTheory

namespace SteklovLean

section Volume

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def riemannianMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) : Measure M :=
  (existsUnique_riemannianMeasure (M := M) I μ b).choose

theorem riemannianMeasure_restrict (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) (x : M) :
    (riemannianMeasure (M := M) I μ b).restrict (chartAt H x).source
      = (Measure.map (extChartAt I x).symm
          ((μ.withDensity (riemannianChartDensity I b x)).restrict
            (extChartAt I x).target)).restrict (chartAt H x).source :=
  (existsUnique_riemannianMeasure (M := M) I μ b).choose_spec.1 x

theorem eq_riemannianMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) (ν : Measure M)
    (hν : ∀ x : M, ν.restrict (chartAt H x).source
      = (Measure.map (extChartAt I x).symm
          ((μ.withDensity (riemannianChartDensity I b x)).restrict
            (extChartAt I x).target)).restrict (chartAt H x).source) :
    ν = riemannianMeasure (M := M) I μ b :=
  (existsUnique_riemannianMeasure (M := M) I μ b).choose_spec.2 ν hν

theorem riemannianMeasure_apply (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) (x : M) {s : Set M} (hs : MeasurableSet s)
    (hsub : s ⊆ (chartAt H x).source) :
    riemannianMeasure (M := M) I μ b s
      = ∫⁻ y in extChartAt I x '' s, riemannianChartDensity I b x y ∂μ := by
  obtain ⟨ν, hrestr, happly⟩ := exists_riemannianMeasure_apply (M := M) I μ b
  have hν : ν = riemannianMeasure (M := M) I μ b := by
    refine eq_riemannianMeasure I μ b ν ?_
    intro y
    rw [hrestr y, chartPullback_eq]
  rw [← hν]
  exact happly x s hs hsub

end Volume

/-! ## The weight `ρ ^ s` -/

section Weight

variable {α : Type*}

/-- The `ℝ≥0∞`-valued weight `ρ ^ s`, defined for an arbitrary real exponent `s`
(in the application `s = 2δ + 2j`; for the working weights `δ < 0` this is negative at the low
derivative orders, and it RISES by `2` with each derivative). -/
noncomputable def weightPow (rho : α → ℝ) (s : ℝ) : α → ℝ≥0∞ :=
  fun x ↦ (ENNReal.ofReal (rho x)) ^ s


end Weight

/-! ## The weighted `L²` space `W^{0,2}_δ` -/

section WeightedL2

variable {α : Type*} [MeasurableSpace α]

/-- The measure `ρ^{2δ} dν`.  This is the `k = 0` member of the weighted Sobolev scale:
`‖f‖²_{W^{0,2}_δ} = ∫ |f|² ρ^{2δ} dν`. -/
noncomputable def weightedMeasureOf (ν : Measure α) (rho : α → ℝ) (δ : ℝ) : Measure α :=
  ν.withDensity (weightPow rho (2 * δ))

/-- Membership in `W^{0,2}_δ`. -/
def WeightedMemLp (ν : Measure α) (rho : α → ℝ) (δ : ℝ) (f : α → ℝ) : Prop :=
  MemLp f 2 (weightedMeasureOf ν rho δ)


end WeightedL2

/-! ## The weighted `L²` space of a Riemannian manifold -/

section ManifoldWeighted

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]


end ManifoldWeighted

end SteklovLean

/-! ## Non-vacuity: the weighted `L²` space on `Icc (0:ℝ) 1` -/

noncomputable section

namespace REFW

open REF RefIcc Metric

attribute [local instance] REF.RBstd


/-! ### the total mass is finite and positive -/


/-! ### a concrete non-constant weight, and the weighted space it defines -/


end REFW

end

/-! ####################################################################################
    #   Adversarial probes: what this definition does NOT give                         #
    #################################################################################### -/

open MeasureTheory Set

/-! ### Probe 1.  The exponent, checked by `rfl` rather than by docstring. -/

example {α : Type*} [MeasurableSpace α] (ν : Measure α) (rho : α → ℝ) (δ : ℝ) :
    SteklovLean.weightedMeasureOf ν rho δ
      = ν.withDensity (fun x ↦ (ENNReal.ofReal (rho x)) ^ (2 * δ)) := rfl

example {α : Type*} [MeasurableSpace α] (ν : Measure α) (rho : α → ℝ) (δ : ℝ) (f : α → ℝ) :
    SteklovLean.WeightedMemLp ν rho δ f
      = MemLp f 2 (ν.withDensity (fun x ↦ (ENNReal.ofReal (rho x)) ^ (2 * δ))) := rfl

noncomputable section
namespace REFW
attribute [local instance] REF.RBstd

/-! ### Probe 2.  **δ is inert on this witness**, and provably so.

`Icc 0 1` is compact and `ρ = 1 + x` is bounded above and below, so `memW02_congr` collapses
the whole δ-indexed scale to a single space wearing different names.  This is a limitation of
the *witness*, not of the definition: δ-sensitivity needs an unbounded weight, i.e. a
non-compact end, which is exactly the setting the scale was invented for.  Probe 4 exhibits the
sensitivity on such a weight. -/


/-! ### Probe 3.  Is anything *outside* the space?

The file exhibits only members (`const_memW02`).  Here is a non-member: `f p = 1/p`
on `Icc (0:ℝ) 1`.  It is not in `W^{0,2}_δ` for any `δ`. -/


end REFW
end


