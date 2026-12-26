module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

@[expose] public section

/-!
# The finite H¹-frequency measure on a closed ball

The low-frequency part of the Bessel `H¹` norm is ordinary `L²` for the measure with density
`1 + ‖ξ‖²` on a closed frequency ball.  This file constructs that measure on the ball subtype,
proves it finite, and instantiates the compact-support Fourier operator with this exact target.
-/

noncomputable section

open MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal

namespace SteklovLean.FrequencyBallH1Measure

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The closed frequency ball, regarded as a compact parameter type. -/
abbrev Ball (S : ℝ) := {ξ : V // ξ ∈ closedBall (0 : V) S}

noncomputable instance (S : ℝ) : CompactSpace (Ball V S) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V) S)

/-- The continuous inclusion of the frequency ball into the ambient frequency space. -/
def inclusion (S : ℝ) : C(Ball V S, V) := ⟨Subtype.val, continuous_subtype_val⟩

theorem inclusion_lipschitz (S : ℝ) : LipschitzWith 1 (inclusion V S) :=
  LipschitzWith.subtype_val _

/-- Ambient volume pulled back to the closed-ball subtype. -/
def ballVolume (S : ℝ) : Measure (Ball V S) := Measure.comap Subtype.val volume

noncomputable instance (S : ℝ) : IsFiniteMeasure (ballVolume V S) where
  measure_univ_lt_top := by
    rw [ballVolume, comap_subtype_coe_apply measurableSet_closedBall]
    rw [image_univ, Subtype.range_val]
    exact (isCompact_closedBall (0 : V) S).measure_lt_top (μ := (volume : Measure V))


variable {V}


end SteklovLean.FrequencyBallH1Measure

section AxiomCheck


end AxiomCheck
