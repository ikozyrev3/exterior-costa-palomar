module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.LpMeasureRestriction

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

@[expose] public section

/-!
# The global Bessel H¹ measure and its ball restrictions

This module places all frequency balls inside one global weighted `L²` space.  The resulting
restriction maps let the compact low-frequency theorem and the high-frequency tail estimate speak
about the same Fourier class.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace SteklovLean.GlobalH1FrequencyMeasure

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The global measure with Bessel `H¹` density. -/
def measure : Measure V :=
  volume.withDensity (fun ξ : V ↦ ENNReal.ofReal (1 + ‖ξ‖ ^ 2))

/-- Unweighted frequency `L²` is dominated by the Bessel `H¹` measure. -/
theorem volume_le : (volume : Measure V) ≤ measure V := by
  calc
    (volume : Measure V) = volume.withDensity 1 := withDensity_one.symm
    _ ≤ measure V := by
      apply withDensity_mono
      filter_upwards with ξ
      rw [Pi.one_apply, ENNReal.one_le_ofReal]
      nlinarith [sq_nonneg ‖ξ‖]

/-- Forget the Bessel weight and read an `H¹` Fourier class in ordinary frequency `L²`. -/
def toFrequencyL2 : Lp ℂ 2 (measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2) (volume_le V)

/-- The physical-space value obtained from a Fourier-side Bessel `H¹` class. -/
def toSpatialL2 : Lp ℂ 2 (measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  (Lp.fourierTransformₗᵢ V ℂ).symm.toLinearIsometry.toContinuousLinearMap.comp
    (toFrequencyL2 V)

/-- The physical value norm is bounded by the Fourier-side `H¹` norm. -/
theorem norm_toSpatialL2_le (f : Lp ℂ 2 (measure V)) : ‖toSpatialL2 V f‖ ≤ ‖f‖ := by
  change ‖(Lp.fourierTransformₗᵢ V ℂ).symm (toFrequencyL2 V f)‖ ≤ ‖f‖
  rw [LinearIsometryEquiv.norm_map]
  exact LpMeasureRestriction.norm_linear_le (𝕜 := ℂ) (volume_le V) f


variable {V}


end SteklovLean.GlobalH1FrequencyMeasure

section AxiomCheck


end AxiomCheck
