module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.CompactSupportL2ToL1

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

@[expose] public section

/-!
# Fourier Rellich compactness for a common spatial support

This file defines the Fourier-side `H²` subspace whose inverse Plancherel transforms are supported
in one measurable finite-measure set.  It packages the exact restriction and zero-extension maps
used to factor every bounded-frequency part through the compact-support Fourier operator.
-/

noncomputable section

open MeasureTheory Metric Set Filter FourierTransform
open scoped ENNReal Real BoundedContinuousFunction

namespace SteklovLean.CompactSupportH2Rellich

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {K : Set V} (hK : MeasurableSet K) [IsFiniteMeasure (volume.restrict K)]


/-- The `L¹` and `L²` zero extensions of the same restricted `L²` class have the same
representative. -/
theorem compactSupport_coe_ae_zeroExtension (u : Lp ℂ 2 (volume.restrict K)) :
    (CompactSupportL2ToL1.compactSupport (𝕜 := ℂ) volume hK u : V → ℂ) =ᵐ[volume]
      (RestrictedLpZeroExtension.zeroExtension (𝕜 := ℂ) (p := 2) volume hK u : V → ℂ) := by
  exact (CompactSupportL2ToL1.compactSupport_coe_ae (𝕜 := ℂ) volume hK u).trans
    (RestrictedLpZeroExtension.zeroExtension_coe_ae (𝕜 := ℂ) (p := 2) volume hK u
      Filter.EventuallyEq.rfl).symm


end SteklovLean.CompactSupportH2Rellich

section AxiomCheck


end AxiomCheck
