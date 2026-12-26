module

public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import SteklovLean.ImmersionNormalProjection

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

@[expose] public section

/-!
# Distinct immersed tangent planes span ambient three-space

At a two-source contact, unequal tangent planes make the differential of the
difference map surjective. This file proves the finite-dimensional plane
statement for the actual differentials. It does not assert that a contact
occurs or apply an inverse function theorem.
-/

noncomputable section

open Manifold

namespace SteklovLean.ImmersionTangentPlaneTransversality

open ImmersionCoordinates
open ImmersionInducedMetric
open ImmersionDifferentialInjective
open ImmersionNormalProjection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] in
/-- The genuine tangent image of a two-dimensional immersion is a plane. -/
theorem finrank_tangentImage (hE : Module.finrank ℝ E = 2)
    (F : C2Immersion (M := M) I) (p : M) :
    Module.finrank ℝ (tangentImage F p) = 2 := by
  rw [tangentImage, LinearMap.finrank_range_of_inj
    (ambientDifferential_injective F p)]
  exact (VectorBundle.finrank_eq ℝ E (TangentSpace I) p).trans hE


end SteklovLean.ImmersionTangentPlaneTransversality
