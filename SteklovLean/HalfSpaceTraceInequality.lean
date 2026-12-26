module

public import SteklovLean.HalfSpaceSmoothGreenWitness

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The half-space `L²` trace inequality

`l2_trace_sq_le`: for a smooth compactly supported `ψ` on the plane,
`∫ t, ψ(0,t)² ≤ ∫_{x₀≥0} ψ² + ∫_{x₀≥0} (∂₀ψ)²`. It follows from the Green identity for the pair `(ψ, ψ)` and
`-2ab ≤ a² + b²`.
-/

open MeasureTheory Set Function
open scoped ENNReal Topology ContDiff BigOperators

noncomputable section

namespace SteklovLean.HalfSpaceTraceInequality

open SteklovLean.HalfSpaceW22Extension
open SteklovLean.HalfSpaceW22SeamClosure
open SteklovLean.HalfSpaceSmoothGreenWitness

/-- **The half-space `L²` trace inequality.**  For a smooth compactly-supported field `ψ` on the
plane, the squared `L²` norm of its boundary trace `t ↦ ψ (0,t)` is bounded by the upper-half-plane
`H¹` Dirichlet energy of `ψ` (with constant `1`):
`∫ t, ψ(0,t)² ≤ ∫_{x₀≥0} ψ² + ∫_{x₀≥0} (∂₀ψ)²`.

Proof: the one-sided Green identity `green_of_smooth` with test `φ = ψ` and direction `i = 0` gives
`∫ ψ ∂₀ψ = -(∫ t, ψ(0,t)²) - ∫ ∂₀ψ · ψ`, i.e. `∫ t, ψ(0,t)² = -2 ∫ ψ ∂₀ψ`; the pointwise Young
estimate `-2ab ≤ a² + b²` (from `(a+b)² ≥ 0`) then bounds the integrand. -/
theorem l2_trace_sq_le {ψ : CoordinatePlane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ t, (ψ (boundaryPoint t)) ^ 2 ≤
      (∫ x, (ψ x) ^ 2 ∂(volume.restrict upperHalfPlane)) +
        ∫ x, (fderiv ℝ ψ x (coordinateAxis 0)) ^ 2 ∂(volume.restrict upperHalfPlane) := by
  simp only [pow_two]
  -- Continuity / compact support of the field and its normal derivative.
  have hcont_ψ : Continuous ψ := hψ.continuous
  have hcont_d : Continuous (fun x => fderiv ℝ ψ x (coordinateAxis 0)) :=
    (EuclideanClosable.contDiff_fderiv_apply hψ (coordinateAxis 0)).continuous
  have hcs_d : HasCompactSupport (fun x => fderiv ℝ ψ x (coordinateAxis 0)) :=
    EuclideanClosable.hasCompactSupport_fderiv_apply hψc (coordinateAxis 0)
  -- Integrability of the three relevant quadratic densities on the upper half plane.
  have hint_ψ2 : Integrable (fun x => ψ x * ψ x) (volume.restrict upperHalfPlane) :=
    ((hcont_ψ.mul hcont_ψ).integrable_of_hasCompactSupport
      hψc.mul_right).mono_measure Measure.restrict_le_self
  have hint_d2 : Integrable
      (fun x => fderiv ℝ ψ x (coordinateAxis 0) * fderiv ℝ ψ x (coordinateAxis 0))
      (volume.restrict upperHalfPlane) :=
    ((hcont_d.mul hcont_d).integrable_of_hasCompactSupport
      hcs_d.mul_right).mono_measure Measure.restrict_le_self
  have hint_ψd : Integrable (fun x => ψ x * fderiv ℝ ψ x (coordinateAxis 0))
      (volume.restrict upperHalfPlane) :=
    ((hcont_ψ.mul hcont_d).integrable_of_hasCompactSupport
      hψc.mul_right).mono_measure Measure.restrict_le_self
  -- The one-sided Green identity with test φ = ψ, direction 0.
  have hg := green_of_smooth hψ hψc (0 : Fin 2) hψ hψc
  simp only [reduceIte] at hg
  -- Commute the interior product so both copies match.
  have hAA' : (∫ x, fderiv ℝ ψ x (coordinateAxis 0) * ψ x ∂(volume.restrict upperHalfPlane))
      = ∫ x, ψ x * fderiv ℝ ψ x (coordinateAxis 0) ∂(volume.restrict upperHalfPlane) :=
    integral_congr_ae (.of_forall fun x => mul_comm _ _)
  rw [hAA'] at hg
  -- Hence the boundary square equals `-2 ∫ ψ ∂₀ψ`.
  have hB : (∫ t, ψ (boundaryPoint t) * ψ (boundaryPoint t))
      = -2 * ∫ x, ψ x * fderiv ℝ ψ x (coordinateAxis 0) ∂(volume.restrict upperHalfPlane) := by
    linarith [hg]
  -- Pointwise Young estimate, integrated.
  have hmono : ∫ x, (-2 : ℝ) * (ψ x * fderiv ℝ ψ x (coordinateAxis 0))
        ∂(volume.restrict upperHalfPlane)
      ≤ ∫ x, ψ x * ψ x
          + fderiv ℝ ψ x (coordinateAxis 0) * fderiv ℝ ψ x (coordinateAxis 0)
        ∂(volume.restrict upperHalfPlane) := by
    refine integral_mono (hint_ψd.const_mul _) (hint_ψ2.add hint_d2) ?_
    intro x
    nlinarith [sq_nonneg (ψ x + fderiv ℝ ψ x (coordinateAxis 0))]
  have hsplit : (∫ x, ψ x * ψ x
          + fderiv ℝ ψ x (coordinateAxis 0) * fderiv ℝ ψ x (coordinateAxis 0)
        ∂(volume.restrict upperHalfPlane))
      = (∫ x, ψ x * ψ x ∂(volume.restrict upperHalfPlane))
        + ∫ x, fderiv ℝ ψ x (coordinateAxis 0) * fderiv ℝ ψ x (coordinateAxis 0)
          ∂(volume.restrict upperHalfPlane) :=
    integral_add hint_ψ2 hint_d2
  rw [hB, ← integral_const_mul]
  exact le_trans hmono (le_of_eq hsplit)


end SteklovLean.HalfSpaceTraceInequality

section AxiomCheck
open SteklovLean.HalfSpaceTraceInequality


end AxiomCheck
