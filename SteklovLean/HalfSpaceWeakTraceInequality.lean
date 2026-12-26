module

public import SteklovLean.HalfSpaceW22Extension

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HalfSpaceGreenDensityTransfer
end SteklovLean.HalfSpaceGreenDensityTransfer
namespace SteklovLean.HalfSpaceMollifierApprox
end SteklovLean.HalfSpaceMollifierApprox
namespace SteklovLean.HalfSpaceSmoothGreenWitness
end SteklovLean.HalfSpaceSmoothGreenWitness
namespace SteklovLean.HalfSpaceTraceInequality
end SteklovLean.HalfSpaceTraceInequality
namespace SteklovLean.HalfSpaceW22SeamClosure
end SteklovLean.HalfSpaceW22SeamClosure

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The half-space trace inequality for weak limits

The trace inequality of `HalfSpaceTraceInequality` passes from the approximating sequence of a `UpperHalfW22Approx`
to its limit: `L²` convergence implies convergence of the integrals of the squares
(`tendsto_integral_sq_of_tendsto_eLpNorm`).
-/

open MeasureTheory Filter Set Function
open scoped ENNReal Topology ContDiff BigOperators

noncomputable section

namespace SteklovLean.HalfSpaceWeakTraceInequality

open SteklovLean.HalfSpaceW22Extension
open SteklovLean.HalfSpaceW22SeamClosure
open SteklovLean.HalfSpaceSmoothGreenWitness
open SteklovLean.HalfSpaceTraceInequality
open SteklovLean.HalfSpaceGreenDensityTransfer
open SteklovLean.HalfSpaceMollifierApprox

/-! ### `L²` convergence forces convergence of the integrals of the squares -/


/-! ### Membership facts for the smooth approximants -/

/-- Restricted-`L²` membership of a smooth compactly supported field on the upper half plane. -/
theorem memLp_restrict_of_smooth {ψ : CoordinatePlane → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) : MemLp ψ 2 (volume.restrict upperHalfPlane) :=
  (hψ.memLp_of_hasCompactSupport hψc).restrict _

/-! ### The value trace inequality for a weak-`W²,²` element -/

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {hh : Fin 2 → Fin 2 → CoordinatePlane → ℝ}


/-! ### The conormal trace inequality for a weak-`W²,²` element -/


/-! ### Restated on the Green carrier the reduction consumes -/


/-! ### Non-vacuity: the genuine mollifier inhabitant with a nonzero trace -/


/-! ### The trace into `L²(∂)`

The norm in `Lp ℝ 2 volume` of the boundary trace of a smooth compactly supported field is bounded by the square root
of its energy on the upper half plane. -/


end SteklovLean.HalfSpaceWeakTraceInequality

section AxiomCheck
open SteklovLean.HalfSpaceWeakTraceInequality


end AxiomCheck
