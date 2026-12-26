module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import SteklovLean.EuclideanClosable

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HalfSpaceSmoothGreenWitness
end SteklovLean.HalfSpaceSmoothGreenWitness
namespace SteklovLean.HalfSpaceTraceInequality
end SteklovLean.HalfSpaceTraceInequality
namespace SteklovLean.HalfSpaceW22Extension
end SteklovLean.HalfSpaceW22Extension
namespace SteklovLean.HalfSpaceW22SeamClosure
end SteklovLean.HalfSpaceW22SeamClosure

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The half-space Green identities for a weak `W²,²` element, by density

`UpperHalfW22Approx` is a smooth compactly supported sequence with its `L²` limits of the value and the jets on
the upper half plane and its `L²(ℝ)` limits of the boundary traces. `UpperHalfW22Approx.toUpperGreenW22Data` passes the
two Green identities of the sequence to the limit. The tools are `integral_mul_tendsto`, convergence of pairings under `L²`
convergence, and `l2_traceDiff_sq_le`, the trace inequality for a difference.
-/

open MeasureTheory Set Function Filter
open scoped ENNReal Topology ContDiff BigOperators

noncomputable section

namespace SteklovLean.HalfSpaceGreenDensityTransfer

open SteklovLean.HalfSpaceW22Extension
open SteklovLean.HalfSpaceW22SeamClosure
open SteklovLean.HalfSpaceSmoothGreenWitness
open SteklovLean.HalfSpaceTraceInequality

/-! ### The `L²` limit-passage primitive -/

/-- **`L²`-continuity of the pairing.**  If `aₙ → a∞` in `L²(μ)` (measured by the `toReal` `L²` norm
of the difference) and `w ∈ L²(μ)`, then `∫ aₙ·w → ∫ a∞·w`.  Proved from Cauchy–Schwarz
(`abs_integral_mul_le`) and the squeeze theorem, exactly the idiom of
`EuclideanClosable.ae_eq_zero_of_tendsto_L2`.  Stated over an arbitrary measurable space so it serves
both the interior (`CoordinatePlane`) and boundary (`ℝ`) pairings. -/
theorem integral_mul_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : ℕ → α → ℝ} {b w : α → ℝ}
    (hw : MemLp w 2 μ) (ha : ∀ n, MemLp (a n) 2 μ) (hb : MemLp b 2 μ)
    (hconv : Tendsto (fun n => (eLpNorm (fun x => a n x - b x) 2 μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, a n x * w x ∂μ) atTop (𝓝 (∫ x, b x * w x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero
    (g := fun n => (eLpNorm (fun x => a n x - b x) 2 μ).toReal * (eLpNorm w 2 μ).toReal)
    (fun n => norm_nonneg _) (fun n => ?_) ?_
  · have h1 : Integrable (fun x => a n x * w x) μ := (ha n).integrable_mul hw
    have h2 : Integrable (fun x => b x * w x) μ := hb.integrable_mul hw
    have hsub : (∫ x, a n x * w x ∂μ) - ∫ x, b x * w x ∂μ
        = ∫ x, (a n x - b x) * w x ∂μ := by
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (.of_forall fun x => ?_)
      ring
    rw [Real.norm_eq_abs, hsub]
    exact SteklovLean.EuclideanClosable.abs_integral_mul_le ((ha n).sub hb) hw
  · simpa using hconv.mul_const ((eLpNorm w 2 μ).toReal)

/-! ### The trace is Cauchy-continuous in the `H¹` seminorm -/


/-! ### The concrete approximation datum -/


/-! ### Non-vacuity: the smooth constant sequence inhabits the datum -/


end SteklovLean.HalfSpaceGreenDensityTransfer

section AxiomCheck
open SteklovLean.HalfSpaceGreenDensityTransfer


end AxiomCheck
