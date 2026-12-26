module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.L2Space

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.WeakDeriv
end SteklovLean.WeakDeriv

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# Meyers–Serrin on a vector space

A function with a weak derivative is approximated in the Sobolev norm by smooth functions. The proof uses
`SteklovLean.WeakDeriv`, the weak derivative and its commutation with convolution, and `SteklovLean.Mollify`, the convergence of
mollifications in `L²`. The key identity is `∂ᵥ(u ⋆ φ) = (∂ᵥu) ⋆ φ`, which holds pointwise. The approximation is stated
with `eLpNorm` in `ℝ≥0∞`, not with `toReal`, which is zero at infinity.
-/

open MeasureTheory Filter Set Function ContinuousLinearMap
open scoped Convolution ENNReal Topology ContDiff

noncomputable section

namespace SteklovLean.MeyersSerrin

open SteklovLean.WeakDeriv

/-! ## 0. Reconciling the two sides of the convolution

`SteklovLean.Mollify` mollifies with the bump on the **left**, `φ ⋆ u`; Mathlib's
`HasCompactSupport.contDiff_convolution_right` wants it on the **right**, `u ⋆ φ`.  For a scalar
kernel the two agree, because `lsmul ℝ ℝ` is symmetric. -/

/-- Multiplication of reals is a symmetric bilinear map. -/
theorem lsmul_real_flip : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ := by
  ext
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Convolution of real-valued functions is commutative.**  `Mathlib`'s `convolution_flip`
plus `lsmul_real_flip`. -/
theorem convolution_comm_real (f h : E → ℝ) :
    h ⋆[lsmul ℝ ℝ, μ] f = f ⋆[lsmul ℝ ℝ, μ] h := by
  have H := convolution_flip (L := (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) (μ := μ) (f := f) (g := h)
  rwa [lsmul_real_flip] at H


/-! ## 1. The derivative of a mollification -/


/-! ## 2. The assembly -/


/-! ## 3. Keeping the mollification inside an open set

The classical Meyers–Serrin theorem is about an arbitrary open `Ω`, and mollification does not
respect `Ω` — a mollified function spreads.  It spreads by at most the radius of the bump, so for a
function with compact support inside `Ω` a small enough radius keeps it there.  This is the local
step a partition of unity is built on, and the step a chart of a manifold needs. -/


/-! ## 4. Meyers–Serrin, unconditionally -/


/-! A measure-theoretic consumer of the supported construction. -/


end SteklovLean.MeyersSerrin

section AxiomCheck


end AxiomCheck
