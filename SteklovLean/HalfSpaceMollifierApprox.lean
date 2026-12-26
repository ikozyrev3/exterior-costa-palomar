module

public import SteklovLean.HalfSpaceW22Extension
public import SteklovLean.MeyersSerrin
public import SteklovLean.Mollify

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HalfSpaceGreenDensityTransfer
end SteklovLean.HalfSpaceGreenDensityTransfer
namespace SteklovLean.HalfSpaceSmoothGreenWitness
end SteklovLean.HalfSpaceSmoothGreenWitness
namespace SteklovLean.HalfSpaceTraceInequality
end SteklovLean.HalfSpaceTraceInequality
namespace SteklovLean.HalfSpaceW22SeamClosure
end SteklovLean.HalfSpaceW22SeamClosure
namespace SteklovLean.WeakDeriv
end SteklovLean.WeakDeriv

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# Mollifiers on the half plane

`toReal_eLpNorm_sq` relates the `L²` norm to the integral of the square. `tendsto_valueTrace`: if a smooth
compactly supported sequence and its normal derivative converge in `L²` of the upper half plane, the boundary values converge
in `L²(ℝ)`. The mollified sequence `f ⋆ φₙ` of a compactly supported `L²` field with weak derivatives converges in `L²`,
together with its derivatives.
-/

open MeasureTheory Filter Set Function ContinuousLinearMap
open scoped Convolution ENNReal Topology ContDiff BigOperators

noncomputable section

namespace SteklovLean.HalfSpaceMollifierApprox

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000

open SteklovLean.HalfSpaceW22Extension
open SteklovLean.HalfSpaceW22SeamClosure
open SteklovLean.HalfSpaceSmoothGreenWitness
open SteklovLean.HalfSpaceTraceInequality
open SteklovLean.HalfSpaceGreenDensityTransfer
open SteklovLean.MeyersSerrin
open SteklovLean.WeakDeriv

/-! ### The `eLpNorm` ↔ `∫ u²` bridge -/

/-- **The real `L²` norm squared is the integral of the square.**  Proved through the `L2`
inner-product space: `‖toLp u‖² = ⟪toLp u, toLp u⟫ = ∫ (toLp u)² = ∫ u²`, and `‖toLp u‖` is
`(eLpNorm u 2 μ).toReal`. -/
theorem toReal_eLpNorm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → ℝ}
    (hu : MemLp u 2 μ) : (eLpNorm u 2 μ).toReal ^ 2 = ∫ a, (u a) ^ 2 ∂μ := by
  have hnorm : ‖hu.toLp u‖ = (eLpNorm u 2 μ).toReal := by
    rw [Lp.norm_def]; exact congrArg _ (eLpNorm_congr_ae hu.coeFn_toLp)
  have hsq : ‖hu.toLp u‖ ^ 2 = ∫ a, ((hu.toLp u) a) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    simp_rw [RCLike.inner_apply, conj_trivial, ← pow_two]
  rw [← hnorm, hsq]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with a ha
  rw [ha]

/-- The real `L²` norm is the square root of the integral of the square. -/
theorem toReal_eLpNorm_eq_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → ℝ}
    (hu : MemLp u 2 μ) : (eLpNorm u 2 μ).toReal = Real.sqrt (∫ a, (u a) ^ 2 ∂μ) := by
  rw [← toReal_eLpNorm_sq hu, Real.sqrt_sq ENNReal.toReal_nonneg]

/-! ### `L²(upper half plane)` convergence from whole-plane convergence -/


/-- Whole-plane `L²` convergence of a sequence to `0` gives `.toReal` convergence on the restricted
upper-half-plane measure (restriction only shrinks the norm). -/
theorem restrict_toReal_tendsto_of_volume {a : ℕ → CoordinatePlane → ℝ}
    (h : Tendsto (fun n => eLpNorm (a n) 2 (volume : Measure CoordinatePlane)) atTop (𝓝 0)) :
    Tendsto (fun n => (eLpNorm (a n) 2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
  have hrestr : Tendsto (fun n => eLpNorm (a n) 2 (volume.restrict upperHalfPlane)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun n => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have h2 := (ENNReal.tendsto_toReal (by simp)).comp hrestr
  exact h2

/-! ### The boundary trace convergence lemma -/


/-! ### The mollifier sequence -/

/-- The mollifier bump of outer radius `1/(n+1)` on the coordinate plane. -/
def bumpN (n : ℕ) : ContDiffBump (0 : CoordinatePlane) :=
  Mollify.stdBump ⟨1 / ((n : ℝ) + 1), Set.mem_Ioi.mpr (by positivity)⟩

theorem bumpN_rOut (n : ℕ) : (bumpN n).rOut = 1 / ((n : ℝ) + 1) := rfl

theorem tendsto_bumpN_rOut : Tendsto (fun n => (bumpN n).rOut) atTop (𝓝 0) := by
  simp only [bumpN_rOut]; exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The normalised mollifier kernel of radius `1/(n+1)`. -/
def molliK (n : ℕ) : CoordinatePlane → ℝ := (bumpN n).normed (volume : Measure CoordinatePlane)

theorem molliK_contDiff (n : ℕ) : ContDiff ℝ ∞ (molliK n) := (bumpN n).contDiff_normed
theorem molliK_hasCompactSupport (n : ℕ) : HasCompactSupport (molliK n) :=
  (bumpN n).hasCompactSupport_normed

/-- The mollified sequence `f ⋆ φₙ`. -/
def mollifierSeq (f : CoordinatePlane → ℝ) (n : ℕ) : CoordinatePlane → ℝ :=
  convolution f (molliK n) (lsmul ℝ ℝ) (volume : Measure CoordinatePlane)

theorem mollifierSeq_contDiff {f : CoordinatePlane → ℝ} (hf : MemLp f 2 volume) (n : ℕ) :
    ContDiff ℝ ∞ (mollifierSeq f n) :=
  (molliK_hasCompactSupport n).contDiff_convolution_right (lsmul ℝ ℝ)
    (hf.locallyIntegrable one_le_two) (molliK_contDiff n)

theorem mollifierSeq_hasCompactSupport {f : CoordinatePlane → ℝ} (hfc : HasCompactSupport f)
    (n : ℕ) : HasCompactSupport (mollifierSeq f n) :=
  HasCompactSupport.convolution (L := lsmul ℝ ℝ) (μ := volume) hfc (molliK_hasCompactSupport n)

/-- `f ⋆ φₙ = φₙ ⋆ f`, the form the `Mollify` convergence is stated in. -/
theorem mollifierSeq_eq_left (f : CoordinatePlane → ℝ) (n : ℕ) :
    mollifierSeq f n = (molliK n) ⋆[lsmul ℝ ℝ, (volume : Measure CoordinatePlane)] f :=
  (convolution_comm_real f (molliK n)).symm


/-! ### Interior `L²(upper)` convergence — the genuinely-weak-capable mollifier -/


/-! ### A genuine, non-constant `UpperHalfW22Approx` inhabitant

The fields of the datum are proved as standalone lemmas — matching the datum's field types verbatim —
so the structure literal below plugs them in with only cheap (`beta`) defeq, avoiding the runaway
unification of a monolithic literal.  Throughout, `f` is a smooth compactly-supported field, so the
mollifier lemmas apply via the classical-is-weak identity `hasWeakSecondLineDerivAt_of_contDiff`, and
the boundary traces are the explicit smooth restrictions of `f` and its jets. -/

variable {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)


end SteklovLean.HalfSpaceMollifierApprox

section AxiomCheck
open SteklovLean.HalfSpaceMollifierApprox


end AxiomCheck
