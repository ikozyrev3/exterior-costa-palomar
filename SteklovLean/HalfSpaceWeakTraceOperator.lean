module

public import SteklovLean.HalfSpaceMollifierApprox
public import SteklovLean.HalfSpaceTraceInequality
public import SteklovLean.HalfSpaceWeakTraceInequality

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The half-space trace as a continuous linear map

The space of smooth compactly supported plane fields, with the `H¹` energy norm pulled back from `L²` of the
upper half plane along `ψ ↦ (ψ, ∂₀ψ)`, and the boundary trace on it, with operator norm at most `√2`. The space is a type synonym,
so that the supremum norm of functions is not used by instance search.
-/

open MeasureTheory Filter Set Function
open scoped ENNReal Topology ContDiff BigOperators

noncomputable section

namespace SteklovLean.HalfSpaceWeakTraceOperator

open SteklovLean.HalfSpaceW22Extension
open SteklovLean.HalfSpaceW22SeamClosure
open SteklovLean.HalfSpaceSmoothGreenWitness
open SteklovLean.HalfSpaceTraceInequality
open SteklovLean.HalfSpaceMollifierApprox
open SteklovLean.HalfSpaceWeakTraceInequality

/-- `L²` on the upper half plane. -/
abbrev L2up : Type := Lp ℝ 2 (volume.restrict upperHalfPlane)
/-- `L²` on the boundary line. -/
abbrev L2bd : Type := Lp ℝ 2 (volume : Measure ℝ)

/-- Smooth compactly supported plane fields, as an `ℝ`-submodule (for the `AddCommGroup`/`Module`
structure). -/
def SmoothFieldSub : Submodule ℝ (CoordinatePlane → ℝ) where
  carrier := {ψ | ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ}
  add_mem' {a b} ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' c a ha := ⟨ha.1.const_smul c, by
    have h2 := ha.2
    rw [hasCompactSupport_iff_eventuallyEq] at h2 ⊢
    exact h2.mono fun x hx => by simp only [Pi.smul_apply, hx, Pi.zero_apply, smul_zero]⟩

/-- **The trace domain**: smooth compactly supported plane fields carrying the `H¹`-energy norm.
A fresh type synonym over `SmoothFieldSub`, so the ambient sup-norm is *not* found by instance
search; the norm is installed below via `SeminormedAddCommGroup.induced`. -/
def H1CS : Type := SmoothFieldSub

instance : AddCommGroup H1CS := inferInstanceAs (AddCommGroup SmoothFieldSub)
instance : Module ℝ H1CS := inferInstanceAs (Module ℝ SmoothFieldSub)

/-- The underlying field of a domain element. -/
def H1CS.fn (ψ : H1CS) : CoordinatePlane → ℝ := (show SmoothFieldSub from ψ).1

theorem H1CS.contDiff (ψ : H1CS) : ContDiff ℝ ∞ ψ.fn := (show SmoothFieldSub from ψ).2.1
theorem H1CS.hasCompactSupport (ψ : H1CS) : HasCompactSupport ψ.fn := (show SmoothFieldSub from ψ).2.2

@[simp] theorem H1CS.fn_add (ψ φ : H1CS) : (ψ + φ).fn = ψ.fn + φ.fn := rfl
@[simp] theorem H1CS.fn_smul (c : ℝ) (ψ : H1CS) : (c • ψ).fn = c • ψ.fn := rfl

/-- The `∂₀` (normal-direction) derivative field. -/
def der (ψ : CoordinatePlane → ℝ) : CoordinatePlane → ℝ := fun x => fderiv ℝ ψ x (coordinateAxis 0)

theorem valMemLp (ψ : H1CS) : MemLp ψ.fn 2 (volume.restrict upperHalfPlane) :=
  memLp_restrict_of_smooth ψ.contDiff.continuous ψ.hasCompactSupport

theorem derMemLp (ψ : H1CS) : MemLp (der ψ.fn) 2 (volume.restrict upperHalfPlane) :=
  memLp_restrict_of_smooth
    (EuclideanClosable.contDiff_fderiv_apply ψ.contDiff (coordinateAxis 0)).continuous
    (EuclideanClosable.hasCompactSupport_fderiv_apply ψ.hasCompactSupport (coordinateAxis 0))

theorem traceMemLp (ψ : H1CS) : MemLp (fun t => ψ.fn (boundaryPoint t)) 2 (volume : Measure ℝ) :=
  memLp_boundaryComp ψ.contDiff.continuous ψ.hasCompactSupport


/-! ### The value/derivative embedding into `L²(upper)²` and the induced norm -/

/-- The value component `ψ ↦ toLp (ψ|upper)`. -/
def comp1LM : H1CS →ₗ[ℝ] L2up where
  toFun ψ := (valMemLp ψ).toLp ψ.fn
  map_add' ψ φ := MemLp.toLp_add (valMemLp ψ) (valMemLp φ)
  map_smul' c ψ := MemLp.toLp_const_smul c (valMemLp ψ)

/-- The derivative component `ψ ↦ toLp (∂₀ψ|upper)`. -/
def comp2LM : H1CS →ₗ[ℝ] L2up where
  toFun ψ := (derMemLp ψ).toLp (der ψ.fn)
  map_add' ψ φ := by
    have hfun : der (ψ + φ).fn = der ψ.fn + der φ.fn := by
      funext x
      simp only [H1CS.fn_add, der, Pi.add_apply]
      rw [fderiv_add (ψ.contDiff.differentiable (by norm_num)).differentiableAt
        (φ.contDiff.differentiable (by norm_num)).differentiableAt]
      rfl
    rw [MemLp.toLp_congr (derMemLp (ψ + φ)) ((derMemLp ψ).add (derMemLp φ))
      (Filter.EventuallyEq.of_eq hfun)]
    exact MemLp.toLp_add (derMemLp ψ) (derMemLp φ)
  map_smul' c ψ := by
    have hfun : der (c • ψ).fn = c • der ψ.fn := by
      funext x
      simp only [H1CS.fn_smul, der, Pi.smul_apply]
      rw [fderiv_const_smul (ψ.contDiff.differentiable (by norm_num)).differentiableAt c]
      rfl
    rw [MemLp.toLp_congr (derMemLp (c • ψ)) ((derMemLp ψ).const_smul c)
      (Filter.EventuallyEq.of_eq hfun)]
    exact MemLp.toLp_const_smul c (derMemLp ψ)

/-- The energy embedding `ψ ↦ (ψ|upper, ∂₀ψ|upper)` into `L²(upper)²`. -/
def embLM : H1CS →ₗ[ℝ] L2up × L2up := comp1LM.prod comp2LM

/-- The `H¹`-energy seminormed structure on `H1CS`, pulled back from `L²(upper)²`. -/
instance instSeminormed : SeminormedAddCommGroup H1CS :=
  SeminormedAddCommGroup.induced H1CS (L2up × L2up) embLM


theorem H1CS.norm_eq (ψ : H1CS) : ‖ψ‖ = ‖embLM ψ‖ := rfl

/-! ### The value trace as a continuous linear map -/

/-- The value trace `ψ ↦ toLp (ψ ∘ boundaryPoint)`, as a linear map into `L²(∂)`. -/
def traceLM : H1CS →ₗ[ℝ] L2bd where
  toFun ψ := (traceMemLp ψ).toLp (fun t => ψ.fn (boundaryPoint t))
  map_add' ψ φ := MemLp.toLp_add (traceMemLp ψ) (traceMemLp φ)
  map_smul' c ψ := MemLp.toLp_const_smul c (traceMemLp ψ)

/-- Both energy components are `≤ ‖ψ‖` (they are the two coordinates of `embLM ψ`, and the product
norm is the max). -/
theorem norm_comp1_le (ψ : H1CS) : ‖comp1LM ψ‖ ≤ ‖ψ‖ := by
  rw [H1CS.norm_eq, Prod.norm_def]; exact le_max_left _ _

theorem norm_comp2_le (ψ : H1CS) : ‖comp2LM ψ‖ ≤ ‖ψ‖ := by
  rw [H1CS.norm_eq, Prod.norm_def]; exact le_max_right _ _

/-- The upper-half energy of the value equals `‖comp1LM ψ‖²`. -/
theorem integral_sq_eq_comp1 (ψ : H1CS) :
    ∫ x, (ψ.fn x) ^ 2 ∂(volume.restrict upperHalfPlane) = ‖comp1LM ψ‖ ^ 2 := by
  show _ = ‖(valMemLp ψ).toLp ψ.fn‖ ^ 2
  rw [Lp.norm_toLp, toReal_eLpNorm_sq (valMemLp ψ)]

theorem integral_sq_eq_comp2 (ψ : H1CS) :
    ∫ x, (fderiv ℝ ψ.fn x (coordinateAxis 0)) ^ 2 ∂(volume.restrict upperHalfPlane)
      = ‖comp2LM ψ‖ ^ 2 := by
  show _ = ‖(derMemLp ψ).toLp (der ψ.fn)‖ ^ 2
  rw [Lp.norm_toLp, toReal_eLpNorm_sq (derMemLp ψ)]
  rfl

/-- **Operator bound for the value trace.**  `‖traceLM ψ‖ ≤ √2 · ‖ψ‖`. -/
theorem norm_traceLM_le (ψ : H1CS) : ‖traceLM ψ‖ ≤ Real.sqrt 2 * ‖ψ‖ := by
  have key : ∫ t, (ψ.fn (boundaryPoint t)) ^ 2 ≤ 2 * ‖ψ‖ ^ 2 := by
    calc ∫ t, (ψ.fn (boundaryPoint t)) ^ 2
        ≤ (∫ x, (ψ.fn x) ^ 2 ∂(volume.restrict upperHalfPlane)) +
            ∫ x, (fderiv ℝ ψ.fn x (coordinateAxis 0)) ^ 2 ∂(volume.restrict upperHalfPlane) :=
          l2_trace_sq_le ψ.contDiff ψ.hasCompactSupport
      _ = ‖comp1LM ψ‖ ^ 2 + ‖comp2LM ψ‖ ^ 2 := by
          rw [integral_sq_eq_comp1 ψ, integral_sq_eq_comp2 ψ]
      _ ≤ ‖ψ‖ ^ 2 + ‖ψ‖ ^ 2 := by
          gcongr <;> [exact norm_comp1_le ψ; exact norm_comp2_le ψ]
      _ = 2 * ‖ψ‖ ^ 2 := by ring
  show ‖(traceMemLp ψ).toLp (fun t => ψ.fn (boundaryPoint t))‖ ≤ _
  rw [Lp.norm_toLp, toReal_eLpNorm_eq_sqrt (traceMemLp ψ)]
  calc Real.sqrt (∫ t, (ψ.fn (boundaryPoint t)) ^ 2)
      ≤ Real.sqrt (2 * ‖ψ‖ ^ 2) := Real.sqrt_le_sqrt key
    _ = Real.sqrt 2 * ‖ψ‖ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]

/-- **The value trace as a continuous linear map** `H¹CS →L[ℝ] L²(∂)`, operator norm `≤ √2`. -/
def traceCLM : H1CS →L[ℝ] L2bd := traceLM.mkContinuous (Real.sqrt 2) norm_traceLM_le

@[simp] theorem traceCLM_apply (ψ : H1CS) :
    traceCLM ψ = (traceMemLp ψ).toLp (fun t => ψ.fn (boundaryPoint t)) := rfl


/-! ### The conormal trace as a continuous linear map -/


/-! ## The `H²`-energy domain

The conormal trace is controlled by the second-order normal energy `∫ (∂₀ψ)² + ∫ (∂₀∂₀ψ)²`. `H2CS` is the space
of smooth fields with the norm induced along `ψ ↦ (ψ, ∂₀ψ, ∂₀∂₀ψ)`. -/


/-! ### The three energy components and the induced `H²` norm -/


/-! ### The value trace re-homed on the `H²` domain -/


/-! ### The conormal trace as a continuous linear map on the `H²` domain -/


/-! ### Non-vacuity: the operators act nontrivially on genuine fields -/


end SteklovLean.HalfSpaceWeakTraceOperator

section AxiomCheck
open SteklovLean.HalfSpaceWeakTraceOperator


end AxiomCheck
