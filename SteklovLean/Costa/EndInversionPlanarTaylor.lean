module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Costa.EndInversionFormula
end SteklovLean.Costa.EndInversionFormula
namespace SteklovLean.Costa.EndInversionMinimalJet
end SteklovLean.Costa.EndInversionMinimalJet

@[expose] public section

/-! Finite-dimensional Taylor control for the planar-end remainder factor. -/

noncomputable section
namespace SteklovLean.Costa

open EndInversionMinimalJet
open EndInversionFormula

local instance planarEndNestedThirdNormedAddCommGroup :
    NormedAddCommGroup ((Fin 7 → ℝ) →L[ℝ]
      ((Fin 7 → ℝ) →L[ℝ] ((Fin 7 → ℝ) →L[ℝ] ℝ))) := by
  exact ContinuousLinearMap.toNormedAddCommGroup
    (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Fin 7 → ℝ)
    (F := (Fin 7 → ℝ) →L[ℝ] ((Fin 7 → ℝ) →L[ℝ] ℝ))
    (σ₁₂ := RingHom.id ℝ)

local instance planarEndNestedThirdNormedSpace :
    NormedSpace ℝ ((Fin 7 → ℝ) →L[ℝ]
      ((Fin 7 → ℝ) →L[ℝ] ((Fin 7 → ℝ) →L[ℝ] ℝ))) := by
  exact ContinuousLinearMap.toNormedSpace
    (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Fin 7 → ℝ)
    (F := (Fin 7 → ℝ) →L[ℝ] ((Fin 7 → ℝ) →L[ℝ] ℝ))
    (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

local instance planarEndNestedSecondNormedAddCommGroup :
    NormedAddCommGroup ((Fin 7 → ℝ) →L[ℝ]
      ((Fin 7 → ℝ) →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedAddCommGroup
    (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Fin 7 → ℝ)
    (F := (Fin 7 → ℝ) →L[ℝ] ℝ)
    (σ₁₂ := RingHom.id ℝ)

local instance planarEndNestedSecondNormedSpace :
    NormedSpace ℝ ((Fin 7 → ℝ) →L[ℝ]
      ((Fin 7 → ℝ) →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedSpace
    (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Fin 7 → ℝ)
    (F := (Fin 7 → ℝ) →L[ℝ] ℝ)
    (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)


/-- First-order Taylor's formula along a segment, in the integral form used
to factor the difference of two nonlinear remainders. -/
theorem sub_eq_intervalIntegral_fderiv_of_contDiff
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (p w : E) :
    f (p + w) - f p =
      ∫ t in (0 : ℝ)..1, fderiv ℝ f (p + t • w) w := by
  have hline : ∀ t : ℝ, t ∈ Set.Icc 0 1 →
      ContDiffAt ℝ 1 f (p + t • w) := by
    intro t ht
    exact hf.contDiffAt.of_le (by norm_num)
  have hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv
    (f := f) (x := p) (y := w) (n := 0) hline
  simp [iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply] at hTaylor
  apply sub_eq_iff_eq_add.mpr
  simpa [add_comm] using hTaylor


end SteklovLean.Costa
