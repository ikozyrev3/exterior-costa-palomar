module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.ExternalObliqueSchauder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set
open scoped NNReal
set_option maxHeartbeats 4000000

/-- The actual oblique direction is the negative conormal plus the meridian
correction, in the same normalized inverse physical chart. -/
theorem costaGT_normalizedOblique_eq_conormal_sub_correction
    (ε ρ : ℝ) (E : CostaGTPlane ≃L[ℝ] ℂ) (N V : ℂ)
    (u v a b : ℝ)
    (hconormal : (ε*ρ) • E.symm N = (u,v))
    (hcorrection : ρ • E.symm (V+ε • N) = (a,b)) :
    -(ρ • E.symm V) = (u-a,v-b) := by
  have hsum : ρ • E.symm V + (ε*ρ) • E.symm N = (a,b) := by
    simp only [map_add,map_smul,smul_add,smul_smul] at hcorrection
    simpa only [mul_comm ε ρ] using hcorrection
  rw [hconormal] at hsum
  have h₁ := congrArg Prod.fst hsum
  have h₂ := congrArg Prod.snd hsum
  apply Prod.ext <;> simp only [Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add] at * <;> linarith

/-- Subtracting a small meridian correction preserves the scaled first-order
bounds of the physical conormal components. -/
theorem costaGTBoundary_conormal_sub_correction_first_order
    (α : ℝ≥0) (ε ρ A B : ℝ) (hε : ε^2 ≤ 1) (hρ : 0 ≤ ρ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (u v du dv g h dg dh : ℝ → ℝ)
    (hconormal : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt u (du x) x ∧ HasDerivAt v (dv x) x ∧ |du x| ≤ ρ*A ∧ |dv x| ≤ ρ*A)
    (hcorrection : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt g (dg x) x ∧ HasDerivAt h (dh x) x ∧
        |dg x| ≤ ε^2*ρ*B ∧ |dh x| ≤ ε^2*ρ*B)
    (hconormalH : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |du x-du y| ≤ (A*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) ∧
      |dv x-dv y| ≤ (A*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ))
    (hcorrectionH : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |dg x-dg y| ≤ (ε^2*B*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) ∧
      |dh x-dh y| ≤ (ε^2*B*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ)) :
    let β₁ : ℝ → ℝ := fun x => u x-g x
    let β₂ : ℝ → ℝ := fun x => v x-h x
    let d₁ : ℝ → ℝ := fun x => du x-dg x
    let d₂ : ℝ → ℝ := fun x => dv x-dh x
    (∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt β₁ (d₁ x) x ∧ HasDerivAt β₂ (d₂ x) x ∧
      |d₁ x| ≤ ρ*(A+B) ∧ |d₂ x| ≤ ρ*(A+B)) ∧
    ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |d₁ x-d₁ y| ≤ ((A+B)*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) ∧
      |d₂ x-d₂ y| ≤ ((A+B)*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) := by
  intro β₁ β₂ d₁ d₂
  have hε0 : 0 ≤ ε^2 := sq_nonneg ε
  have hBscale : ε^2*B ≤ B := by nlinarith
  constructor
  · intro x hx
    obtain ⟨hu,hv,hdu,hdv⟩ := hconormal x hx
    obtain ⟨hg,hh,hdg,hdh⟩ := hcorrection x hx
    refine ⟨hu.sub hg,hv.sub hh,?_,?_⟩
    · change |du x-dg x| ≤ _
      calc
        _ ≤ |du x|+|dg x| := abs_sub _ _
        _ ≤ ρ*A+ε^2*ρ*B := add_le_add hdu hdg
        _ ≤ ρ*(A+B) := by nlinarith [mul_le_mul_of_nonneg_left hBscale hρ]
    · change |dv x-dh x| ≤ _
      calc
        _ ≤ |dv x|+|dh x| := abs_sub _ _
        _ ≤ ρ*A+ε^2*ρ*B := add_le_add hdv hdh
        _ ≤ ρ*(A+B) := by nlinarith [mul_le_mul_of_nonneg_left hBscale hρ]
  · intro x hx y hy
    obtain ⟨hu,hv⟩ := hconormalH x hx y hy
    obtain ⟨hg,hh⟩ := hcorrectionH x hx y hy
    have hpos : 0 ≤ ρ*ρ^(α:ℝ)*|x-y|^(α:ℝ) := by positivity
    have hcoeff := mul_le_mul_of_nonneg_right hBscale hpos
    constructor
    · change |(du x-dg x)-(du y-dg y)| ≤ _
      have he : (du x-dg x)-(du y-dg y) = (du x-du y)-(dg x-dg y) := by ring
      rw [he]
      calc
        _ ≤ |du x-du y|+|dg x-dg y| := abs_sub _ _
        _ ≤ (A*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ)+(ε^2*B*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) := add_le_add hu hg
        _ ≤ _ := by nlinarith
    · change |(dv x-dh x)-(dv y-dh y)| ≤ _
      have he : (dv x-dh x)-(dv y-dh y) = (dv x-dv y)-(dh x-dh y) := by ring
      rw [he]
      calc
        _ ≤ |dv x-dv y|+|dh x-dh y| := abs_sub _ _
        _ ≤ (A*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ)+(ε^2*B*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) := add_le_add hv hh
        _ ≤ _ := by nlinarith

end SteklovLean.Costa
