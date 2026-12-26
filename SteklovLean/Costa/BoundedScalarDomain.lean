module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import SteklovLean.Costa.KillingNormalComponents

@[expose] public section

/-! The actual bounded C² scalar domain, before imposing a Jacobi equation. -/
noncomputable section
namespace SteklovLean.Costa
open Manifold
open scoped Manifold ContDiff RealInnerProductSpace

lemma contMDiff_costaTranslationNormalComponent (a : CostaAmbient) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (costaTranslationNormalComponent a) := by
  have h : ContDiff ℝ ∞ (fun v : CostaAmbient ↦ inner ℝ v a) := contDiff_id.inner ℝ contDiff_const
  exact h.contMDiff.comp contMDiff_costaUnitNormal


def costaBoundedC2ScalarDomain : Submodule ℝ (costaRegularTorusOpen → ℝ) where
  carrier := {u | ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 u ∧ ∃ C : ℝ, ∀ q, |u q| ≤ C}
  zero_mem' := ⟨contMDiff_const, ⟨0, by intro q; simp⟩⟩
  add_mem' := by
    rintro f g ⟨hf, C, hC⟩ ⟨hg, D, hD⟩
    refine ⟨hf.add hg, C + D, ?_⟩
    intro q
    exact (abs_add_le (f q) (g q)).trans (add_le_add (hC q) (hD q))
  smul_mem' := by
    rintro c f ⟨hf, C, hC⟩
    have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 (fun _ : costaRegularTorusOpen ↦ c) := contMDiff_const
    refine ⟨hc.smul hf, |c| * C, ?_⟩
    intro q
    change |c * f q| ≤ |c| * C
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC q) (abs_nonneg c)


lemma costaTranslationNormalComponent_mem_boundedC2 (a : CostaAmbient) :
    costaTranslationNormalComponent a ∈ costaBoundedC2ScalarDomain := by
  exact ⟨(contMDiff_costaTranslationNormalComponent a).of_le (by simp),
    ‖a‖, costaTranslationNormalComponent_abs_le a⟩


end SteklovLean.Costa
