module

public import SteklovLean.Costa.ScaledBoundaryValueHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set
open scoped NNReal
set_option maxHeartbeats 4000000

/-- Product of a conormal-scale deviation and a normal-projection factor.
All inputs are explicit scaled first-order estimates; the derivative and its
Hölder bound are derived with one constant independent of ε and ρ. -/
theorem costaGTBoundary_scaledConormalFactor_product
    (α : ℝ≥0) (hα : α ≤ 1) (A B ε ρ : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε) (hεle : ε ≤ 1)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1)
    (f df k dk : ℝ → ℝ)
    (hf : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt f (df x) x ∧ |f x| ≤ A*ε^2 ∧ |df x| ≤ ρ*(A*ε^2))
    (hk : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt k (dk x) x ∧ |k x| ≤ B ∧ |dk x| ≤ ρ*B)
    (hfhold : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |df x-df y| ≤ (A*ε^2)*ρ*ρ^(α:ℝ)*|x-y|^(α:ℝ))
    (hkhold : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |dk x-dk y| ≤ B*ρ*ρ^(α:ℝ)*|x-y|^(α:ℝ)) :
    let M := 1+1/Real.pi+A+B
    let F := fun x => (f x+1/Real.pi)*k x
    let D := fun x => df x*k x+(f x+1/Real.pi)*dk x
    (∀ x ∈ costaGTBoundaryInterval, HasDerivAt F (D x) x ∧ |D x| ≤ 2*ρ*M^2) ∧
    ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |D x-D y| ≤ (4*M^2*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) := by
  intro M F D
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hεsq : ε^2 ≤ 1 := by nlinarith [sq_nonneg (ε-1)]
  have hAsq : A*ε^2 ≤ A := by nlinarith [mul_le_mul_of_nonneg_left hεsq hA]
  have hAM : A*ε^2 ≤ M := by
    dsimp [M]
    have hh : 0 < 1/Real.pi := by positivity
    linarith
  have hBM : B ≤ M := by
    dsimp [M]
    have hh : 0 < 1/Real.pi := by positivity
    linarith
  have hfirst : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt (fun x => f x+1/Real.pi) (df x) x ∧ HasDerivAt k (dk x) x ∧
      |f x+1/Real.pi| ≤ M ∧ |k x| ≤ M ∧ |df x| ≤ ρ*M ∧ |dk x| ≤ ρ*M := by
    intro x hx
    obtain ⟨hfd,hfv,hfdv⟩ := hf x hx
    obtain ⟨hkd,hkv,hkdv⟩ := hk x hx
    refine ⟨hfd.add_const _,hkd,?_,hkv.trans hBM,?_,?_⟩
    · calc
        |f x+1/Real.pi| ≤ |f x|+|1/Real.pi| := abs_add_le _ _
        _ ≤ A*ε^2+1/Real.pi := by rw [abs_of_pos (by positivity : 0 < 1/Real.pi)]; linarith
        _ ≤ M := by dsimp [M]; linarith
    · exact hfdv.trans (mul_le_mul_of_nonneg_left hAM hρ.le)
    · exact hkdv.trans (mul_le_mul_of_nonneg_left hBM hρ.le)
  have hdh : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |df x-df y| ≤ (M*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) ∧
      |dk x-dk y| ≤ (M*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) := by
    intro x hx y hy
    have hnonneg : 0 ≤ ρ*ρ^(α:ℝ)*|x-y|^(α:ℝ) := by positivity
    constructor
    · exact (hfhold x hx y hy).trans (by nlinarith [mul_le_mul_of_nonneg_right hAM hnonneg])
    · exact (hkhold x hx y hy).trans (by nlinarith [mul_le_mul_of_nonneg_right hBM hnonneg])
  exact costaGTBoundary_scaledFirstOrder_product α hα ρ M hρ hρle hM
    (fun x => f x+1/Real.pi) k df dk hfirst hdh

end SteklovLean.Costa
