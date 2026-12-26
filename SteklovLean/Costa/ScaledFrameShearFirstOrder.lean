module

public import SteklovLean.Costa.ScaledBoundaryValueHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set
open scoped NNReal
set_option maxHeartbeats 4000000

/-- First-order Hölder estimates survive the exact inverse graph shear
(f₁,f₂) ↦ (f₁,f₂-p f₁), with uniform constants. -/
theorem costaGTBoundary_scaledFrameShear_first_order
    (α : ℝ≥0) (hα : α ≤ 1) (ρ M : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1) (hM : 0 ≤ M)
    (f₁ f₂ df₁ df₂ p dp : ℝ → ℝ)
    (hfirst : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt f₁ (df₁ x) x ∧ HasDerivAt f₂ (df₂ x) x ∧ HasDerivAt p (dp x) x ∧
      |f₁ x| ≤ M ∧ |f₂ x| ≤ M ∧ |p x| ≤ M ∧
      |df₁ x| ≤ ρ*M ∧ |df₂ x| ≤ ρ*M ∧ |dp x| ≤ ρ*M)
    (hholder : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |df₁ x-df₁ y| ≤ (M*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) ∧
      |df₂ x-df₂ y| ≤ (M*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) ∧
      |dp x-dp y| ≤ (M*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ)) :
    let g : ℝ → ℝ := fun x => f₂ x-p x*f₁ x
    let dg : ℝ → ℝ := fun x => df₂ x-(dp x*f₁ x+p x*df₁ x)
    (∀ x ∈ costaGTBoundaryInterval, HasDerivAt g (dg x) x ∧
      |df₁ x| ≤ ρ*(M+2*M^2) ∧ |dg x| ≤ ρ*(M+2*M^2)) ∧
    ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |df₁ x-df₁ y| ≤ ((M+4*M^2)*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) ∧
      |dg x-dg y| ≤ ((M+4*M^2)*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) := by
  intro g dg
  have hproduct := costaGTBoundary_scaledFirstOrder_product α hα ρ M hρ hρle hM p f₁ dp df₁
    (by intro x hx; obtain ⟨h1,h2,hp,hf1,hf2,hpval,hd1,hd2,hdp⟩ := hfirst x hx
        exact ⟨hp,h1,hpval,hf1,hdp,hd1⟩)
    (by intro x hx y hy; exact ⟨(hholder x hx y hy).2.2,(hholder x hx y hy).1⟩)
  obtain ⟨hder,hderH⟩ := hproduct
  have hnonneg : 0 ≤ ρ*ρ^(α:ℝ) := by positivity
  constructor
  · intro x hx
    obtain ⟨h1,h2,hp,hf1,hf2,hpval,hd1,hd2,hdp⟩ := hfirst x hx
    obtain ⟨hprod,hbound⟩ := hder x hx
    refine ⟨h2.sub hprod,?_,?_⟩
    · nlinarith [sq_nonneg M]
    · change |df₂ x-(dp x*f₁ x+p x*df₁ x)| ≤ _
      calc
        _ ≤ |df₂ x|+|dp x*f₁ x+p x*df₁ x| := abs_sub _ _
        _ ≤ ρ*M+2*ρ*M^2 := add_le_add hd2 hbound
        _ = _ := by ring
  · intro x hx y hy
    have hh := hholder x hx y hy
    have hp := hderH x hx y hy
    have hd : 0 ≤ |x-y|^(α:ℝ) := by positivity
    constructor
    · exact hh.1.trans (by nlinarith [mul_nonneg hnonneg hd,sq_nonneg M])
    · change |(df₂ x-(dp x*f₁ x+p x*df₁ x)) -
        (df₂ y-(dp y*f₁ y+p y*df₁ y))| ≤ _
      have he : (df₂ x-(dp x*f₁ x+p x*df₁ x)) -
          (df₂ y-(dp y*f₁ y+p y*df₁ y)) =
          (df₂ x-df₂ y)-((dp x*f₁ x+p x*df₁ x)-(dp y*f₁ y+p y*df₁ y)) := by ring
      rw [he]
      calc
        _ ≤ |df₂ x-df₂ y| + |(dp x*f₁ x+p x*df₁ x)-(dp y*f₁ y+p y*df₁ y)| := abs_sub _ _
        _ ≤ (M*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) + (4*M^2*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) := add_le_add hh.2.1 hp
        _ = _ := by ring

end SteklovLean.Costa
