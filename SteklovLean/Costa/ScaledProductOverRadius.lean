module

public import SteklovLean.Costa.ScaledBoundaryValueHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set
open scoped NNReal
set_option maxHeartbeats 7000000

/-- Dividing a product of two scaled first-order boundary fields by the chart
dilation preserves uniform controls when that dilation has a fixed positive
lower bound. This exposes the dependence on the chosen chart radius. -/
theorem costaGTBoundary_scaledProduct_over_radius_first_order
    (α : ℝ≥0) (hα : α ≤ 1) (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) :
    ∃ N > 0, ∀ ρ (hρ : 0 < ρ), R ≤ ρ → ρ ≤ 1 → ∀ f g df dg : ℝ → ℝ,
      (∀ x ∈ costaGTBoundaryInterval,
        HasDerivAt f (df x) x ∧ HasDerivAt g (dg x) x ∧
        |f x| ≤ M ∧ |g x| ≤ M ∧ |df x| ≤ ρ*M ∧ |dg x| ≤ ρ*M) →
      (∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
        |df x-df y| ≤ (M*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) ∧
        |dg x-dg y| ≤ (M*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ)) →
      let d : ℝ → ℝ := fun x => ρ⁻¹*(df x*g x+f x*dg x)
      (∀ x ∈ costaGTBoundaryInterval,
        HasDerivAt (fun x => ρ⁻¹*(f x*g x)) (d x) x ∧
        |ρ⁻¹*(f x*g x)| ≤ N ∧ |d x| ≤ ρ*N) ∧
      ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
        |d x-d y| ≤ (N*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) := by
  let N := (1+4*M^2)/R
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨N,hN,?_⟩
  intro ρ hρ hRρ hρone f g df dg hfirst hholder d
  have hNscale : 1+4*M^2 ≤ ρ*N := by
    dsimp [N]
    have hh := mul_le_mul_of_nonneg_left hRρ (show 0 ≤ (1+4*M^2)/R by positivity)
    have he : R*((1+4*M^2)/R) = 1+4*M^2 := by field_simp [hR.ne']
    nlinarith
  have hinv : ρ⁻¹ ≤ R⁻¹ := (inv_le_inv₀ hρ hR).2 hRρ
  obtain ⟨hder,hderH⟩ := costaGTBoundary_scaledFirstOrder_product α hα ρ M hρ hρone hM f g df dg hfirst hholder
  constructor
  · intro x hx
    obtain ⟨hd,hbound⟩ := hder x hx
    obtain ⟨_,_,hf,hg,_,_⟩ := hfirst x hx
    refine ⟨hd.const_mul _,?_,?_⟩
    · change |ρ⁻¹*(f x*g x)| ≤ N
      rw [abs_mul,abs_of_pos (inv_pos.mpr hρ),abs_mul]
      have hh := mul_le_mul hf hg (abs_nonneg _) hM
      calc
        _ ≤ ρ⁻¹*M^2 := by nlinarith [mul_le_mul_of_nonneg_left hh (inv_pos.mpr hρ).le]
        _ ≤ R⁻¹*M^2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg M)
        _ ≤ N := by dsimp [N]; rw [div_eq_mul_inv]; nlinarith [mul_nonneg (inv_pos.mpr hR).le (show 0 ≤ 1+3*M^2 by positivity)]
    · change |ρ⁻¹*(df x*g x+f x*dg x)| ≤ ρ*N
      rw [abs_mul,abs_of_pos (inv_pos.mpr hρ)]
      calc
        _ ≤ ρ⁻¹*(2*ρ*M^2) := mul_le_mul_of_nonneg_left hbound (inv_pos.mpr hρ).le
        _ = 2*M^2 := by field_simp
        _ ≤ ρ*N := by nlinarith [sq_nonneg M]
  · intro x hx y hy
    change |ρ⁻¹*(df x*g x+f x*dg x)-ρ⁻¹*(df y*g y+f y*dg y)| ≤ _
    rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hρ)]
    have hh := hderH x hx y hy
    have hpos : 0 ≤ ρ^(α:ℝ)*|x-y|^(α:ℝ) := by positivity
    calc
      _ ≤ ρ⁻¹*((4*M^2*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ)) :=
        mul_le_mul_of_nonneg_left hh (inv_pos.mpr hρ).le
      _ = (4*M^2)*ρ^(α:ℝ)*|x-y|^(α:ℝ) := by field_simp
      _ ≤ (N*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) := by
        have hi : 4*M^2 ≤ N*ρ := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hi hpos]

end SteklovLean.Costa
