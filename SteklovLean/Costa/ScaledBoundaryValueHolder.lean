module

public import SteklovLean.Costa.ExternalObliqueSchauder
public import SteklovLean.Costa.ScaledFirstOrderProduct

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped NNReal
set_option maxHeartbeats 2000000

/-- On the fixed boundary interval, a derivative bounded by ρM supplies
the scaled α-Hölder value estimate needed by the first-order product rule. -/
theorem costaGTBoundary_scaled_value_holder_of_derivative
    (α : ℝ≥0) (hα : α ≤ 1) (ρ M : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1) (hM : 0 ≤ M)
    (f d : ℝ → ℝ)
    (hderiv : ∀ x ∈ costaGTBoundaryInterval, HasDerivAt f (d x) x ∧ |d x| ≤ ρ*M) :
    ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |f x-f y| ≤ (M*ρ^(α:ℝ))*|x-y|^(α:ℝ) := by
  intro x hx y hy
  have hdist : |x-y| ≤ 1 := by
    have hx' : x ∈ Icc (-(1/32:ℝ)) (1/32) := hx
    have hy' : y ∈ Icc (-(1/32:ℝ)) (1/32) := hy
    apply abs_le.mpr
    constructor <;> linarith [hx'.1,hx'.2,hy'.1,hy'.2]
  have hdiff : ∀ z ∈ costaGTBoundaryInterval, DifferentiableAt ℝ f z := by
    intro z hz
    exact (hderiv z hz).1.differentiableAt
  have hbound : ∀ z ∈ costaGTBoundaryInterval, ‖deriv f z‖ ≤ ρ*M := by
    intro z hz
    rw [(hderiv z hz).1.deriv,Real.norm_eq_abs]
    exact (hderiv z hz).2
  have hL := (convex_Icc (-(1/32:ℝ)) (1/32)).norm_image_sub_le_of_norm_deriv_le
    hdiff hbound hx hy
  have hpowρ : ρ ≤ ρ^(α:ℝ) := Real.self_le_rpow_of_le_one hρ.le hρle (by exact_mod_cast hα)
  have hpowd : |x-y| ≤ |x-y|^(α:ℝ) :=
    Real.self_le_rpow_of_le_one (abs_nonneg _) hdist (by exact_mod_cast hα)
  calc
    |f x-f y| ≤ (ρ*M)*|x-y| := by simpa only [Real.norm_eq_abs,norm_sub_rev] using hL
    _ = M*(ρ*|x-y|) := by ring
    _ ≤ M*(ρ^(α:ℝ)*|x-y|^(α:ℝ)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hpowρ hpowd (abs_nonneg _) (Real.rpow_nonneg hρ.le _)) hM
    _ = (M*ρ^(α:ℝ))*|x-y|^(α:ℝ) := by ring

/-- On the fixed boundary interval the product estimate needs only value,
derivative and derivative-Hölder controls: the value-Hölder estimates are
derived from the derivative bounds. -/
theorem costaGTBoundary_scaledFirstOrder_product
    (α : ℝ≥0) (hα : α ≤ 1) (ρ M : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1) (hM : 0 ≤ M)
    (f g df dg : ℝ → ℝ)
    (hfirst : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt f (df x) x ∧ HasDerivAt g (dg x) x ∧
      |f x| ≤ M ∧ |g x| ≤ M ∧ |df x| ≤ ρ*M ∧ |dg x| ≤ ρ*M)
    (hdholder : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |df x-df y| ≤ (M*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) ∧
      |dg x-dg y| ≤ (M*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ)) :
    (∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt (fun x => f x*g x) (df x*g x+f x*dg x) x ∧
      |df x*g x+f x*dg x| ≤ 2*ρ*M^2) ∧
    ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |(df x*g x+f x*dg x)-(df y*g y+f y*dg y)| ≤
        (4*M^2*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) := by
  have hf : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |f x-f y| ≤ (M*ρ^(α:ℝ))*|x-y|^(α:ℝ) :=
    costaGTBoundary_scaled_value_holder_of_derivative α hα ρ M hρ hρle hM f df
      (fun x hx => ⟨(hfirst x hx).1,(hfirst x hx).2.2.2.2.1⟩)
  have hg : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |g x-g y| ≤ (M*ρ^(α:ℝ))*|x-y|^(α:ℝ) :=
    costaGTBoundary_scaled_value_holder_of_derivative α hα ρ M hρ hρle hM g dg
      (fun x hx => ⟨(hfirst x hx).2.1,(hfirst x hx).2.2.2.2.2⟩)
  apply costaScaledFirstOrder_product costaGTBoundaryInterval (α:ℝ) ρ M hρ.le hM f g df dg hfirst
  intro x hx y hy
  exact ⟨hf x hx y hy,hg x hx y hy,(hdholder x hx y hy).1,(hdholder x hx y hy).2⟩

end SteklovLean.Costa
