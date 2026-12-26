module

public import SteklovLean.Costa.PositiveInverseSlopeBounds
public import SteklovLean.Costa.ScaledBoundaryValueHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped NNReal
set_option maxHeartbeats 7000000

/-- A positive factor bounded away from zero has a reciprocal with uniform
scaled first-order Hölder controls. -/
theorem costaGTBoundary_scaledPositiveInverse_first_order
    (α : ℝ≥0) (hα : α ≤ 1) (M : ℝ) (hM : 0 ≤ M) :
    ∃ N > 0, ∀ ρ (hρ : 0 < ρ), ρ ≤ 1 → ∀ f df : ℝ → ℝ,
      (∀ x ∈ costaGTBoundaryInterval,
        f x ∈ Icc (1/2:ℝ) (3/2) ∧ HasDerivAt f (df x) x ∧ |df x| ≤ ρ*M) →
      (∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
        |df x-df y| ≤ (M*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ)) →
      let d : ℝ → ℝ := fun x => -(f x)⁻¹^2*df x
      (∀ x ∈ costaGTBoundaryInterval,
        HasDerivAt (fun x => (f x)⁻¹) (d x) x ∧ |(f x)⁻¹| ≤ N ∧ |d x| ≤ ρ*N) ∧
      ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
        |d x-d y| ≤ (N*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) := by
  obtain ⟨B,hB,L,hL⟩ := costaPositiveInverse_slope_uniform
  let N : ℝ := 1+2+B*M+(L:ℝ)*M^2
  have hN : 0 < N := by dsimp [N]; positivity
  have hBM : B*M ≤ N := by dsimp [N]; nlinarith [sq_nonneg M,L.coe_nonneg]
  have hN2 : (2:ℝ) ≤ N := by
    dsimp [N]
    nlinarith [mul_nonneg hB.le hM,mul_nonneg L.coe_nonneg (sq_nonneg M)]
  have hcoef : B*M+(L:ℝ)*M^2 ≤ N := by dsimp [N]; linarith
  refine ⟨N,hN,?_⟩
  intro ρ hρ hρle f df hfirst hholder d
  have hfval := costaGTBoundary_scaled_value_holder_of_derivative α hα ρ M hρ hρle hM f df
    (fun x hx => ⟨(hfirst x hx).2.1,(hfirst x hx).2.2⟩)
  have hfx (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) : 0 < f x := by
    have hh := (hfirst x hx).1.1
    linarith
  constructor
  · intro x hx
    obtain ⟨hmem,hder,hdf⟩ := hfirst x hx
    have hder' := hder.inv (ne_of_gt (hfx x hx))
    have hslope := (hL (f x) hmem (f x) hmem).1
    have hinv : |(f x)⁻¹| ≤ 2 := by
      rw [abs_of_pos (inv_pos.mpr (hfx x hx))]
      have hh := (inv_le_inv₀ (hfx x hx) (by norm_num : (0:ℝ) < 1/2)).2 hmem.1
      simpa using hh
    refine ⟨?_,hinv.trans hN2,?_⟩
    · change HasDerivAt (fun x => (f x)⁻¹) (-(f x)⁻¹^2*df x) x
      convert hder' using 1 <;> field_simp
    · change |-(f x)⁻¹^2*df x| ≤ ρ*N
      rw [abs_mul]
      calc
        _ ≤ B*(ρ*M) := mul_le_mul hslope hdf (abs_nonneg _) hB.le
        _ ≤ ρ*N := by nlinarith [mul_le_mul_of_nonneg_left hBM hρ.le]
  · intro x hx y hy
    let a := -(f x)⁻¹^2
    let b := -(f y)⁻¹^2
    let r := ρ^(α:ℝ)
    let t := |x-y|^(α:ℝ)
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hb : |b| ≤ B := (hL (f y) (hfirst y hy).1 (f y) (hfirst y hy).1).1
    have hab : |a-b| ≤ ((L:ℝ)*M*r)*t := by
      have hh := (hL (f x) (hfirst x hx).1 (f y) (hfirst y hy).1).2
      calc
        |a-b| ≤ (L:ℝ)*|f x-f y| := hh
        _ ≤ (L:ℝ)*((M*r)*t) := mul_le_mul_of_nonneg_left (hfval x hx y hy) L.coe_nonneg
        _ = _ := by ring
    have he : a*df x-b*df y = (a-b)*df x+b*(df x-df y) := by ring
    change |a*df x-b*df y| ≤ (N*ρ*r)*t
    rw [he]
    calc
      _ ≤ |(a-b)*df x|+|b*(df x-df y)| := abs_add_le _ _
      _ = |a-b| * |df x| + |b| * |df x-df y| := by rw [abs_mul,abs_mul]
      _ ≤ (((L:ℝ)*M*r)*t)*(ρ*M)+B*((M*ρ*r)*t) := by
        exact add_le_add (mul_le_mul hab (hfirst x hx).2.2 (abs_nonneg _) (by positivity))
          (mul_le_mul hb (hholder x hx y hy) (abs_nonneg _) hB.le)
      _ = (B*M+(L:ℝ)*M^2)*ρ*r*t := by ring
      _ ≤ (N*ρ*r)*t := by nlinarith [mul_le_mul_of_nonneg_right hcoef (show 0 ≤ ρ*r*t by positivity)]

end SteklovLean.Costa
