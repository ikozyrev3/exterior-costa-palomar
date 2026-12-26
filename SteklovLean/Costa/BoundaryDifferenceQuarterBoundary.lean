module

public import SteklovLean.Costa.BoundaryDifferenceSourceHolder
public import SteklovLean.Costa.ExternalObliqueSchauder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric

/-- Quarter dilation sends the standard boundary segment into the segment on
which the difference-source bounds are available. -/
theorem costaGTQuarterDilation_boundary_to_quarter :
    MapsTo (fun x : ℝ => (1/4:ℝ)*x) costaGTBoundaryInterval (Icc (-(1/128:ℝ)) (1/128)) := by
  intro x hx
  rcases hx with ⟨hl,hr⟩
  exact ⟨by linarith,by linarith⟩

/-- The derivative of a quarter-rescaled boundary function inherits its
nonnegative C⁰,α bound. -/
theorem costaGTQuarterBoundaryScaledDerivative_holder
    (α M L : ℝ) (hα : 0 ≤ α) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (f : ℝ → ℝ) (hf : costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) α M L f) :
    costaGTRealHolderBound costaGTBoundaryInterval α M L (fun x => (1/4:ℝ)*f ((1/4:ℝ)*x)) := by
  have hdist (x y : ℝ) : dist ((1/4:ℝ)*x) ((1/4:ℝ)*y) ≤ dist x y := by
    simp only [Real.dist_eq,← mul_sub,abs_mul]
    norm_num
    nlinarith [abs_nonneg (x-y)]
  constructor
  · intro x hx
    have hb := hf.1 _ (costaGTQuarterDilation_boundary_to_quarter hx)
    rw [norm_mul]
    norm_num
    simp only [Real.norm_eq_abs] at hb
    nlinarith [abs_nonneg (f ((1/4:ℝ)*x))]
  · intro x hx y hy
    have hpow : dist ((1/4:ℝ)*x) ((1/4:ℝ)*y) ^ α ≤ dist x y ^ α :=
      Real.rpow_le_rpow dist_nonneg (hdist x y) hα
    have hh := hf.2 _ (costaGTQuarterDilation_boundary_to_quarter hx)
      _ (costaGTQuarterDilation_boundary_to_quarter hy)
    have hmul : dist ((1/4:ℝ)*f ((1/4:ℝ)*x)) ((1/4:ℝ)*f ((1/4:ℝ)*y)) ≤
        dist (f ((1/4:ℝ)*x)) (f ((1/4:ℝ)*y)) := by
      simp only [Real.dist_eq,← mul_sub,abs_mul]
      norm_num
      nlinarith [abs_nonneg (f ((1/4:ℝ)*x)-f ((1/4:ℝ)*y))]
    exact hmul.trans (hh.trans (mul_le_mul_of_nonneg_left hpow hL))


end SteklovLean.Costa
