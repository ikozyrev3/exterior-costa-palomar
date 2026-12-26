module

public import SteklovLean.Costa.BoundaryDifferenceQuarterRescale
public import SteklovLean.Costa.BoundaryDifferenceSourceHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric

/-- Quarter dilation and the resulting factor of 1/16 do not increase a
nonnegative C⁰,α bound on the bulk source. -/
theorem costaGTQuarterScaledSource_holder
    (α M L : ℝ) (hα : 0 ≤ α) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (f : CostaGTPlane → ℝ) (hf : costaGTRealHolderBound costaGTQuarterHalfSquare α M L f) :
    costaGTRealHolderBound costaGTOuterHalfSquare α M L (costaGTScaledSource (1/4) f) := by
  have hdist (x y : CostaGTPlane) :
      dist (costaGTSpatialDilation (1/4) x) (costaGTSpatialDilation (1/4) y) ≤ dist x y := by
    change dist ((1/4:ℝ) • x) ((1/4:ℝ) • y) ≤ _
    rw [dist_smul₀]
    norm_num
    nlinarith [dist_nonneg (x := x) (y := y)]
  constructor
  · intro x hx
    have hb := hf.1 _ (costaGTQuarterDilation_outer_to_quarter hx)
    change ‖(1/4:ℝ)^2 * f (costaGTSpatialDilation (1/4) x)‖ ≤ M
    rw [norm_mul]
    norm_num
    simp only [Real.norm_eq_abs] at hb
    nlinarith [abs_nonneg (f (costaGTSpatialDilation (1/4) x))]
  · intro x hx y hy
    have hpow : dist (costaGTSpatialDilation (1/4) x) (costaGTSpatialDilation (1/4) y) ^ α ≤ dist x y ^ α :=
      Real.rpow_le_rpow dist_nonneg (hdist x y) hα
    have hh := hf.2 _ (costaGTQuarterDilation_outer_to_quarter hx)
      _ (costaGTQuarterDilation_outer_to_quarter hy)
    have hmul : dist ((1/4:ℝ)^2 * f (costaGTSpatialDilation (1/4) x))
        ((1/4:ℝ)^2 * f (costaGTSpatialDilation (1/4) y)) ≤
        dist (f (costaGTSpatialDilation (1/4) x)) (f (costaGTSpatialDilation (1/4) y)) := by
      simp only [Real.dist_eq, ← mul_sub, abs_mul]
      norm_num
      nlinarith [abs_nonneg (f (costaGTSpatialDilation (1/4) x) - f (costaGTSpatialDilation (1/4) y))]
    exact hmul.trans (hh.trans (mul_le_mul_of_nonneg_left hpow hL))


end SteklovLean.Costa
