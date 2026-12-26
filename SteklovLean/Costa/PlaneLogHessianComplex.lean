module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.PlaneLogPotential

@[expose] public section

/-! Exact complex-coordinate reading of the genuine real logarithmic Hessian. -/
noncomputable section
namespace SteklovLean.Costa
open InnerProductSpace
open scoped RealInnerProductSpace

lemma costaPlaneLogHessian_complex_formula {z : ℂ} (hz : z ≠ 0) (v w : ℂ) :
    costaPlaneLogHessian z v w = -(2 * Real.pi)⁻¹ * (v * w / z ^ 2).re := by
  rw [costaPlaneLogHessian_apply hz]
  have hn : Complex.normSq z ≠ 0 := mt Complex.normSq_eq_zero.mp hz
  have hn2 : Complex.normSq (z ^ 2) = Complex.normSq z ^ 2 := by simp [pow_two, Complex.normSq_mul]
  simp only [Complex.inner, Complex.sq_norm, Complex.div_re, hn2]
  simp [Complex.mul_re, Complex.mul_im, pow_two, Complex.normSq_apply]
  field_simp
  ring

lemma costaComplex_inverse_square_sub_norm_bound {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖z⁻¹ ^ 2 - w⁻¹ ^ 2‖ ≤ (‖z‖⁻¹ + ‖w‖⁻¹) * (‖z - w‖ / (‖z‖ * ‖w‖)) := by
  have he : z⁻¹ ^ 2 - w⁻¹ ^ 2 = (z⁻¹ + w⁻¹) * (z⁻¹ - w⁻¹) := by ring
  rw [he, norm_mul]
  have hi : ‖z⁻¹ - w⁻¹‖ = ‖z - w‖ / (‖z‖ * ‖w‖) := by
    simpa only [dist_eq_norm] using dist_inv_inv₀ hz hw
  rw [hi]
  exact mul_le_mul_of_nonneg_right (by simpa only [norm_inv] using norm_add_le z⁻¹ w⁻¹) (by positivity)

lemma costaComplex_inverse_square_sub_norm_relative {z w : ℂ} (hz : z ≠ 0)
    (hzw : ‖z - w‖ ≤ ‖z‖ / 2) :
    ‖z⁻¹ ^ 2 - w⁻¹ ^ 2‖ ≤ 6 * ‖z - w‖ / ‖z‖ ^ 3 := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have htriangle := norm_le_norm_sub_add z w
  have hwlower : ‖z‖ / 2 ≤ ‖w‖ := by linarith
  have hwpos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hwlower
  have hwi : ‖w‖⁻¹ ≤ 2 * ‖z‖⁻¹ := by
    have h := one_div_le_one_div_of_le (show 0 < ‖z‖ / 2 by positivity) hwlower
    simpa [one_div, inv_div, div_eq_mul_inv, mul_inv] using h

  calc
    _ ≤ (‖z‖⁻¹ + ‖w‖⁻¹) * (‖z - w‖ / (‖z‖ * ‖w‖)) :=
      costaComplex_inverse_square_sub_norm_bound hz (norm_pos_iff.mp hwpos)
    _ = (‖z‖⁻¹ + ‖w‖⁻¹) * (‖z - w‖ * ‖z‖⁻¹ * ‖w‖⁻¹) := by rw [div_eq_mul_inv, mul_inv]; ring
    _ ≤ (‖z‖⁻¹ + 2 * ‖z‖⁻¹) * (‖z - w‖ * ‖z‖⁻¹ * (2 * ‖z‖⁻¹)) := by gcongr
    _ = _ := by field_simp <;> ring

lemma costaPlaneLogHessian_difference_apply_complex_bound {z w : ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (v a : ℂ) :
    ‖costaPlaneLogHessian z v a - costaPlaneLogHessian w v a‖ ≤
      ((2 * Real.pi)⁻¹ * ‖z⁻¹ ^ 2 - w⁻¹ ^ 2‖) * ‖v‖ * ‖a‖ := by
  have hc : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr Real.two_pi_pos
  have he : costaPlaneLogHessian z v a - costaPlaneLogHessian w v a =
      -(2 * Real.pi)⁻¹ * (v * a * (z⁻¹ ^ 2 - w⁻¹ ^ 2)).re := by
    rw [costaPlaneLogHessian_complex_formula hz, costaPlaneLogHessian_complex_formula hw]
    simp only [div_eq_mul_inv, inv_pow, mul_sub, Complex.sub_re]
  rw [he, norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hc]
  have hr := Complex.abs_re_le_norm (v * a * (z⁻¹ ^ 2 - w⁻¹ ^ 2))
  rw [norm_mul, norm_mul] at hr
  exact (mul_le_mul_of_nonneg_left hr hc.le).trans_eq (by ring)

lemma costaPlaneLogHessian_difference_norm_complex_bound {z w : ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖costaPlaneLogHessian z - costaPlaneLogHessian w‖ ≤
      (2 * Real.pi)⁻¹ * ‖z⁻¹ ^ 2 - w⁻¹ ^ 2‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  change ‖costaPlaneLogHessian z v a - costaPlaneLogHessian w v a‖ ≤ _
  exact costaPlaneLogHessian_difference_apply_complex_bound hz hw v a

lemma costaPlaneLogHessian_difference_norm_relative {z w : ℂ} (hz : z ≠ 0)
    (hzw : ‖z - w‖ ≤ ‖z‖ / 2) :
    ‖costaPlaneLogHessian z - costaPlaneLogHessian w‖ ≤
      (6 * (2 * Real.pi)⁻¹) * ‖z - w‖ / ‖z‖ ^ 3 := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hw : w ≠ 0 := by
    intro hw
    subst w
    simp only [sub_zero] at hzw
    linarith
  calc
    _ ≤ (2 * Real.pi)⁻¹ * ‖z⁻¹ ^ 2 - w⁻¹ ^ 2‖ :=
      costaPlaneLogHessian_difference_norm_complex_bound hz hw
    _ ≤ (2 * Real.pi)⁻¹ * (6 * ‖z - w‖ / ‖z‖ ^ 3) :=
      mul_le_mul_of_nonneg_left (costaComplex_inverse_square_sub_norm_relative hz hzw) (by positivity)
    _ = _ := by ring

end SteklovLean.Costa
