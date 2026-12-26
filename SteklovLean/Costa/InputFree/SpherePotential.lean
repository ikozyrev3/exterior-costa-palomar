module

public import SteklovLean.Costa.CompactifiedPotentialGauss
public import SteklovLean.Costa.InputFree.SphereChange

@[expose] public section

/-! The potential of the Jacobi operator in the sphere coordinates: times the Jacobian it is `2`. -/

noncomputable section
namespace SteklovLean.Costa
open Complex Set

/-- The potential times the Jacobian is two. -/
theorem costaPotential_mul_jac {p : ℝ × ℝ} (hp : p ∈ costaRectangleA ∪ costaRectangleB) :
    costaSphereJac p * costaCompactifiedPotentialCover (costaSphereInv p) = 2 := by
  have hz := costaSphereInv_mem hp
  have hr := costaTriangle_regular hz
  have ht := rectangle_fst hp
  have h0 := one_sub_sq_pos ht
  have ha := costaA_re_pos
  rw [costaPotential_inverse_gauss hr (hasDerivAt_wpPrime_regular hr), costaSphereJac, costaSphereScale]
  have h1 : ‖wpPrime (costaSphereInv p)‖^2 = costaA.re^2 * ((1 + p.1) / (1 - p.1)) := by
    rw [← norm_pow, show wpPrime (costaSphereInv p)^2 = costaSphereValue p from costaSquare_sphereInv hp,
      costaSphereValue, norm_mul, norm_real, Real.norm_of_nonneg (sphere_factor_pos ht).le,
      show (2 * p.2 * I : ℂ) = ((2 * p.2 : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I,
      mul_one]
  have h2 : ‖6 * wp (costaSphereInv p)^2 - 2 * e₁^2‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (right_ne_zero_of_mul (costaSquare_deriv_ne_zero hz))
  simp only [norm_div, norm_real, Real.norm_of_nonneg ha.le, div_pow, h1]
  have h3 : 1 - p.1 ≠ 0 := by linarith [ht.2]
  have h4 : 1 + p.1 ≠ 0 := by linarith [ht.1]
  have h5 : 1 + costaA.re^2 * ((1 + p.1) / (1 - p.1)) / costaA.re^2 = 2 / (1 - p.1) := by
    field_simp; ring
  rw [h5]
  have h6 : 1 - p.1^2 = (1 - p.1) * (1 + p.1) := by ring
  rw [h6]
  field_simp
  norm_num

end SteklovLean.Costa
