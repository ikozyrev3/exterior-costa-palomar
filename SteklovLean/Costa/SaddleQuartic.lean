module

public import SteklovLean.Costa.LocalImmersion

@[expose] public section

/-!
# Fourth-order vertical remainder at the saddle

Oddness of the vertical differential kills the cubic term of its primitive.
The inverse horizontal chart has displacement O(|q|) and cubic deviation
from q/π; these estimates transfer the quartic remainder to graph coordinates.
-/
noncomputable section
namespace SteklovLean.Costa
open Filter
open scoped Topology


lemma hasStrictFDerivAt_saddleHorizontalInverse :
    HasStrictFDerivAt (saddleHorizontalChart.symm : ℂ → ℂ)
      (saddleHorizontalLinearEquiv.symm : ℂ →L[ℝ] ℂ) 0 := by
  have he := saddleHorizontalChart.eventually_left_inverse
    omega_mem_saddleHorizontalChart_source
  rw [saddleHorizontalChart_coe] at he
  have hd := hasStrictFDerivAt_saddleHorizontalCoordinate.to_local_left_inverse he
  simpa only [saddleHorizontalCoordinate_omega] using hd

/-- The inverse chart displacement is O(|q|); its value at zero is ω. -/
lemma saddleHorizontalInverse_isBigO :
    (fun q : ℂ ↦ saddleHorizontalChart.symm q - omega) =O[𝓝 0] (fun q : ℂ ↦ q) := by
  simpa only [saddleHorizontalChart_symm_zero, sub_zero] using
    hasStrictFDerivAt_saddleHorizontalInverse.hasFDerivAt.isBigO_sub

lemma saddleHorizontalCoordinate_cubic :
    (fun w ↦ saddleHorizontalCoordinate (omega + w) - (Real.pi : ℂ) * w)
      =O[𝓝 0] (fun w : ℂ ↦ ‖w‖ ^ 3) := by
  have h := (horizontalProjection.isBigO_comp _ (𝓝 (0 : ℂ))).trans
    saddleParametrization_quadratic_taylor
  have he (w : ℂ) : horizontalProjection (saddleQuadraticModel w) = (Real.pi : ℂ) * w := by
    simp [horizontalProjection, saddleQuadraticModel]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  simpa only [map_sub, he, saddleHorizontalCoordinate] using h

/-- The inverse horizontal coordinate differs from q/π by a cubic error. -/
lemma saddleHorizontalInverse_cubic :
    (fun q : ℂ ↦ saddleHorizontalChart.symm q - omega - q / (Real.pi : ℂ))
      =O[𝓝 0] (fun q : ℂ ↦ ‖q‖ ^ 3) := by
  let W : ℂ → ℂ := fun q ↦ saddleHorizontalChart.symm q - omega
  have hW : Tendsto W (𝓝 0) (𝓝 0) := by
    have hc := hasStrictFDerivAt_saddleHorizontalInverse.continuousAt.sub_const omega
    simpa [W, saddleHorizontalChart_symm_zero] using hc
  have hwO : W =O[𝓝 0] (fun q : ℂ ↦ q) := saddleHorizontalInverse_isBigO
  have h := (saddleHorizontalCoordinate_cubic.comp_tendsto hW).trans
    (hwO.norm_norm.pow 3)
  have hi := saddleHorizontalChart.eventually_right_inverse zero_mem_saddleHorizontalChart_target
  rw [saddleHorizontalChart_coe] at hi
  have he : (fun q : ℂ ↦ q - (Real.pi : ℂ) * W q)
      =O[𝓝 0] (fun q : ℂ ↦ ‖q‖ ^ 3) := by
    apply h.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [hi] with q hq
    have harg : omega + W q = saddleHorizontalChart.symm q := by dsimp [W]; ring
    change saddleHorizontalCoordinate (omega + W q) - (Real.pi : ℂ) * W q = _
    rw [harg, hq]
  have hs := he.const_mul_left (-(Real.pi : ℂ)⁻¹)
  have heq : (fun q : ℂ ↦ W q - q / (Real.pi : ℂ)) =
      (fun q : ℂ ↦ -(Real.pi : ℂ)⁻¹ * (q - (Real.pi : ℂ) * W q)) := by
    ext q
    field_simp [Real.pi_ne_zero]
    ring
  change (fun q : ℂ ↦ W q - q / (Real.pi : ℂ)) =O[𝓝 0] (fun q : ℂ ↦ ‖q‖ ^ 3)
  rw [heq]
  exact hs


end SteklovLean.Costa
