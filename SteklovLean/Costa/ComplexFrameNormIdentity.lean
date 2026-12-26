module

public import SteklovLean.Costa.SaddleRescaledBoundaryUniformFlatteningChart

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Complex Set
open scoped RealInnerProductSpace ContDiff

/-- In the oriented orthonormal complex frame `(u, I*u)`, the sum of the
squared real projections is the squared Euclidean norm. -/
theorem costaComplexFrame_projection_sq_sum (u w : ℂ) (hu : ‖u‖ = 1) :
    (inner ℝ u w)^2 + (inner ℝ (Complex.I*u) w)^2 = ‖w‖^2 := by
  have huSq : u.re^2 + u.im^2 = 1 := by
    have h : Complex.normSq u = 1 := by rw [← Complex.sq_norm, hu]; norm_num
    rw [Complex.normSq_apply] at h
    nlinarith [h]
  have hwSq : ‖w‖^2 = w.re^2 + w.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  rw [hwSq]
  simp [Complex.inner,Complex.mul_re,Complex.mul_im]
  have he : (w.re*u.re+w.im*u.im)^2 + (w.im*u.re-w.re*u.im)^2 =
      (u.re^2+u.im^2)*(w.re^2+w.im^2) := by ring
  rw [huSq,one_mul] at he
  nlinarith only [he]

/-- The speed/projection factor of a unit curve normal is the inverse graph
normal length, scaled by the speed at the chart center. -/
theorem CostaBoundaryProjectionFlatteningChart.normal_scale_eq_graph_length
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
    (hspeed : 0 < ‖deriv γ t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (x : ℝ) (hx : x ∈ c.parameterChart.target)
    (hpoint : 0 < ‖deriv γ (c.parameterChart.symm x)‖)
    (hparam : 0 < deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x)) :
    let k := ‖deriv γ (c.parameterChart.symm x)‖⁻¹ *
      deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x)
    k = ‖deriv γ t₀‖⁻¹ / Real.sqrt (1+(deriv c.graphFunction x)^2) := by
  intro k
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let t := c.parameterChart.symm x
  let w : ℂ := (‖deriv γ t‖⁻¹ : ℝ) • (Complex.I * deriv γ t)
  let p : ℝ := deriv c.graphFunction x
  have hv : 0 < v := hspeed
  have hu : ‖u‖ = 1 := by
    change ‖(‖deriv γ t₀‖⁻¹ : ℝ) • deriv γ t₀‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hspeed)]
    exact inv_mul_cancel₀ hspeed.ne'
  have hw : ‖w‖ = 1 := by
    change ‖(‖deriv γ (c.parameterChart.symm x)‖⁻¹ : ℝ) •
      (Complex.I * deriv γ (c.parameterChart.symm x))‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpoint),norm_mul,Complex.norm_I,one_mul]
    exact inv_mul_cancel₀ hpoint.ne'
  have hc := c.graph_unit_rotated_tangent_coordinates γ hγ t₀ hspeed x hx
  change costaBoundaryProjectionVectorCoordinates γ t₀ w = k • (-p,1) at hc
  have hf := congrArg Prod.fst hc
  have hs := congrArg Prod.snd hc
  change v⁻¹ * inner ℝ u w = k*(-p) at hf
  change v⁻¹ * inner ℝ (Complex.I*u) w = k*1 at hs
  simp only [mul_one] at hs
  have hinner := costaComplexFrame_projection_sq_sum u w hu
  rw [hw,one_pow] at hinner
  have hsq : (v⁻¹)^2 = k^2*(1+p^2) := by
    calc
      (v⁻¹)^2 = (v⁻¹)^2 * ((inner ℝ u w)^2 + (inner ℝ (Complex.I*u) w)^2) := by rw [hinner,mul_one]
      _ = (v⁻¹ * inner ℝ u w)^2 + (v⁻¹ * inner ℝ (Complex.I*u) w)^2 := by ring
      _ = (k*(-p))^2+k^2 := by rw [hf,hs]
      _ = k^2*(1+p^2) := by ring
  have hk : 0 < k := mul_pos (inv_pos.mpr hpoint) hparam
  have hr : 0 < Real.sqrt (1+p^2) := Real.sqrt_pos.mpr (by positivity)
  have hrSq : (Real.sqrt (1+p^2))^2 = 1+p^2 := Real.sq_sqrt (by positivity)
  have hprod : k * Real.sqrt (1+p^2) = v⁻¹ := by
    have hvInv : 0 < v⁻¹ := inv_pos.mpr hv
    have heq : (k * Real.sqrt (1+p^2))^2 = (v⁻¹)^2 := by nlinarith only [hsq,hrSq]
    nlinarith only [heq,mul_pos hk hr,hvInv]
  change k = v⁻¹ / Real.sqrt (1+p^2)
  exact (eq_div_iff hr.ne').2 hprod

end SteklovLean.Costa
