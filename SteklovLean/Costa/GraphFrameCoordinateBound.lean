module

public import SteklovLean.Costa.SaddleRescaledBoundaryUniformFlatteningChart

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric Complex
open scoped RealInnerProductSpace
set_option maxHeartbeats 4000000

/-- Both genuine tangent-normal coordinate functionals have norm at most
2 when the boundary curve speed is at least one half. -/
theorem CostaBoundaryProjectionFlatteningChart.coordinate_functionals
    (γ : ℝ → ℂ) (t₀ : ℝ) (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : (1/2:ℝ) ≤ ‖deriv γ t₀‖) :
    ∃ L₁ L₂ : ℂ →L[ℝ] ℝ, ‖L₁‖ ≤ 2 ∧ ‖L₂‖ ≤ 2 ∧
      ∀ w : ℂ, costaBoundaryProjectionVectorCoordinates γ t₀ w = (L₁ w,L₂ w) := by
  let v := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n : ℂ := Complex.I*u
  have hv : 0 < v := by dsimp [v]; linarith
  have hinv : v⁻¹ ≤ 2 := by
    have hh := (inv_le_inv₀ hv (by norm_num : (0:ℝ) < 1/2)).2 hspeed
    simpa using hh
  have hu : ‖u‖ = 1 := c.tangent_direction_unit
  have hn : ‖n‖ = 1 := c.normal_direction_unit
  let L₁ : ℂ →L[ℝ] ℝ := v⁻¹ • innerSL ℝ u
  let L₂ : ℂ →L[ℝ] ℝ := v⁻¹ • innerSL ℝ n
  have hnorm (w : ℂ) (a : ℂ) (ha : ‖a‖ = 1) : |v⁻¹ * inner ℝ a w| ≤ 2*‖w‖ := by
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hv.le)]
    calc
      _ ≤ v⁻¹*(‖a‖*‖w‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm a w) (inv_nonneg.mpr hv.le)
      _ = v⁻¹*‖w‖ := by rw [ha,one_mul]
      _ ≤ 2*‖w‖ := mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
  have hL₁ : ‖L₁‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro w
    simpa [L₁,Real.norm_eq_abs] using hnorm w u hu
  have hL₂ : ‖L₂‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro w
    simpa [L₂,Real.norm_eq_abs] using hnorm w n hn
  refine ⟨L₁,L₂,hL₁,hL₂,?_⟩
  intro w
  rfl

end SteklovLean.Costa
