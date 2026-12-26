module

public import SteklovLean.Costa.ActualGTBoundaryPullback

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped ContDiff
set_option maxHeartbeats 4000000

/-- The scaled physical GT chart reads the same actual curve point on its
flat boundary, in the article coordinate. -/
theorem costaGTPhysicalArticleMap_boundary_graph_point
    (γ : ℝ → ℂ) (t₀ : ℝ) (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : 0 < ‖deriv γ t₀‖) (ε ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8)
    (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) :
    costaGTPhysicalArticleMap γ t₀ ε ρ c (x,0) =
      omega + (ε/Real.pi) • γ (c.parameterChart.symm (ρ*x)) := by
  have hxabs : |x| ≤ 1/32 := abs_le.mpr hx
  have hxball : ρ*x ∈ closedBall (0:ℝ) (1/32) := by
    have hh : |ρ*x| ≤ 1/32 := by
      rw [abs_mul,abs_of_pos hρ]
      calc
        ρ*|x| ≤ (1/8)*(1/32) := mul_le_mul hρle hxabs (by norm_num) (by norm_num)
        _ ≤ 1/32 := by norm_num
    simpa [Metric.mem_closedBall,Real.dist_eq] using hh
  have ht := c.target_uniform_radius hxball
  rw [costaGTPhysicalArticleMap]
  simp only [mul_zero,zero_add]
  exact costaArticleGraphAffineMap_graph_point_eq γ t₀ hspeed c (ε/Real.pi) omega _ ht

end SteklovLean.Costa
