module

public import SteklovLean.Costa.ExternalObliqueSchauder
public import SteklovLean.Costa.GraphNormalLengthChartFormula

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped ContDiff

/-- The inverse graph-normal length lies between zero and one for every
real graph slope. -/
theorem costaGraphNormalLengthInverse_nonneg_le_one (p : ℝ) :
    0 ≤ costaGraphNormalLengthInverse p ∧ costaGraphNormalLengthInverse p ≤ 1 := by
  have hp : 1 ≤ Real.sqrt (1+p^2) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    nlinarith [sq_nonneg p]
  unfold costaGraphNormalLengthInverse
  constructor
  · exact inv_nonneg.mpr (by linarith)
  · exact (inv_le_one₀ (by linarith : 0 < Real.sqrt (1+p^2))).2 hp

/-- The actual unit-normal projection factor is bounded by two on the
central tangent-chart interval. -/
theorem CostaBoundaryProjectionFlatteningChart.normal_scale_abs_le_two
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2)
    (hspeed : ∀ t, (1/2:ℝ) ≤ ‖deriv γ t‖)
    (t₀ : ℝ) (c : CostaBoundaryProjectionFlatteningChart γ t₀) :
    ∀ x ∈ closedBall 0 (1/32:ℝ),
      |‖deriv γ (c.parameterChart.symm x)‖⁻¹ *
        deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x)| ≤ 2 := by
  intro x hx
  rw [c.normal_scale_eq_smooth_graph_factor γ hγ hsecond hspeed t₀ x hx]
  have hv : 0 < ‖deriv γ t₀‖ := by linarith [hspeed t₀]
  have hvinv : ‖deriv γ t₀‖⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀' hv).2 (by nlinarith [hspeed t₀])
  have hf := costaGraphNormalLengthInverse_nonneg_le_one (deriv c.graphFunction x)
  rw [abs_mul,abs_of_pos (inv_pos.mpr hv),abs_of_nonneg hf.1]
  calc
    _ ≤ 2 * 1 := mul_le_mul hvinv hf.2 hf.1 (by norm_num)
    _ = 2 := by norm_num

/-- The same bound after the final dilation to the fixed GT interval. -/
theorem CostaBoundaryProjectionFlatteningChart.normal_scale_scaled_abs_le_two
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2)
    (hspeed : ∀ t, (1/2:ℝ) ≤ ‖deriv γ t‖)
    (t₀ : ℝ) (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8) :
    ∀ x ∈ costaGTBoundaryInterval,
      |‖deriv γ (c.parameterChart.symm (ρ*x))‖⁻¹ *
        deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm (ρ*x))| ≤ 2 := by
  intro x hx
  have hxabs : |x| ≤ 1/32 := abs_le.mpr hx
  have hh : |ρ*x| ≤ 1/32 := by
    rw [abs_mul,abs_of_pos hρ]
    calc
      ρ*|x| ≤ (1/8)*(1/32) := mul_le_mul hρle hxabs (by norm_num) (by norm_num)
      _ ≤ 1/32 := by norm_num
  have hxball : ρ*x ∈ closedBall 0 (1/32:ℝ) := by
    simpa [Metric.mem_closedBall,Real.dist_eq] using hh
  exact c.normal_scale_abs_le_two γ hγ hsecond hspeed t₀ (ρ*x) hxball

end SteklovLean.Costa
