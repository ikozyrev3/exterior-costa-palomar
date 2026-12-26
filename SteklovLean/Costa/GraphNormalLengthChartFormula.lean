module

public import SteklovLean.Costa.ComplexFrameNormIdentity
public import SteklovLean.Costa.GraphNormalLengthSmooth

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped NNReal ContDiff

/-- On the central tangent-chart interval, the actual normal-scale factor
is the reciprocal center speed times the smooth graph-normal length factor. -/
theorem CostaBoundaryProjectionFlatteningChart.normal_scale_eq_smooth_graph_factor
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2)
    (hspeed : ∀ t, (1/2:ℝ) ≤ ‖deriv γ t‖)
    (t₀ : ℝ) (c : CostaBoundaryProjectionFlatteningChart γ t₀) :
    ∀ x ∈ closedBall 0 (1/32:ℝ),
      ‖deriv γ (c.parameterChart.symm x)‖⁻¹ *
        deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x) =
      ‖deriv γ t₀‖⁻¹ * costaGraphNormalLengthInverse (deriv c.graphFunction x) := by
  intro x hx
  have hp : 0 < ‖deriv γ (c.parameterChart.symm x)‖ := by linarith [hspeed (c.parameterChart.symm x)]
  have hparam : 0 < deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x) := by
    have hh := c.parameter_deriv_ge_half γ hγ hsecond t₀ (hspeed t₀) x hx
    linarith
  have hh := c.normal_scale_eq_graph_length γ hγ t₀ (by linarith [hspeed t₀])
    x (c.target_uniform_radius hx) hp hparam
  simpa [costaGraphNormalLengthInverse,div_eq_mul_inv] using hh

end SteklovLean.Costa
