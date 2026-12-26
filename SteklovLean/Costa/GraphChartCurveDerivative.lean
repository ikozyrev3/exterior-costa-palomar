module

public import SteklovLean.Costa.ExternalObliqueSchauder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric Filter Complex
open scoped ContDiff Topology NNReal
set_option maxHeartbeats 5000000

/-- The derivative of the actual curve read through its scaled tangent graph
chart, expressed in the exact tangent-normal frame. -/
theorem CostaBoundaryProjectionFlatteningChart.scaled_curve_hasDerivAt
    (γ : ℝ → ℂ) (t₀ : ℝ) (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : 0 < ‖deriv γ t₀‖) (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8)
    (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) :
    let v := ‖deriv γ t₀‖
    let u : ℂ := v⁻¹ • deriv γ t₀
    let n := Complex.I*u
    HasDerivAt (fun x => γ (c.parameterChart.symm (ρ*x)))
      (ρ • ((v • u) + (v*deriv c.graphFunction (ρ*x)) • n)) x := by
  intro v u n
  have hxabs : |x| ≤ 1/32 := abs_le.mpr hx
  have hxball : ρ*x ∈ closedBall (0:ℝ) (1/32) := by
    have hh : |ρ*x| ≤ 1/32 := by
      rw [abs_mul,abs_of_pos hρ]
      calc
        ρ*|x| ≤ (1/8)*(1/32) := mul_le_mul hρle hxabs (by norm_num) (by norm_num)
        _ ≤ 1/32 := by norm_num
    simpa [Metric.mem_closedBall,Real.dist_eq] using hh
  have ht := c.target_uniform_radius hxball
  have hnear : ∀ᶠ y : ℝ in 𝓝 x, ρ*y ∈ c.parameterChart.target :=
    ((continuous_const.mul continuous_id).continuousAt).eventually (c.parameterChart.open_target.mem_nhds ht)
  have heq : (fun y => γ (c.parameterChart.symm (ρ*y))) =ᶠ[𝓝 x]
      (fun y => γ t₀ + (v*(ρ*y)) • u + (v*c.graphFunction (ρ*y)) • n) := by
    filter_upwards [hnear] with y hy
    exact c.graph_parameter_affine_identity γ t₀ hspeed (ρ*y) hy
  have hg : DifferentiableAt ℝ c.graphFunction (ρ*x) :=
    (c.graph_smooth.contDiffAt (c.parameterChart.open_target.mem_nhds ht)).differentiableAt (by simp)
  have hscaled := (hasDerivAt_id x).const_mul ρ
  have hgraph := hg.hasDerivAt.comp x hscaled
  have h1 := ((hasDerivAt_id x).const_mul ρ |>.const_mul v).smul_const u
  have h2 := (hgraph.const_mul v).smul_const n
  have hformula := (hasDerivAt_const x (γ t₀)).add h1 |>.add h2
  apply hformula.congr_of_eventuallyEq heq |>.congr_deriv
  simp only [zero_add]
  simp [smul_add,smul_smul,mul_comm,mul_left_comm,mul_assoc]

end SteklovLean.Costa
