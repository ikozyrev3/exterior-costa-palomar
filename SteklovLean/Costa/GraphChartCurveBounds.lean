module

public import SteklovLean.Costa.GraphChartCurveDerivative
public import SteklovLean.Costa.GraphSlopeScaledFirstOrder
public import SteklovLean.Costa.ScaledBoundaryValueHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric Complex
open scoped ContDiff Topology NNReal
set_option maxHeartbeats 7000000

/-- The actual graph-chart curve has derivative O(ρ), and that derivative
is Lipschitz O(ρ²), uniformly under the stated curve kinematics. -/
theorem CostaBoundaryProjectionFlatteningChart.scaled_curve_first_order
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2)
    (M : ℝ≥0) (hthird : ∀ t, ‖iteratedDeriv 3 γ t‖ ≤ (M:ℝ))
    (t₀ : ℝ) (hspeed : (1/2:ℝ) ≤ ‖deriv γ t₀‖) (hspeedUpper : ‖deriv γ t₀‖ ≤ 2)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8) :
    let v := ‖deriv γ t₀‖
    let u : ℂ := v⁻¹ • deriv γ t₀
    let n := Complex.I*u
    let d : ℝ → ℂ := fun x => ρ • (v • u + (v*deriv c.graphFunction (ρ*x)) • n)
    (∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt (fun x => γ (c.parameterChart.symm (ρ*x))) (d x) x ∧ ‖d x‖ ≤ 4*ρ) ∧
    ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      ‖d x-d y‖ ≤ (64*ρ^2)*|x-y| := by
  intro v u n d
  let p : ℝ → ℝ := fun x => deriv c.graphFunction (ρ*x)
  let dp : ℝ → ℝ := fun x => ρ*iteratedDeriv 2 c.graphFunction (ρ*x)
  obtain ⟨hpd,hpH⟩ := c.scaled_graph_slope_first_order γ hγ hsecond M hthird t₀ hspeed 1 (by norm_num) ρ hρ hρle
  have hpval := costaGTBoundary_scaled_value_holder_of_derivative 1 (by norm_num) ρ 32 hρ
    (hρle.trans (by norm_num)) (by norm_num) p dp (fun x hx => ⟨(hpd x hx).1,(hpd x hx).2.2⟩)
  have hv : 0 ≤ v := norm_nonneg _
  have hu : ‖u‖ = 1 := c.tangent_direction_unit
  have hn : ‖n‖ = 1 := c.normal_direction_unit
  have hspeedpos : 0 < ‖deriv γ t₀‖ := by linarith
  have hfirst (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) : |p x| ≤ 1 := (hpd x hx).2.1
  constructor
  · intro x hx
    refine ⟨c.scaled_curve_hasDerivAt γ t₀ hspeedpos ρ hρ hρle x hx,?_⟩
    have hU : ‖v • u‖ = v := by simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg hv,hu]
    have hN : ‖(v*p x) • n‖ ≤ v := by
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hv,hn,mul_one]
      nlinarith [hfirst x hx]
    change ‖ρ • (v • u+(v*p x) • n)‖ ≤ 4*ρ
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
    calc
      _ ≤ ρ*(‖v • u‖+‖(v*p x) • n‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hρ.le
      _ ≤ ρ*(v+v) := mul_le_mul_of_nonneg_left (add_le_add hU.le hN) hρ.le
      _ ≤ 4*ρ := by nlinarith [hspeedUpper]
  · intro x hx y hy
    have hp : |p x-p y| ≤ (32*ρ)*|x-y| := by
      simpa using hpval x hx y hy
    have heq : d x-d y = (ρ*(v*(p x-p y))) • n := by
      change ρ • (v • u+(v*p x) • n) - ρ • (v • u+(v*p y) • n) = _
      rw [← smul_sub,add_sub_add_left_eq_sub,← sub_smul,← mul_sub,smul_smul]
    rw [heq,norm_smul,Real.norm_eq_abs,hn,mul_one,abs_mul,abs_of_pos hρ,
      abs_mul,abs_of_nonneg hv]
    calc
      _ ≤ ρ*(v*((32*ρ)*|x-y|)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hp hv) hρ.le
      _ ≤ 64*ρ^2*|x-y| := by nlinarith [hspeedUpper,abs_nonneg (x-y),
        (mul_nonneg (sq_nonneg ρ) (abs_nonneg (x-y)))]

end SteklovLean.Costa
