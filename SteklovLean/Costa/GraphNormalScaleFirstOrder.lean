module

public import SteklovLean.Costa.GraphNormalLengthChartFormula
public import SteklovLean.Costa.GraphNormalLengthChartHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric Filter
open scoped NNReal ContDiff Topology
set_option maxHeartbeats 6000000

/-- The actual tangent-chart unit-normal scale has uniform first-order
Hölder bounds on the inner interval. The constant is chosen before the
curve and chart and only the explicit third-derivative bound is needed. -/
theorem CostaBoundaryProjectionFlatteningChart.normal_scale_first_order
    (M : ℝ≥0) (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ C > 0, ∀ (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2)
    (hspeed : ∀ t, (1/2:ℝ) ≤ ‖deriv γ t‖)
    (hthird : ∀ t, ‖iteratedDeriv 3 γ t‖ ≤ (M:ℝ))
    (t₀ : ℝ) (c : CostaBoundaryProjectionFlatteningChart γ t₀),
      let k : ℝ → ℝ := fun x => ‖deriv γ (c.parameterChart.symm x)‖⁻¹ *
        deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x)
      let d : ℝ → ℝ := fun x => ‖deriv γ t₀‖⁻¹ *
        (deriv costaGraphNormalLengthInverse (deriv c.graphFunction x) *
          iteratedDeriv 2 c.graphFunction x)
      (∀ x ∈ closedBall 0 (1/64:ℝ), HasDerivAt k (d x) x ∧ |d x| ≤ C) ∧
      ∀ x ∈ closedBall 0 (1/64:ℝ), ∀ y ∈ closedBall 0 (1/64:ℝ),
        |d x-d y| ≤ C*|x-y|^(α:ℝ) := by
  obtain ⟨C,hC,hcharts⟩ := CostaBoundaryProjectionFlatteningChart.normal_length_first_order M α hα
  let R : ℝ := C*(32*(M:ℝ)+4608)+32*C*32
  let B : ℝ := 2*(C*32+R)+1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro γ hγ hsecond hspeed hthird t₀ c k d
  obtain ⟨hderiv,hbound,hholder⟩ := hcharts γ hγ hsecond hthird t₀ (hspeed t₀) c
  have hvpos : 0 < ‖deriv γ t₀‖ := by linarith [hspeed t₀]
  have hvInv : |‖deriv γ t₀‖⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr hvpos)]
    exact (inv_le_iff_one_le_mul₀' hvpos).2 (by nlinarith [hspeed t₀])
  have hsub : closedBall (0:ℝ) (1/64) ⊆ closedBall 0 (1/32) :=
    closedBall_subset_closedBall (by norm_num)
  have heq := c.normal_scale_eq_smooth_graph_factor γ hγ hsecond hspeed t₀
  have hdBound : ∀ x ∈ closedBall (0:ℝ) (1/64), |d x| ≤ 2*(C*32) := by
    intro x hx
    change |‖deriv γ t₀‖⁻¹ * (deriv costaGraphNormalLengthInverse (deriv c.graphFunction x) *
      iteratedDeriv 2 c.graphFunction x)| ≤ _
    rw [abs_mul]
    exact mul_le_mul hvInv (hbound x (hsub hx)) (abs_nonneg _) (by norm_num)
  constructor
  · intro x hx
    have hxOpen : x ∈ ball (0:ℝ) (1/32) := by
      have hh := mem_closedBall.mp hx
      apply mem_ball.mpr
      linarith
    have hlocal : k =ᶠ[𝓝 x] (fun z => ‖deriv γ t₀‖⁻¹ *
        costaGraphNormalLengthInverse (deriv c.graphFunction z)) := by
      filter_upwards [isOpen_ball.mem_nhds hxOpen] with z hz
      exact heq z (ball_subset_closedBall hz)
    have hD := (hderiv x (hsub hx)).const_mul (‖deriv γ t₀‖⁻¹)
    refine ⟨hD.congr_of_eventuallyEq hlocal,?_⟩
    exact (hdBound x hx).trans (by dsimp [B]; nlinarith)
  · intro x hx y hy
    have hh := hholder x (hsub hx) y (hsub hy)
    change |‖deriv γ t₀‖⁻¹ * _ - ‖deriv γ t₀‖⁻¹ * _| ≤ B*|x-y|^(α:ℝ)
    rw [← mul_sub,abs_mul]
    calc
      _ ≤ 2*(R*|x-y|^(α:ℝ)) := mul_le_mul hvInv hh (abs_nonneg _) (by norm_num)
      _ = (2*R)*|x-y|^(α:ℝ) := by ring
      _ ≤ B*|x-y|^(α:ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (abs_nonneg _) _)
        dsimp [B]
        nlinarith

end SteklovLean.Costa
