module

public import SteklovLean.Costa.GraphNormalLengthComposition
public import SteklovLean.Costa.SaddleRescaledBoundaryUniformFlatteningChart

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped NNReal ContDiff
set_option maxHeartbeats 4000000

/-- The inverse graph-normal length has controlled first derivative and
Hölder modulus on every tangent chart whose actual curve has the stated
second and third derivative bounds. -/
theorem CostaBoundaryProjectionFlatteningChart.normal_length_first_order
    (M : ℝ≥0) (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ C > 0, ∀ (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2)
    (hthird : ∀ t, ‖iteratedDeriv 3 γ t‖ ≤ (M:ℝ))
    (t₀ : ℝ) (hspeed : (1/2:ℝ) ≤ ‖deriv γ t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀),
      (∀ x ∈ closedBall 0 (1/32:ℝ),
        HasDerivAt (fun x => costaGraphNormalLengthInverse (deriv c.graphFunction x))
          (deriv costaGraphNormalLengthInverse (deriv c.graphFunction x) *
            iteratedDeriv 2 c.graphFunction x) x) ∧
      (∀ x ∈ closedBall 0 (1/32:ℝ),
        |deriv costaGraphNormalLengthInverse (deriv c.graphFunction x) *
            iteratedDeriv 2 c.graphFunction x| ≤ C*32) ∧
      ∀ x ∈ closedBall 0 (1/32:ℝ), ∀ y ∈ closedBall 0 (1/32:ℝ),
        |deriv costaGraphNormalLengthInverse (deriv c.graphFunction x) *
            iteratedDeriv 2 c.graphFunction x -
          deriv costaGraphNormalLengthInverse (deriv c.graphFunction y) *
            iteratedDeriv 2 c.graphFunction y| ≤
          (C*(32*(M:ℝ)+4608)+32*C*32)*|x-y|^(α:ℝ) := by
  obtain ⟨C,hC,hCbound,hClip⟩ := costaGraphNormalLengthInverse_uniform_C1
  refine ⟨C,hC,?_⟩
  intro γ hγ hsecond hthird t₀ hspeed c
  let S : Set ℝ := closedBall 0 (1/32:ℝ)
  have hslope := c.graph_deriv_norm_le_one γ hγ hsecond t₀ hspeed
  have hbound := c.graph_iteratedDeriv_two_norm_le_32 γ hγ hsecond t₀ hspeed
  have hslopeHolder := c.graph_deriv_holderOn α hα hbound
  have hsecondHolder := c.graph_second_deriv_holderOn γ hγ hsecond M hthird t₀ hspeed α hα
  have hsmooth : ContDiffOn ℝ 1 (deriv c.graphFunction) c.parameterChart.target :=
    c.graph_smooth.deriv_of_isOpen c.parameterChart.open_target (by norm_num)
  have hderiv : ∀ x ∈ S,
      HasDerivAt (deriv c.graphFunction) (iteratedDeriv 2 c.graphFunction x) x := by
    intro x hx
    have hxTarget := c.target_uniform_radius hx
    have hd := (hsmooth.contDiffAt (c.parameterChart.open_target.mem_nhds hxTarget)).differentiableAt (by norm_num)
    simpa [iteratedDeriv_succ',iteratedDeriv_one] using hd.hasDerivAt
  have hrange : ∀ x ∈ S, deriv c.graphFunction x ∈ Icc (-(1:ℝ)) 1 := by
    intro x hx
    have hh := hslope x hx
    rw [Real.norm_eq_abs] at hh
    exact abs_le.mp hh
  have hpHolder : ∀ x ∈ S, ∀ y ∈ S,
      |deriv c.graphFunction x-deriv c.graphFunction y| ≤ 32*|x-y|^(α:ℝ) := by
    intro x hx y hy
    have hh := hslopeHolder.dist_le hx hy
    simpa only [Real.dist_eq,NNReal.coe_ofNat] using hh
  have hdHolder : ∀ x ∈ S, ∀ y ∈ S,
      |iteratedDeriv 2 c.graphFunction x-iteratedDeriv 2 c.graphFunction y| ≤
        (32*(M:ℝ)+4608)*|x-y|^(α:ℝ) := by
    intro x hx y hy
    have hh := hsecondHolder.dist_le hx hy
    simpa only [Real.dist_eq,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat] using hh
  exact costaGraphNormalLengthInverse_comp_first_order C hC hCbound hClip
      S (α:ℝ) 32 32 (32*(M:ℝ)+4608)
      (by norm_num) (by norm_num) (deriv c.graphFunction) (iteratedDeriv 2 c.graphFunction)
      hrange hderiv (by intro x hx; simpa [Real.norm_eq_abs] using hbound x hx) hpHolder hdHolder

end SteklovLean.Costa
