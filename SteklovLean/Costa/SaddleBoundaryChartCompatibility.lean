module

public import SteklovLean.Costa.SaddleRescaledBoundaryUniformFlatteningChart

@[expose] public section

/-! Compatibility of independently constructed tangent-normal charts for the
same actual boundary curve. Their geometric data agree wherever both charts
are defined, even though their proof fields need not be definitionally equal. -/

noncomputable section
namespace SteklovLean.Costa

open Set
open Filter
open scoped ContDiff Topology

/-- Two actual tangent-projection charts invert to the same curve parameter on
the intersection of their targets. Their forward maps have the same source
and are both the prescribed tangent projection. -/
theorem CostaBoundaryProjectionFlatteningChart.parameterChart_symm_eqOn
    {γ : ℝ → ℂ} {t₀ x : ℝ}
    (c₁ c₂ : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hx₂ : x ∈ c₂.parameterChart.target) :
    c₁.parameterChart.symm x = c₂.parameterChart.symm x := by
  have hforward : (c₁.parameterChart : ℝ → ℝ) = c₂.parameterChart :=
    c₁.parameter_formula.trans c₂.parameter_formula.symm
  have ht₁ : c₂.parameterChart.symm x ∈ c₁.parameterChart.source := by
    rw [c₁.parameter_source]
    have ht₂ := c₂.parameterChart.map_target hx₂
    rw [c₂.parameter_source] at ht₂
    exact ht₂
  have hmap : c₁.parameterChart (c₂.parameterChart.symm x) = x := by
    rw [hforward]
    exact c₂.parameterChart.right_inv hx₂
  calc
    c₁.parameterChart.symm x =
        c₁.parameterChart.symm (c₁.parameterChart (c₂.parameterChart.symm x)) := by
          rw [hmap]
    _ = c₂.parameterChart.symm x := c₁.parameterChart.left_inv ht₁

/-- The parameter derivative composed with the inverse chart is independent
of which actual tangent-projection chart is used. -/
theorem CostaBoundaryProjectionFlatteningChart.parameterChart_deriv_symm_eqOn
    {γ : ℝ → ℂ} {t₀ x : ℝ}
    (c₁ c₂ : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hx₂ : x ∈ c₂.parameterChart.target) :
    deriv (c₁.parameterChart : ℝ → ℝ) (c₁.parameterChart.symm x) =
      deriv (c₂.parameterChart : ℝ → ℝ) (c₂.parameterChart.symm x) := by
  rw [c₁.parameterChart_symm_eqOn c₂ hx₂]
  exact congrArg (fun f : ℝ → ℝ => deriv f (c₂.parameterChart.symm x))
    (c₁.parameter_formula.trans c₂.parameter_formula.symm)

/-- The graph functions of two actual charts agree on the intersection of
their target intervals. -/
theorem CostaBoundaryProjectionFlatteningChart.graphFunction_eqOn_target_intersection
    {γ : ℝ → ℂ} {t₀ x : ℝ}
    (c₁ c₂ : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hx : x ∈ c₁.parameterChart.target ∩ c₂.parameterChart.target) :
    c₁.graphFunction x = c₂.graphFunction x := by
  have hinverse := c₁.parameterChart_symm_eqOn c₂ hx.2
  calc
    c₁.graphFunction x = costaBoundaryNormalProjection γ t₀
        (c₁.parameterChart.symm x) := by
          rw [c₁.graph_formula]
          rfl
    _ = costaBoundaryNormalProjection γ t₀ (c₂.parameterChart.symm x) :=
      congrArg (costaBoundaryNormalProjection γ t₀) hinverse
    _ = c₂.graphFunction x := by
          rw [c₂.graph_formula]
          rfl

/-- In particular, the two graph functions agree throughout the fixed
central interval, which each genuine chart contains in its target. -/
theorem CostaBoundaryProjectionFlatteningChart.graphFunction_eqOn_centralBall
    {γ : ℝ → ℂ} {t₀ : ℝ}
    (c₁ c₂ : CostaBoundaryProjectionFlatteningChart γ t₀) :
    ∀ x ∈ Metric.closedBall 0 (1 / 32 : ℝ),
      c₁.graphFunction x = c₂.graphFunction x := by
  intro x hx
  apply c₁.graphFunction_eqOn_target_intersection c₂
  exact ⟨c₁.target_uniform_radius hx, c₂.target_uniform_radius hx⟩


end SteklovLean.Costa


