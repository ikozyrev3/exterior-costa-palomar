module

public import SteklovLean.Costa.ActualGTUniformProblemFamily
public import SteklovLean.Costa.ArticleBoundaryRealProfileUniform

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology
set_option maxHeartbeats 8000000

private theorem chart_cast_symm {γ γ' : ℝ → ℂ} {t₀ : ℝ} (h : γ = γ')
    (c : CostaBoundaryProjectionFlatteningChart γ t₀) (x : ℝ) :
    (h ▸ c).parameterChart.symm x = c.parameterChart.symm x := by
  cases h
  rfl

/-- Every smooth real profile has uniform scaled first-order controls along
the actual boundary curve stored by an assembled Costa chart. -/
theorem costaMeridian_assembledChart_realProfile_first_order
    (P : ℝ × ℂ → ℝ) (hP : ContDiff ℝ ∞ P) (H : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hα : α ≤ 1) (K : CostaGTFlatObliqueControls) :
    ∃ C > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ →
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H ε hε α u t₀ K),
      let f : ℝ → ℝ := fun x => P (ε,Real.pi⁻¹ • W.gamma (W.chart.parameterChart.symm (W.rho*x)))
      ∃ df : ℝ → ℝ,
        (∀ x ∈ costaGTBoundaryInterval, HasDerivAt f (df x) x ∧ |f x| ≤ C ∧ |df x| ≤ W.rho*C) ∧
        ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
          |df x-df y| ≤ (C*W.rho*W.rho^(α:ℝ))*|x-y|^(α:ℝ) := by
  obtain ⟨C,hC,δ,hδ,hprofile⟩ := costaArticleBoundary_scaledRealProfile_uniform_first_order P hP α hα
  refine ⟨C,hC,δ,hδ,?_⟩
  intro ε hε he u t₀ W f
  let γ := saddleRescaledBoundaryArticleCoordinate ε W.boundaryRadius W.direction
  have hγ : ContDiff ℝ ∞ γ := by
    dsimp [γ]
    exact W.gamma_eq ▸ W.gamma_smooth
  let c : CostaBoundaryProjectionFlatteningChart γ t₀ := by
    dsimp [γ]
    exact W.gamma_eq ▸ W.chart
  obtain ⟨df,hder,hholder⟩ := hprofile ε hε he W.direction W.direction_norm W.boundaryRadius
    W.boundaryRadius_spec hγ t₀ c W.rho W.rho_pos W.rho_le
  have hchart (x : ℝ) : c.parameterChart.symm x = W.chart.parameterChart.symm x := by
    change (W.gamma_eq ▸ W.chart).parameterChart.symm x = W.chart.parameterChart.symm x
    exact chart_cast_symm W.gamma_eq W.chart x
  refine ⟨df,?_,hholder⟩
  intro x hx
  have hh := hder x hx
  simpa only [hchart,← W.gamma_eq] using hh

end SteklovLean.Costa
