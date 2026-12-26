module

public import SteklovLean.Costa.ActualGTRobinVectorFirstOrder
public import SteklovLean.Costa.ActualGTUniformProblemFamily
public import SteklovLean.Costa.ObliqueFirstOrderControlsAdapter

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 500000

/-- The first-order control applies to every actual linear GT chart whose
stored boundary coefficients are identified with the geometric Robin vector. -/
theorem costaActualGT_linearChart_first_order_controls
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ C > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ →
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H ε hε α u t₀ K),
      W.problem.beta1 = costaGTScaledBeta1 W.rho
        (costaGTActualFlattenedRobinBeta1 W.chart.graphFunction
          (costaArticleRobinScaleOnTangentChart ε t₀ W.gamma W.chart)) →
      W.problem.beta2 = costaGTScaledBeta2 W.rho
        (costaGTActualFlattenedRobinBeta2 W.chart.graphFunction
          (costaArticleRobinScaleOnTangentChart ε t₀ W.gamma W.chart)) →
      CostaGTBoundaryVectorFirstOrderControls K W.problem (Real.toNNReal C) (Real.toNNReal C) := by
  obtain ⟨C,hC,δ,hδ,hvector⟩ := costaActualGT_linearRobinVector_first_order H α hα hα1
  refine ⟨C,hC,δ,hδ,?_⟩
  intro ε hε he u t₀ W hβ1 hβ2
  obtain ⟨radius,hradius,hspec,hunique,hcharts⟩ := hvector ε hε he W.direction W.direction_norm
  have hr : W.boundaryRadius = radius := hunique W.boundaryRadius W.boundaryRadius_spec
  subst radius
  rw [← W.gamma_eq] at hcharts
  obtain ⟨d₁,d₂,hder,hholder⟩ := hcharts t₀ W.chart W.rho W.rho_pos W.rho_le
  apply costaGTBoundaryVectorFirstOrderControls_of_components K W.problem C hC.le _ _ d₁ d₂
  · exact fun x hx => congrFun hβ1 x
  · exact fun x hx => congrFun hβ2 x
  · exact hder
  · intro x hx z hz
    simpa only [W.alpha_eq] using hholder x hx z hz

end SteklovLean.Costa
