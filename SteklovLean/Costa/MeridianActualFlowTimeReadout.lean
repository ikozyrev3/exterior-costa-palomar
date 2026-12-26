module

public import SteklovLean.Costa.BoundaryHessianClosedSource
public import SteklovLean.Costa.ChallengeRobinTrace

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 4000000

/-- On the entire closed assembled GT square, including its flat boundary,
the normalized chart source divided by θ reads the actual flow time u/θ at
any physical exterior point represented by the chart. -/
theorem costaActualGTChartAssembly_flow_time_closed_readout
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (s : ℝ) (hs : 0 < s) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (K : CostaGTFlatObliqueControls) (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare)
    (p : costaRegularExteriorSet s)
    (hp : p.val = costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart a)) :
    D.theta p.val ≠ 0 ∧
      (s * W.problem.solution a) / D.theta p.val =
        costaChallengeWeightedValue H s hs α u p.val / D.theta p.val := by
  have hreg : p.val ∈ costaRegular := by rw [costaChallenge_regular]; exact p.property.1
  have hθ : D.theta p.val ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (D.theta_bound _ hreg))
  have hread := costaActualGTChartAssembly_scaled_solution_eq_closed_source H s hs α u t₀ K W a ha
  have hcarrier : costaPhysicalHoleClosedReading s
      ⟨costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart a,
        costaGTPhysicalArticleMap_mem_closedLift s W.rho W.delta W.rho_pos W.delta_pos W.rho_eq
          W.delta_small W.gamma t₀ W.chart W.level_closed a ha⟩ = costaExteriorCarrier s p := by
    apply Subtype.ext
    exact hp.symm
  refine ⟨hθ,?_⟩
  rw [hread,hcarrier,← costaChallengeWeightedValue_carrier H s hs α u p]

end SteklovLean.Costa
