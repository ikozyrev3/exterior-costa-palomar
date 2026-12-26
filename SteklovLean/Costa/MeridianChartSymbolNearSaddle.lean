module

public import SteklovLean.Costa.BoundaryHessianClosedSource
public import SteklovLean.Costa.FlowSaddleConditioning
public import SteklovLean.Costa.MeridianChartSymbolLower

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge
open scoped NNReal
set_option maxHeartbeats 4000000

/-- Uniform normalized lower ellipticity for assembled Costa charts wherever
its actual physical carrier is sufficiently close to the saddle. -/
theorem costaActualGTChart_normalized_symbol_lower_near_saddle
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (harticle : costaChallengeIsArticleBackground D) (α : ℝ≥0)
    (K : CostaGTFlatObliqueControls) :
    ∃ c > 0, ∃ δ > 0, ∀ (s : ℝ) (hs : 0 < s)
      (u : CostaPhysicalHoleWeightedSource H s hs α), ‖u‖ ≤ δ →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K)
      (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      let hz := costaGTPhysicalArticleMap_mem_closedLift s W.rho W.delta W.rho_pos W.delta_pos
        W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed a ha
      let p := costaPhysicalHoleClosedReading s ⟨ψ a,hz⟩
      costaPhysicalHoleWeight H s p < δ →
      ∀ ξ : CostaGTPlane →L[ℝ] ℝ,
      let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
      let Q := costaGTChartHeightOperator s E (iteratedFDeriv ℝ 2 ψ a)
        (costaArticleSectionKernel D) (ψ a,s * W.problem.solution a) (W.problem.solutionGradient a)
      c * ‖ξ‖^2 ≤ (s * W.rho^2) *
        (Q (W.problem.solutionHessian a + costaGTChartRankOne ξ) - Q (W.problem.solutionHessian a)) := by
  obtain ⟨m,hm,δ,hδ,hkernel⟩ := costaArticleSectionKernel_near_saddle_uniform_lower H D harticle α
  refine ⟨m^2 * Real.pi^2 / 576,by positivity,δ,hδ,?_⟩
  intro s hs u hu t₀ W a ha ψ hz p hp ξ E Q
  have hread := costaActualGTChartAssembly_scaled_solution_eq_closed_source H s hs α u t₀ K W a ha
  change s * W.problem.solution a = costaPhysicalHoleWeightedSourceValue H s hs α u p at hread
  have hprojection : costaTorusProjection (ψ a) = p.val := rfl
  have hb := hkernel s hs u hu p hp (ψ a) hprojection
  have hjet : (costaCarrierTimeJet H s hs α u p).1 = s * W.problem.solution a := by
    change costaPhysicalHoleWeightedSourceValue H s hs α u p = _
    exact hread.symm
  rw [hjet] at hb
  exact costaActualGTChart_normalized_symbol_lower_of_kernel H D α K s hs u t₀ W a ha m hm hb ξ

end SteklovLean.Costa
