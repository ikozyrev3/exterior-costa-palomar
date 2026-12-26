module

public import SteklovLean.Costa.MeridianChartGradientBound

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set
open scoped NNReal
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000

/-- On the entire closed assembled chart, the actual physical Hessian is
exactly the Hessian reconstructed from the actual one-sided solution jets. -/
theorem costaActualGTChart_physicalHessian_eq_jet
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (s : ℝ) (hs : 0 < s) (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare) :
    let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
    let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
      W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
    costaActualGTPhysicalHessianReading H s hs α u (ψ a) =
      costaGTPhysicalHessianFromJet s E (W.problem.solutionGradient a)
        (W.problem.solutionHessian a) (iteratedFDeriv ℝ 2 ψ a) := by
  intro ψ E
  let D := openLiftReading (costaPhysicalHoleClosedLift s)
    (costaPhysicalHoleClosedReading s) u.val.2.1
  let hz := costaGTPhysicalArticleMap_mem_closedLift s W.rho W.delta W.rho_pos W.delta_pos
    W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed a ha
  have hg : costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient a) = D (ψ a) := by
    rw [costaActualGTChart_physicalGradient_eq_source H α K s hs u t₀ W a ha]
    symm
    exact openLiftReading_mem (costaPhysicalHoleClosedLift s) (costaPhysicalHoleClosedReading s)
      u.val.2.1 ⟨ψ a,hz⟩
  have hh := costaActualGTWeightedSourceLocalSolution_closed_physical_hessian_reconstruction_inverse
    H s hs α u W.gamma t₀ W.rho W.delta W.chart W.rho_pos W.delta_pos W.rho_eq
    W.delta_small W.rho_le W.level_closed W.level_interior W.gamma_smooth W.speed_lower
    W.acceleration_bound a ha
  ext x y
  rw [costaGTPhysicalHessianFromJet_apply, hg, W.problem_hessian_eq, W.problem_solution_eq]
  exact hh x y


end SteklovLean.Costa
