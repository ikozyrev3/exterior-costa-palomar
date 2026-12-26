module

public import SteklovLean.Costa.MeridianActualChartJets
public import SteklovLean.Costa.MeridianActualInteriorJetEquation

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The actual nonlinear height equation expressed entirely in the value,
one-sided gradient and Hessian of the assembled GT solution and the actual
physical chart's inverse differential and acceleration. -/
theorem costaMeridian_assembled_interior_chart_equation
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (harticle : costaChallengeIsArticleBackground D)
    (α : ℝ≥0) (K : CostaGTFlatObliqueControls) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧
    ∀ s (hs : 0 < s) (u : CostaPhysicalHoleWeightedSource H s hs α),
      s < δ → ‖u‖ < η →
      (∀ x : costaCarrierRegularSet s,
        costaWeightedHoleJacobiContinuousOperator H s hs α u x.val +
          costaRegularCarrierResidual D H s hs α u x = 0) →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K)
        (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquareInterior),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a (interior_subset ha)
      costaHeightOperator (costaArticleSectionKernel D) (ψ a,s * W.problem.solution a)
        (costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient a))
        (costaGTPhysicalHessianFromJet s E (W.problem.solutionGradient a)
          (W.problem.solutionHessian a) (iteratedFDeriv ℝ 2 ψ a)) = 0 := by
  obtain ⟨η,δ,hη,hδ,h⟩ := costaMeridian_assembled_interior_height_jet_equation H D harticle α K
  refine ⟨η,δ,hη,hδ,?_⟩
  intro s hs u hsmall hu hres t₀ W a ha ψ E
  obtain ⟨_,_,hPDE,hgrad,hHess⟩ := h s hs u hsmall hu hres t₀ W a ha
  let A := openLiftReading (costaPhysicalHoleClosedLift s)
    (costaPhysicalHoleClosedReading s) u.val.2.1
  let B := openLiftReading (costaPhysicalHoleClosedLift s)
    (costaPhysicalHoleClosedReading s)
    (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight H s)
      (costaPhysicalHoleWeight_pos H s hs) u.val.2.2)
  have hA : A (ψ a) = costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient a) := by
    ext z
    simpa using hgrad z
  have hB : B (ψ a) = costaGTPhysicalHessianFromJet s E (W.problem.solutionGradient a)
      (W.problem.solutionHessian a) (iteratedFDeriv ℝ 2 ψ a) := by
    ext x y
    rw [costaGTPhysicalHessianFromJet_apply,← hA]
    exact hHess x y
  change costaHeightOperator (costaArticleSectionKernel D) (ψ a,s * W.problem.solution a)
    (A (ψ a)) (B (ψ a)) = 0 at hPDE
  rw [← hA,← hB]
  exact hPDE

end SteklovLean.Costa
