module

public import SteklovLean.Costa.BoundaryHessianActualUniform
public import SteklovLean.Costa.BoundaryHessianTimeSource
public import SteklovLean.Costa.FlowHeightEquation

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The actual nonlinear height equation holds at every interior point of an
assembled physical GT chart, and its physical first and second jets are
exactly reconstructed from that chart's one-sided jets and acceleration. -/
theorem costaMeridian_assembled_interior_height_jet_equation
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
      let F := costaTimeReading H s hs α u
      let A := openLiftReading (costaPhysicalHoleClosedLift s)
        (costaPhysicalHoleClosedReading s) u.val.2.1
      let B := openLiftReading (costaPhysicalHoleClosedLift s)
        (costaPhysicalHoleClosedReading s)
        (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight H s)
          (costaPhysicalHoleWeight_pos H s hs) u.val.2.2)
      let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a (interior_subset ha)
      ContDiffAt ℝ 2 F (ψ a) ∧
      F (ψ a) = s * W.problem.solution a ∧
      costaHeightOperator (costaArticleSectionKernel D) (ψ a,s * W.problem.solution a)
        (A (ψ a)) (B (ψ a)) = 0 ∧
      (∀ z : ℂ, A (ψ a) z = s * W.problem.solutionGradient a (E.symm z)) ∧
      ∀ x y : ℂ, B (ψ a) x y =
        s * W.problem.solutionHessian a ![E.symm x,E.symm y] -
          A (ψ a) (iteratedFDeriv ℝ 2 ψ a ![E.symm x,E.symm y]) := by
  obtain ⟨η,hη,heq⟩ := costaMeridian_height_equation D harticle H α
  obtain ⟨δ,hδ,hregular⟩ := costaActualGTChartAssembly_regular_uniform H α K
  refine ⟨η,δ,hη,hδ,?_⟩
  intro s hs u hsmall hu hres t₀ W a ha ψ F A B E
  have houter : a ∈ costaGTOuterHalfSquare := interior_subset ha
  have hi : ψ a ∈ costaPhysicalHoleInteriorLift s :=
    costaGTPhysicalArticleMap_mem_interiorLift s W.rho W.delta W.rho_pos W.delta_pos
      W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_interior a ha
  have hc : ψ a ∈ costaPhysicalHoleClosedLift s := costaPhysicalHoleInteriorLift_subset_closed s hi
  have hreg : ψ a ∈ costaRegularParameters := hregular s hs hsmall u t₀ W a houter
  let zi : costaPhysicalHoleInteriorLift s := ⟨ψ a,hi⟩
  let zc : costaPhysicalHoleClosedLift s := ⟨ψ a,hc⟩
  have hread : costaPhysicalHoleClosedReading s zc = costaPhysicalHoleInteriorReading s zi := by
    apply Subtype.ext; rfl
  have hD : fderiv ℝ F (ψ a) = A (ψ a) := by
    calc
      fderiv ℝ F (ψ a) = u.val.2.1 (costaPhysicalHoleInteriorReading s zi) := by
        simpa [F,costaTimeReading] using weightedOpenC2Graph_fderiv α (costaPhysicalHoleWeight H s)
          (costaPhysicalHoleWeight_pos H s hs) (costaPhysicalHoleInteriorLift s)
          (costaPhysicalHoleInteriorReading s) u zi
      _ = u.val.2.1 (costaPhysicalHoleClosedReading s zc) := by rw [← hread]
      _ = A (ψ a) := by
        symm; exact openLiftReading_mem (costaPhysicalHoleClosedLift s) (costaPhysicalHoleClosedReading s) u.val.2.1 zc
  have hB : fderiv ℝ (fderiv ℝ F) (ψ a) = B (ψ a) := by
    calc
      fderiv ℝ (fderiv ℝ F) (ψ a) =
          scaledLocalHolderToContinuous α (costaPhysicalHoleWeight H s)
            (costaPhysicalHoleWeight_pos H s hs) u.val.2.2 (costaPhysicalHoleInteriorReading s zi) := by
        simpa [F,costaTimeReading] using weightedOpenC2Graph_second_fderiv α (costaPhysicalHoleWeight H s)
          (costaPhysicalHoleWeight_pos H s hs) (costaPhysicalHoleInteriorLift s)
          (costaPhysicalHoleInteriorLift_isOpen s) (costaPhysicalHoleInteriorReading s) u zi
      _ = scaledLocalHolderToContinuous α (costaPhysicalHoleWeight H s)
            (costaPhysicalHoleWeight_pos H s hs) u.val.2.2 (costaPhysicalHoleClosedReading s zc) := by rw [← hread]
      _ = B (ψ a) := by
        symm; exact openLiftReading_mem (costaPhysicalHoleClosedLift s) (costaPhysicalHoleClosedReading s)
          (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight H s)
            (costaPhysicalHoleWeight_pos H s hs) u.val.2.2) zc
  have hval : F (ψ a) = s * W.problem.solution a := by
    have hh := costaActualGTChartAssembly_scaled_solution_eq_time_local H s hs α u t₀ K W a ha
    exact hh.symm.eq_of_nhds
  obtain ⟨hF,hPDE⟩ := heq s hs u hu hres (ψ a) hi hreg
  have hgrad := costaActualGTWeightedSourceLocalSolution_fderivWithin_eq_pullback H s hs α u
    W.gamma t₀ W.rho W.delta W.chart W.rho_pos W.delta_pos W.rho_eq W.delta_small
    W.level_closed W.level_interior a houter
  have hHess := costaActualGTWeightedSourceLocalSolution_closed_physical_hessian_reconstruction_inverse
    H s hs α u W.gamma t₀ W.rho W.delta W.chart W.rho_pos W.delta_pos W.rho_eq W.delta_small
    W.rho_le W.level_closed W.level_interior W.gamma_smooth W.speed_lower W.acceleration_bound
  refine ⟨hF,hval,?_,?_,?_⟩
  · change costaHeightOperator (costaArticleSectionKernel D) (ψ a,F (ψ a))
      (fderiv ℝ F (ψ a)) (fderiv ℝ (fderiv ℝ F) (ψ a)) = 0 at hPDE
    rw [hval,hD,hB] at hPDE
    exact hPDE
  · intro z
    have hEz : fderiv ℝ ψ a (E.symm z) = z := E.apply_symm_apply z
    rw [W.problem_gradient_eq]
    change A (ψ a) z = s * fderivWithin ℝ
      (costaActualGTWeightedSourceLocalSolution H s hs α u W.gamma t₀ W.rho W.chart)
        costaGTOuterHalfSquare a (E.symm z)
    rw [hgrad,ContinuousLinearMap.comp_apply,hEz]
    change A (ψ a) z = s * ((s⁻¹ : ℝ) * A (ψ a) z)
    simp [ne_of_gt hs]
  · intro x y
    have hh := hHess a houter x y
    change B (ψ a) x y = s *
      costaGTClosedSquareHessian (costaActualGTWeightedSourceLocalSolution H s hs α u W.gamma t₀ W.rho W.chart)
        a ![E.symm x,E.symm y] - A (ψ a) (iteratedFDeriv ℝ 2 ψ a ![E.symm x,E.symm y]) at hh
    rw [← W.problem_solution_eq,← W.problem_hessian_eq] at hh
    exact hh

end SteklovLean.Costa
