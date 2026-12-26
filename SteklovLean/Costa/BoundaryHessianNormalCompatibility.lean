module

public import SteklovLean.Costa.BoundaryFiniteJetBounds

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8

/-- A tangential derivative trace of a C³ Hessian determines the normal
variation of each Hessian component with a tangential argument, at every
interior point. No extension across the boundary is used. -/
theorem costaGTFlatObliqueProblem_hessian_normal_compatibility
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (x : CostaGTPlane) (hx : x ∈ costaGTOuterHalfSquareInterior)
    (hC3 : ContDiffAt ℝ 3 P.solution x)
    (T : CostaGTPlane [×2]→L[ℝ] ℝ)
    (hT : HasDerivAt (fun t : ℝ => P.solutionHessian (x+(t,0))) T 0) :
    ∀ b : CostaGTPlane,
      fderiv ℝ P.solutionHessian x (0,1) ![(1,0),b] = T ![b,(0,1)] := by
  have heq : P.solutionHessian =ᶠ[𝓝 x] iteratedFDeriv ℝ 2 P.solution := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact P.solution_hessian_eq_iteratedFDeriv y hy
  have hfder : fderiv ℝ P.solutionHessian x = fderiv ℝ (iteratedFDeriv ℝ 2 P.solution) x :=
    heq.fderiv_eq
  have hD : DifferentiableAt ℝ P.solutionHessian x := by
    have hh : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 P.solution) x :=
      (hC3.iteratedFDeriv_right (i := 2) (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact hh.congr_of_eventuallyEq heq
  have hline : HasDerivAt (fun t : ℝ => x+(t,0)) ((1,0):CostaGTPlane) 0 := by
    have he := (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
    simpa using he.const_add x
  have hder : HasDerivAt (fun t : ℝ => P.solutionHessian (x+(t,0)))
      (fderiv ℝ P.solutionHessian x (1,0)) 0 := by
    have hH : HasFDerivAt P.solutionHessian (fderiv ℝ P.solutionHessian x) (x+(0,0)) := by
      rw [show (0,0) = (0 : CostaGTPlane) from rfl,add_zero]
      exact hD.hasFDerivAt
    change HasDerivAt (P.solutionHessian ∘ fun t : ℝ => x+(t,0)) _ 0
    exact hH.comp_hasDerivAt 0 hline
  have hTeq : T = fderiv ℝ P.solutionHessian x (1,0) := hT.unique hder
  intro b
  rw [hTeq,hfder]
  rw [fderiv_iteratedFDeriv_two_apply_eq_nested P.solution x (0,1) (1,0) b hC3,
    fderiv_iteratedFDeriv_two_apply_eq_nested P.solution x (1,0) b (0,1) hC3]
  exact fderiv_fderiv_fderiv_cycle_of_contDiffAt P.solution x (0,1) (1,0) b hC3

/-- The actual nonlinear solution has the Hölder tangential Hessian trace,
which agrees in the interior with the corresponding normal third-derivative
components by symmetry. -/
theorem costaMeridian_actual_nonlinear_chart_boundary_hessian_normal_compatible
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) (R : ℝ) (hR : 0 < R) :
    ∃ η > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ →
      ∀ hr : ε < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H ε hε hr
      letI := costaExteriorChartedSpace_isManifold H ε hε hr
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε K.alpha), ‖u‖ < η →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε K.alpha u x.val +
          costaRegularCarrierResidual D H ε hε K.alpha u x = 0) →
      (∀ p : costaRegularExteriorSet ε, SurfaceModel.IsBoundaryPoint p →
        costaChallengeTransportedEquation D
          (fun q : costaRegularExteriorSet ε => D.position q.val)
          (fun q : costaRegularExteriorSet ε => D.normal q.val)
          (fun q : costaRegularExteriorSet ε => costaChallengeWeightedValue H ε hε K.alpha u q.val)
          (fun q : costaRegularExteriorSet ε => D.theta q.val) p) →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H ε hε K.alpha u t₀ K), R ≤ W.rho →
      ∃ A : ℝ≥0, ∃ T : CostaGTPlane → (CostaGTPlane [×2]→L[ℝ] ℝ),
        HolderOnWith A K.alpha T costaGTQuarterHalfSquare ∧
        (∀ z ∈ costaGTQuarterHalfSquare,
          HasDerivAt (fun t : ℝ => W.problem.solutionHessian (costaGTSpatialDilation (1/4) z + (t,0))) (T z) 0) ∧
        ∀ z ∈ interior costaGTQuarterHalfSquare, ∀ b : CostaGTPlane,
          fderiv ℝ W.problem.solutionHessian (costaGTSpatialDilation (1/4) z) (0,1) ![(1,0),b] = T z ![b,(0,1)] := by
  obtain ⟨η,hη,δ,hδ,htangent⟩ :=
    costaMeridian_actual_nonlinear_chart_boundary_hessian_tangential D ha H O K R hR
  obtain ⟨s,hs,hbridge⟩ :=
    costaMeridian_height_pullback_C3_corrected D ha H O K.alpha K.alpha_pos K.alpha_lt_one
  obtain ⟨e,he,hregular⟩ := costaActualGTChartAssembly_regular_uniform H K.alpha K
  refine ⟨min η s,lt_min hη hs,min δ e,lt_min hδ he,?_⟩
  intro ε hε he' hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu heq hbc t₀ W hRW
  have he0 : ε < δ := he'.trans_le (min_le_left _ _)
  have he1 : ε < e := he'.trans_le (min_le_right _ _)
  have hu0 : ‖u‖ < η := hu.trans_le (min_le_left _ _)
  have hu1 : ‖u‖ < s := hu.trans_le (min_le_right _ _)
  obtain ⟨A,T,hTH,hTder⟩ := htangent ε hε he0 hr u hu0 heq hbc t₀ W hRW
  have hreg : ∀ p ∈ costaGTOuterHalfSquareInterior,
      costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart p ∈ costaRegularParameters := by
    intro p hp
    exact hregular ε hε he1 u t₀ W p (interior_subset hp)
  have hchart := costaGTPhysicalTimeLocal_chart_conditions H ε hε K.alpha u W.gamma t₀ W.rho W.delta W.chart
    W.rho_pos W.delta_pos W.rho_eq W.delta_small W.level_interior hreg
    (costaGTPhysicalTimeLocal H ε hε K.alpha u W.gamma t₀ W.rho W.chart) (fun _ _ => Filter.EventuallyEq.rfl)
  refine ⟨A,T,hTH,hTder,?_⟩
  intro z hz b
  let y := costaGTSpatialDilation (1/4) z
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hz' : z ∈ costaGTOuterHalfSquareInterior := interior_mono hsub hz
  have hy0 : y ∈ interior costaGTInnerHalfSquare := costaGTQuarterDilation_outerInterior_to_innerInterior hz'
  have hy : y ∈ costaGTOuterHalfSquareInterior :=
    (costaGTInnerHalfSquareInterior_tangential_overlap 0 (by norm_num) hy0).1
  obtain ⟨hg,hp,hr',he''⟩ := hchart z hz
  have htime : ContDiffAt ℝ 3 (costaGTPhysicalTimeLocal H ε hε K.alpha u W.gamma t₀ W.rho W.chart) y :=
    hbridge ε hε u hu1 heq _ _ y hg hp hr' he''
  have hscaled : ContDiffAt ℝ 3 (fun q => ε⁻¹ * costaGTPhysicalTimeLocal H ε hε K.alpha u W.gamma t₀ W.rho W.chart q) y :=
    by simpa [smul_eq_mul] using htime.const_smul ε⁻¹
  have heq' : W.problem.solution =ᶠ[𝓝 y]
      (fun q => ε⁻¹ * costaGTPhysicalTimeLocal H ε hε K.alpha u W.gamma t₀ W.rho W.chart q) := by
    filter_upwards [costaActualGTChartAssembly_scaled_solution_eq_time_local H ε hε K.alpha u t₀ K W y hy] with q hq
    rw [← hq]
    simp [ne_of_gt hε]
  have hC3 : ContDiffAt ℝ 3 W.problem.solution y := hscaled.congr_of_eventuallyEq heq'
  exact costaGTFlatObliqueProblem_hessian_normal_compatibility K W.problem y hy hC3 (T z)
    (hTder z (interior_subset hz)) b


end SteklovLean.Costa
