module

public import SteklovLean.Costa.BoundaryHessianNormalCompatibility

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8

/-- Differentiating the flat non-divergence equation in the normal direction
recovers the purely normal third derivative from the tangential Hessian trace
and the first derivatives of the source and principal coefficients. -/
theorem costaGTFlatObliqueProblem_pureNormal_thirdDerivative
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (x : CostaGTPlane) (hx : x ∈ costaGTOuterHalfSquareInterior)
    (hC3 : ContDiffAt ℝ 3 P.solution x)
    (T : CostaGTPlane [×2]→L[ℝ] ℝ)
    (hT : HasDerivAt (fun t : ℝ => P.solutionHessian (x+(t,0))) T 0)
    (hD : ∀ f ∈ [P.source,P.a11,P.a12,P.a22], DifferentiableAt ℝ f x) :
    fderiv ℝ P.solutionHessian x (0,1) ![(0,1),(0,1)] =
      (fderiv ℝ P.source x (0,1) -
       fderiv ℝ P.a11 x (0,1) * P.solutionHessian x ![(1,0),(1,0)] -
       P.a11 x * T ![(1,0),(0,1)] -
       fderiv ℝ P.a12 x (0,1) * (P.solutionHessian x ![(1,0),(0,1)] +
         P.solutionHessian x ![(0,1),(1,0)]) -
       P.a12 x * (2 * T ![(0,1),(0,1)]) -
       fderiv ℝ P.a22 x (0,1) * P.solutionHessian x ![(0,1),(0,1)]) / P.a22 x := by
  let H := P.solutionHessian
  let v : CostaGTPlane := (0,1)
  let w : CostaGTPlane := (1,0)
  let line : ℝ → CostaGTPlane := fun t => x+(0,t)
  have hline : HasDerivAt line v 0 := by
    have he := (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ))
    simpa [line,v] using he.const_add x
  have hline0 : line 0 = x := by simp [line,Prod.mk_zero_zero]
  have hlineIn : ∀ᶠ t in 𝓝 (0:ℝ), line t ∈ costaGTOuterHalfSquareInterior := by
    have hh : costaGTOuterHalfSquareInterior ∈ 𝓝 (line 0) := by
      rw [hline0]
      exact isOpen_interior.mem_nhds hx
    exact hline.continuousAt hh
  have heqH : H =ᶠ[𝓝 x] iteratedFDeriv ℝ 2 P.solution := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact P.solution_hessian_eq_iteratedFDeriv y hy
  have hH : DifferentiableAt ℝ H x := by
    have hh := (hC3.iteratedFDeriv_right (i := 2) (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact hh.congr_of_eventuallyEq heqH
  have hHline : HasDerivAt (H ∘ line) (fderiv ℝ H x v) 0 := by
    have hh : HasFDerivAt H (fderiv ℝ H x) (line 0) := by rw [hline0]; exact hH.hasFDerivAt
    exact hh.comp_hasDerivAt 0 hline
  have hscalar (a b : CostaGTPlane) : HasDerivAt (fun t => H (line t) ![a,b])
      (fderiv ℝ H x v ![a,b]) 0 := by
    let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ ![a,b]
    simpa [E,Function.comp_def] using E.hasFDerivAt.comp_hasDerivAt 0 hHline
  have hfield (f : CostaGTPlane → ℝ) (hf : DifferentiableAt ℝ f x) :
      HasDerivAt (fun t => f (line t)) (fderiv ℝ f x v) 0 := by
    have hh : HasFDerivAt f (fderiv ℝ f x) (line 0) := by rw [hline0]; exact hf.hasFDerivAt
    exact hh.comp_hasDerivAt 0 hline
  have hSource := hfield P.source (hD P.source (by simp))
  have ha11 := hfield P.a11 (hD P.a11 (by simp))
  have ha12 := hfield P.a12 (hD P.a12 (by simp))
  have ha22 := hfield P.a22 (hD P.a22 (by simp))
  have hEquation : (fun t => P.a11 (line t) * H (line t) ![w,w] +
      P.a12 (line t) * (H (line t) ![w,v] + H (line t) ![v,w]) +
      P.a22 (line t) * H (line t) ![v,v]) =ᶠ[𝓝 (0:ℝ)] (fun t => P.source (line t)) := by
    filter_upwards [hlineIn] with t ht
    have hh := P.equation (line t) ht
    rw [hb1,hb2,hc] at hh
    simpa only [costaGTFlatOperator,Pi.zero_apply,zero_mul,add_zero,← P.solution_hessian_eq_iteratedFDeriv (line t) ht,
      H,v,w] using hh
  have hL := ((ha11.mul (hscalar w w)).add (ha12.mul ((hscalar w v).add (hscalar v w)))).add
    (ha22.mul (hscalar v v))
  have hEquality := (hL.congr_of_eventuallyEq hEquation.symm).unique hSource
  have hcompat := costaGTFlatObliqueProblem_hessian_normal_compatibility K P x hx hC3 T hT
  have hswap : fderiv ℝ H x v ![v,w] = fderiv ℝ H x v ![w,v] := by
    have hh := heqH.fderiv_eq (𝕜 := ℝ)
    rw [hh]
    rw [fderiv_iteratedFDeriv_two_apply_eq_nested P.solution x v v w hC3,
      fderiv_iteratedFDeriv_two_apply_eq_nested P.solution x v w v hC3]
    exact fderiv_fderiv_fderiv_inner_symm_of_contDiffAt P.solution x v v w hC3
  have ha22pos : 0 < P.a22 x := by
    have hh := (P.elliptic x (interior_subset hx) v).1
    have hl := K.ellipticityLower_pos
    dsimp [v] at hh
    norm_num at hh
    linarith
  simp only [Pi.add_apply,hline0] at hEquality
  rw [hcompat w,hcompat v,hswap,hcompat v] at hEquality
  dsimp [H,v,w] at hEquality ⊢
  apply (eq_div_iff (ne_of_gt ha22pos)).2
  linarith

/-- The purely normal third derivative of an actual Costa chart satisfies
the differentiated nonlinear GT equation. The coefficients are those of
the same actual chart problem, and their differentiability is derived. -/
theorem costaMeridian_actual_nonlinear_chart_pureNormal_formula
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
      ∀ (Kq : CostaGTFlatObliqueControls) (Q : CostaGTFlatObliqueProblem Kq)
        (hαq : Kq.alpha = K.alpha) (hsol : Q.solution = W.problem.solution)
        (hess : Q.solutionHessian = W.problem.solutionHessian)
        (hb1 : Q.b1 = 0) (hb2 : Q.b2 = 0) (hc : Q.c = 0)
        (Bβ Hβ : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls Kq Q Bβ Hβ),
      (∀ z (hz : z ∈ costaGTOuterHalfSquare),
        let ψ := costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart
        let E := costaGTPhysicalArticleMap_fderivEquiv ε hε W.rho W.rho_pos W.rho_le
          W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz
        let P := costaGTChartSymbolFrame E (fderiv ℝ (costaArticleSectionKernel D)
          (ψ z,ε*W.problem.solution z)) (costaGTPhysicalGradientFromJet ε E (W.problem.solutionGradient z))
        let F := costaGTChartHeightOperator ε E (iteratedFDeriv ℝ 2 ψ z)
          (costaArticleSectionKernel D) (ψ z,ε*W.problem.solution z) (W.problem.solutionGradient z)
        Q.a11 z = ε^2*W.rho^2*inner ℝ P.1 P.1 ∧
        Q.a12 z = ε^2*W.rho^2*inner ℝ P.1 P.2 ∧
        Q.a22 z = ε^2*W.rho^2*inner ℝ P.2 P.2 ∧
        Q.source z = -(ε*W.rho^2)*F 0) →
      ∃ A : ℝ≥0, ∃ T : CostaGTPlane → (CostaGTPlane [×2]→L[ℝ] ℝ),
        HolderOnWith A K.alpha T costaGTQuarterHalfSquare ∧
        (∀ z ∈ costaGTQuarterHalfSquare,
          HasDerivAt (fun t : ℝ => W.problem.solutionHessian (costaGTSpatialDilation (1/4) z+(t,0))) (T z) 0) ∧
        ∀ z ∈ interior costaGTQuarterHalfSquare,
          let y := costaGTSpatialDilation (1/4) z
          fderiv ℝ W.problem.solutionHessian y (0,1) ![(0,1),(0,1)] =
            (fderiv ℝ Q.source y (0,1) -
             fderiv ℝ Q.a11 y (0,1) * W.problem.solutionHessian y ![(1,0),(1,0)] -
             Q.a11 y * T z ![(1,0),(0,1)] -
             fderiv ℝ Q.a12 y (0,1) * (W.problem.solutionHessian y ![(1,0),(0,1)] +
               W.problem.solutionHessian y ![(0,1),(1,0)]) -
             Q.a12 y * (2 * T z ![(0,1),(0,1)]) -
             fderiv ℝ Q.a22 y (0,1) * W.problem.solutionHessian y ![(0,1),(0,1)]) / Q.a22 y := by
  have hα1 : K.alpha ≤ 1 := by exact_mod_cast K.alpha_lt_one.le
  obtain ⟨ηT,hηT,δT,hδT,htrace⟩ :=
    costaMeridian_actual_nonlinear_chart_boundary_hessian_normal_compatible D ha H O K R hR
  obtain ⟨s,hs,hbridge⟩ := costaMeridian_height_pullback_C3_corrected D ha H O K.alpha K.alpha_pos K.alpha_lt_one
  obtain ⟨e,he,hregular⟩ := costaActualGTChartAssembly_regular_uniform H K.alpha K
  obtain ⟨δs,hδs,es,hes,hsource⟩ :=
    costaActualGTChart_nonlinearSource_oneSidedHolderJet H D ha K.alpha K.alpha_pos hα1 K O
  obtain ⟨ep,hep,hprincipal⟩ :=
    costaActualGTChart_principalCoefficients_oneSidedHolderJets H D ha K.alpha K.alpha_pos hα1 K O
  refine ⟨min ηT (min s δs),lt_min hηT (lt_min hs hδs),
    min δT (min e (min es ep)),lt_min hδT (lt_min he (lt_min hes hep)),?_⟩
  intro ε hε he' hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu heq hbc t₀ W hRW Kq Q hαq hsol hess hb1 hb2 hc Bβ Hβ hP hmatrix
  have heT : ε < δT := he'.trans_le (min_le_left _ _)
  have he1 : ε < e := (he'.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hes' : ε < es := ((he'.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hep' : ε < ep := ((he'.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have huT : ‖u‖ < ηT := hu.trans_le (min_le_left _ _)
  have hu1 : ‖u‖ < s := (hu.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hus : ‖u‖ ≤ δs := ((hu.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).le
  obtain ⟨A,T,hTH,hTder,hcompat⟩ := htrace ε hε heT hr u huT heq hbc t₀ W hRW
  have hreg : ∀ p ∈ costaGTOuterHalfSquareInterior,
      costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart p ∈ costaRegularParameters := by
    intro p hp
    exact hregular ε hε he1 u t₀ W p (interior_subset hp)
  have hchart := costaGTPhysicalTimeLocal_chart_conditions H ε hε K.alpha u W.gamma t₀ W.rho W.delta W.chart
    W.rho_pos W.delta_pos W.rho_eq W.delta_small W.level_interior hreg
    (costaGTPhysicalTimeLocal H ε hε K.alpha u W.gamma t₀ W.rho W.chart) (fun _ _ => Filter.EventuallyEq.rfl)
  have hmatrix' : ∀ z (hz : z ∈ costaGTOuterHalfSquare),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart
      let E := costaGTPhysicalArticleMap_fderivEquiv ε hε W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz
      let P := costaGTChartSymbolFrame E (fderiv ℝ (costaArticleSectionKernel D)
        (ψ z,ε*W.problem.solution z)) (costaGTPhysicalGradientFromJet ε E (W.problem.solutionGradient z))
      Q.a11 z = ε^2*W.rho^2*inner ℝ P.1 P.1 ∧
      Q.a12 z = ε^2*W.rho^2*inner ℝ P.1 P.2 ∧
      Q.a22 z = ε^2*W.rho^2*inner ℝ P.2 P.2 := by
    intro z hz
    exact ⟨(hmatrix z hz).1,(hmatrix z hz).2.1,(hmatrix z hz).2.2.1⟩
  have hsource' := hsource ε hε hes' u hus t₀ W Kq Q hαq hess Bβ Hβ hP
    (by intro z hz; exact (hmatrix z hz).2.2.2)
  have hprincipal' := hprincipal ε hε hep' u t₀ W Kq Q hαq hess Bβ Hβ hP hmatrix'
  have hdiff (y : CostaGTPlane) (hy : y ∈ costaGTOuterHalfSquareInterior) :
      ∀ f ∈ [Q.source,Q.a11,Q.a12,Q.a22], DifferentiableAt ℝ f y := by
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · obtain ⟨C,Df,hf,hDf,hH,hder⟩ := hsource'
      exact (hder y hy).differentiableAt
    · obtain ⟨C,Df,hf,hDf,hH,hder⟩ := hprincipal' Q.a11 (by simp)
      exact (hder y hy).differentiableAt
    · obtain ⟨C,Df,hf,hDf,hH,hder⟩ := hprincipal' Q.a12 (by simp)
      exact (hder y hy).differentiableAt
    · obtain ⟨C,Df,hf,hDf,hH,hder⟩ := hprincipal' Q.a22 (by simp)
      exact (hder y hy).differentiableAt
  refine ⟨A,T,hTH,hTder,?_⟩
  intro z hz y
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
  have hC3 : ContDiffAt ℝ 3 Q.solution y := by
    rw [hsol]
    exact hscaled.congr_of_eventuallyEq heq'
  have hTQ : HasDerivAt (fun t : ℝ => Q.solutionHessian (y+(t,0))) (T z) 0 := by
    simpa only [hess] using hTder z (interior_subset hz)
  simpa only [hess] using costaGTFlatObliqueProblem_pureNormal_thirdDerivative Kq Q hb1 hb2 hc y hy
    hC3 (T z) hTQ (hdiff y hy)


end SteklovLean.Costa
