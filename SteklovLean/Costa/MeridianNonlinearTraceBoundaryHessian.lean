module

public import SteklovLean.Costa.BoundaryCompactSmoothBounds
public import SteklovLean.Costa.BoundaryDifferenceTangentialTrace
public import SteklovLean.Costa.MeridianActualGTProblem
public import SteklovLean.Costa.MeridianCorrectedBoundaryHessian

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Metric Complex CostaChallenge Manifold
open scoped NNReal Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 500000
set_option linter.style.haveILetI false

/-- The tangential Hessian bootstrap applies to a nonlinear GT problem when
its solution and one-sided Hessian are the actual assembled source jets. -/
theorem costaMeridian_nonlinearGT_boundary_hessian_tangential_of_trace
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls) :
    ∃ s e : ℝ, 0 < s ∧ 0 < e ∧ ∀ ε (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε K.alpha),
      ε < e → ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε K.alpha u x.val +
          costaRegularCarrierResidual D H ε hε K.alpha u x = 0) →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H ε hε K.alpha u t₀ K)
        (Kq : CostaGTFlatObliqueControls) (Q : CostaGTFlatObliqueProblem Kq)
        (hQ : Q.solution = W.problem.solution)
        (hQhess : Q.solutionHessian = W.problem.solutionHessian)
        (Bβ Hβ : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls Kq Q Bβ Hβ)
        (MC LC MB LB : ℝ) (hMC : 0 ≤ MC) (hLC : 0 ≤ LC) (hMB : 0 ≤ MB) (hLB : 0 ≤ LB)
    (hcoeff : ∀ f ∈ [Q.source,Q.a11,Q.a12,Q.a22,Q.b1,Q.b2,Q.c],
      ∃ df : CostaGTPlane → ℝ,
      (∀ z ∈ costaGTInnerHalfSquare, HasDerivAt (fun t : ℝ => f (z+(t,0))) (df z) 0) ∧
      (∀ z ∈ costaGTInnerHalfSquare, ‖df z‖ ≤ MC) ∧
      (∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
        dist (df x) (df y) ≤ LC * dist x y ^ (Kq.alpha : ℝ)))
    (hbeta : ∀ b ∈ [Q.beta1,Q.beta2],
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ b z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ (deriv b) z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv b z‖ ≤ MB) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv (deriv b) z‖ ≤ MB) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv b x) (deriv b y) ≤ LB * dist x y ^ (Kq.alpha : ℝ)) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv (deriv b) x) (deriv (deriv b) y) ≤ LB * dist x y ^ (Kq.alpha : ℝ)))
    (hd : (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ Q.boundaryDerivative z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv Q.boundaryDerivative z‖ ≤ MB) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv Q.boundaryDerivative x) (deriv Q.boundaryDerivative y) ≤ LB * dist x y ^ (Kq.alpha : ℝ))),
      ∃ A : ℝ≥0, ∃ T : CostaGTPlane → (CostaGTPlane [×2]→L[ℝ] ℝ),
        HolderOnWith A Kq.alpha T costaGTQuarterHalfSquare ∧
        ∀ z ∈ costaGTQuarterHalfSquare,
          HasDerivAt (fun t : ℝ => W.problem.solutionHessian (costaGTSpatialDilation (1/4) z + (t,0))) (T z) 0 := by
  obtain ⟨s,hs,hbridge⟩ := costaMeridian_height_pullback_C3_corrected D ha H O K.alpha K.alpha_pos K.alpha_lt_one
  obtain ⟨e,he,hregular⟩ := costaActualGTChartAssembly_regular_uniform H K.alpha K
  refine ⟨s,e,hs,he,?_⟩
  intro ε hε u hεsmall hu heq t₀ W Kq Q hQ hQhess Bβ Hβ hP MC LC MB LB hMC hLC hMB hLB hcoeff hbeta hd
  have hreg : ∀ p ∈ costaGTOuterHalfSquareInterior,
      costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart p ∈ costaRegularParameters := by
    intro p hp
    exact hregular ε hε hεsmall u t₀ W p (interior_subset hp)
  have hchart := costaGTPhysicalTimeLocal_chart_conditions H ε hε K.alpha u W.gamma t₀ W.rho W.delta W.chart
    W.rho_pos W.delta_pos W.rho_eq W.delta_small W.level_interior hreg
    (costaGTPhysicalTimeLocal H ε hε K.alpha u W.gamma t₀ W.rho W.chart) (fun _ _ => Filter.EventuallyEq.rfl)
  have hC3 : ∀ z ∈ interior costaGTQuarterHalfSquare,
      ContDiffAt ℝ 3 W.problem.solution (costaGTSpatialDilation (1/4) z) := by
    intro z hz
    let y := costaGTSpatialDilation (1/4) z
    have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
      costaGTQuarterHalfSquare_subset_inner.trans (fun z hz =>
        (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
    have hz' : z ∈ costaGTOuterHalfSquareInterior := interior_mono hsub hz
    have hy0 : y ∈ interior costaGTInnerHalfSquare := costaGTQuarterDilation_outerInterior_to_innerInterior hz'
    have hy : y ∈ costaGTOuterHalfSquareInterior :=
      (costaGTInnerHalfSquareInterior_tangential_overlap 0 (by norm_num) hy0).1
    obtain ⟨hg,hp,hr,he⟩ := hchart z hz
    have htime : ContDiffAt ℝ 3 (costaGTPhysicalTimeLocal H ε hε K.alpha u W.gamma t₀ W.rho W.chart) y :=
      hbridge ε hε u hu heq _ _ y hg hp hr he
    have hscaled : ContDiffAt ℝ 3 (fun q => ε⁻¹ * costaGTPhysicalTimeLocal H ε hε K.alpha u W.gamma t₀ W.rho W.chart q) y :=
      by simpa [smul_eq_mul] using htime.const_smul ε⁻¹
    have heq' : W.problem.solution =ᶠ[𝓝 y]
        (fun q => ε⁻¹ * costaGTPhysicalTimeLocal H ε hε K.alpha u W.gamma t₀ W.rho W.chart q) := by
      filter_upwards [costaActualGTChartAssembly_scaled_solution_eq_time_local H ε hε K.alpha u t₀ K W y hy] with q hq
      rw [← hq]
      simp [ne_of_gt hε]
    exact hscaled.congr_of_eventuallyEq heq'
  have hC3Q : ∀ z ∈ interior costaGTQuarterHalfSquare,
      ContDiffAt ℝ 3 Q.solution (costaGTSpatialDilation (1/4) z) := by
    intro z hz
    rw [hQ]
    exact hC3 z hz
  have hresult := costaGTHessianDifference_derivative_schauder_of_C3_of_trace O Kq Q Bβ Hβ hP MC LC MB LB
    hMC hLC hMB hLB hcoeff hbeta hd hC3Q
  simpa only [hQhess] using hresult


/-- The genuine nonlinear chart problem has the original source jets and
first-order oblique controls; if its displayed higher data bounds hold, its
actual one-sided Hessian has a Hölder tangential derivative. -/
theorem costaMeridian_actual_nonLinear_chart_boundary_hessian_tangential_of_trace
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) (R : ℝ) (hR : 0 < R) :
    ∃ Kq : CostaGTFlatObliqueControls, Kq.alpha = K.alpha ∧ ∃ B : ℝ≥0,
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
      ∃ Q : CostaGTFlatObliqueProblem Kq, Q.solution = W.problem.solution ∧
        Q.solutionGradient = W.problem.solutionGradient ∧ Q.solutionHessian = W.problem.solutionHessian ∧
        Q.b1 = 0 ∧ Q.b2 = 0 ∧ Q.c = 0 ∧
        (∀ x (hx : x ∈ costaGTOuterHalfSquare),
          let ψ := costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart
          let E := costaGTPhysicalArticleMap_fderivEquiv ε hε W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound x hx
          let P := costaGTChartSymbolFrame E (fderiv ℝ (costaArticleSectionKernel D)
            (ψ x,ε * W.problem.solution x))
            (costaGTPhysicalGradientFromJet ε E (W.problem.solutionGradient x))
          let F := costaGTChartHeightOperator ε E (iteratedFDeriv ℝ 2 ψ x)
            (costaArticleSectionKernel D) (ψ x,ε * W.problem.solution x) (W.problem.solutionGradient x)
          Q.a11 x = ε^2*W.rho^2*inner ℝ P.1 P.1 ∧
          Q.a12 x = ε^2*W.rho^2*inner ℝ P.1 P.2 ∧
          Q.a22 x = ε^2*W.rho^2*inner ℝ P.2 P.2 ∧
          Q.source x = -(ε*W.rho^2)*F 0) ∧
        CostaGTBoundaryVectorFirstOrderControls Kq Q B B ∧
        (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ Q.beta1 x ∧ ContDiffAt ℝ ∞ Q.beta2 x) ∧
        (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ Q.boundaryDerivative x) ∧
        ∀ (MC LC MB LB : ℝ) (hMC : 0 ≤ MC) (hLC : 0 ≤ LC) (hMB : 0 ≤ MB) (hLB : 0 ≤ LB)
    (hcoeff : ∀ f ∈ [Q.source,Q.a11,Q.a12,Q.a22,Q.b1,Q.b2,Q.c],
      ∃ df : CostaGTPlane → ℝ,
      (∀ z ∈ costaGTInnerHalfSquare, HasDerivAt (fun t : ℝ => f (z+(t,0))) (df z) 0) ∧
      (∀ z ∈ costaGTInnerHalfSquare, ‖df z‖ ≤ MC) ∧
      (∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
        dist (df x) (df y) ≤ LC * dist x y ^ (Kq.alpha : ℝ)))
    (hbeta : ∀ b ∈ [Q.beta1,Q.beta2],
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ b z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ (deriv b) z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv b z‖ ≤ MB) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv (deriv b) z‖ ≤ MB) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv b x) (deriv b y) ≤ LB * dist x y ^ (Kq.alpha : ℝ)) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv (deriv b) x) (deriv (deriv b) y) ≤ LB * dist x y ^ (Kq.alpha : ℝ)))
    (hd : (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ Q.boundaryDerivative z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv Q.boundaryDerivative z‖ ≤ MB) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv Q.boundaryDerivative x) (deriv Q.boundaryDerivative y) ≤ LB * dist x y ^ (Kq.alpha : ℝ))),
      ∃ A : ℝ≥0, ∃ T : CostaGTPlane → (CostaGTPlane [×2]→L[ℝ] ℝ),
        HolderOnWith A Kq.alpha T costaGTQuarterHalfSquare ∧
        ∀ z ∈ costaGTQuarterHalfSquare,
          HasDerivAt (fun t : ℝ => W.problem.solutionHessian (costaGTSpatialDilation (1/4) z + (t,0))) (T z) 0 := by
  obtain ⟨Kq,hKq,B,S,SH,G,hG,η,hη,δ,hδ,hproblem⟩ :=
    costaMeridian_actualGTProblem_of_solution H D ha K.alpha K.alpha_pos K.alpha_lt_one K R hR
  obtain ⟨s,e,hs,he,hderivative⟩ := costaMeridian_nonlinearGT_boundary_hessian_tangential_of_trace D ha H O K
  refine ⟨Kq,hKq,B,min η s,lt_min hη hs,min δ e,lt_min hδ he,?_⟩
  intro ε hε he' hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu heq hbc t₀ W hRW
  obtain ⟨Q,hsol,hgrad,hhess,hb1,hb2,hc,hsup,hsource,hsourceH,hbd,hbd',hbdH,hmatrix,hcontrols,hβsmooth,hdsmooth⟩ :=
    hproblem ε hε (he'.trans_le (min_le_left _ _)) hr u
      (hu.trans_le (min_le_left _ _)) heq hbc t₀ W hRW
  refine ⟨Q,hsol,hgrad,hhess,hb1,hb2,hc,hmatrix,hcontrols,hβsmooth,hdsmooth,?_⟩
  intro MC LC MB LB hMC hLC hMB hLB hcoeff hbeta hd
  exact hderivative ε hε u (he'.trans_le (min_le_right _ _))
    (hu.trans_le (min_le_right _ _)) heq t₀ W Kq Q hsol hhess B B hcontrols
      MC LC MB LB hMC hLC hMB hLB hcoeff hbeta hd


/-- For the genuine nonlinear chart problem, the constructed smooth boundary
fields discharge all numerical higher boundary derivative bounds. -/
theorem costaMeridian_actual_nonlinear_chart_smooth_boundary_hessian_of_trace
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) (R : ℝ) (hR : 0 < R) :
    ∃ Kq : CostaGTFlatObliqueControls, Kq.alpha = K.alpha ∧ ∃ B : ℝ≥0,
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
      ∃ Q : CostaGTFlatObliqueProblem Kq, Q.solution = W.problem.solution ∧
        Q.solutionGradient = W.problem.solutionGradient ∧ Q.solutionHessian = W.problem.solutionHessian ∧
        Q.b1 = 0 ∧ Q.b2 = 0 ∧ Q.c = 0 ∧
        (∀ x (hx : x ∈ costaGTOuterHalfSquare),
          let ψ := costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart
          let E := costaGTPhysicalArticleMap_fderivEquiv ε hε W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound x hx
          let P := costaGTChartSymbolFrame E (fderiv ℝ (costaArticleSectionKernel D)
            (ψ x,ε * W.problem.solution x))
            (costaGTPhysicalGradientFromJet ε E (W.problem.solutionGradient x))
          let F := costaGTChartHeightOperator ε E (iteratedFDeriv ℝ 2 ψ x)
            (costaArticleSectionKernel D) (ψ x,ε * W.problem.solution x) (W.problem.solutionGradient x)
          Q.a11 x = ε^2*W.rho^2*inner ℝ P.1 P.1 ∧
          Q.a12 x = ε^2*W.rho^2*inner ℝ P.1 P.2 ∧
          Q.a22 x = ε^2*W.rho^2*inner ℝ P.2 P.2 ∧
          Q.source x = -(ε*W.rho^2)*F 0) ∧
        CostaGTBoundaryVectorFirstOrderControls Kq Q B B ∧
        ∀ (MC LC : ℝ) (hMC : 0 ≤ MC) (hLC : 0 ≤ LC)
    (hcoeff : ∀ f ∈ [Q.source,Q.a11,Q.a12,Q.a22,Q.b1,Q.b2,Q.c],
      ∃ df : CostaGTPlane → ℝ,
      (∀ z ∈ costaGTInnerHalfSquare, HasDerivAt (fun t : ℝ => f (z+(t,0))) (df z) 0) ∧
      (∀ z ∈ costaGTInnerHalfSquare, ‖df z‖ ≤ MC) ∧
      (∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
        dist (df x) (df y) ≤ LC * dist x y ^ (Kq.alpha : ℝ))),
      ∃ A : ℝ≥0, ∃ T : CostaGTPlane → (CostaGTPlane [×2]→L[ℝ] ℝ),
        HolderOnWith A Kq.alpha T costaGTQuarterHalfSquare ∧
        ∀ z ∈ costaGTQuarterHalfSquare,
          HasDerivAt (fun t : ℝ => W.problem.solutionHessian (costaGTSpatialDilation (1/4) z + (t,0))) (T z) 0 := by
  obtain ⟨Kq,hKq,B,η,hη,δ,hδ,hchart⟩ :=
    costaMeridian_actual_nonLinear_chart_boundary_hessian_tangential_of_trace D ha H O K R hR
  refine ⟨Kq,hKq,B,η,hη,δ,hδ,?_⟩
  intro ε hε he hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu heq hbc t₀ W hRW
  obtain ⟨Q,hsol,hgrad,hhess,hb1,hb2,hc,hmatrix,hcontrols,hβsmooth,hdsmooth,hderivative⟩ := hchart ε hε he hr u hu heq hbc t₀ W hRW
  refine ⟨Q,hsol,hgrad,hhess,hb1,hb2,hc,hmatrix,hcontrols,?_⟩
  intro MC LC hMC hLC hcoeff
  have hβ3 : ∀ b ∈ [Q.beta1,Q.beta2], ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ 3 b x := by
    intro b hb x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact ((hβsmooth x hx).1).of_le (by norm_num)
    · exact ((hβsmooth x hx).2).of_le (by norm_num)
  obtain ⟨MB,LB,hMB,hLB,hbeta,hdiff,hdbound,hdholder⟩ :=
    costaGTBoundary_smooth_germs_high_order_bounds Kq Q hβ3
      (fun x hx => (hdsmooth x hx).of_le (by simp))
  exact hderivative MC LC MB LB hMC hLC hMB hLB hcoeff hbeta ⟨hdiff,hdbound,hdholder⟩


/-- One-sided coefficient jets suffice for the true nonlinear chart. -/
theorem costaMeridian_actual_nonlinear_chart_boundary_hessian_of_oneSidedJet
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) (R : ℝ) (hR : 0 < R) :
    ∃ Kq : CostaGTFlatObliqueControls, Kq.alpha = K.alpha ∧ ∃ B : ℝ≥0,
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
      ∃ Q : CostaGTFlatObliqueProblem Kq, Q.solution = W.problem.solution ∧
        Q.solutionGradient = W.problem.solutionGradient ∧ Q.solutionHessian = W.problem.solutionHessian ∧
        Q.b1 = 0 ∧ Q.b2 = 0 ∧ Q.c = 0 ∧
        (∀ x (hx : x ∈ costaGTOuterHalfSquare),
          let ψ := costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart
          let E := costaGTPhysicalArticleMap_fderivEquiv ε hε W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound x hx
          let P := costaGTChartSymbolFrame E (fderiv ℝ (costaArticleSectionKernel D)
            (ψ x,ε * W.problem.solution x))
            (costaGTPhysicalGradientFromJet ε E (W.problem.solutionGradient x))
          let F := costaGTChartHeightOperator ε E (iteratedFDeriv ℝ 2 ψ x)
            (costaArticleSectionKernel D) (ψ x,ε * W.problem.solution x) (W.problem.solutionGradient x)
          Q.a11 x = ε^2*W.rho^2*inner ℝ P.1 P.1 ∧
          Q.a12 x = ε^2*W.rho^2*inner ℝ P.1 P.2 ∧
          Q.a22 x = ε^2*W.rho^2*inner ℝ P.2 P.2 ∧
          Q.source x = -(ε*W.rho^2)*F 0) ∧
        CostaGTBoundaryVectorFirstOrderControls Kq Q B B ∧
        ∀ (MC LC : ℝ) (hMC : 0 ≤ MC) (hLC : 0 ≤ LC)
    (hcoeff : ∀ f ∈ [Q.source,Q.a11,Q.a12,Q.a22,Q.b1,Q.b2,Q.c],
      ∃ Df : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ,
      ContinuousOn f costaGTOuterHalfSquare ∧ ContinuousOn Df costaGTOuterHalfSquare ∧
      (∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt f (Df z) z) ∧
      (∀ z ∈ costaGTInnerHalfSquare, ‖Df z (1,0)‖ ≤ MC) ∧
      (∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
        dist (Df x (1,0)) (Df y (1,0)) ≤ LC * dist x y ^ (Kq.alpha : ℝ))),
      ∃ A : ℝ≥0, ∃ T : CostaGTPlane → (CostaGTPlane [×2]→L[ℝ] ℝ),
        HolderOnWith A Kq.alpha T costaGTQuarterHalfSquare ∧
        ∀ z ∈ costaGTQuarterHalfSquare,
          HasDerivAt (fun t : ℝ => W.problem.solutionHessian (costaGTSpatialDilation (1/4) z + (t,0))) (T z) 0 := by
  obtain ⟨Kq,hKq,B,η,hη,δ,hδ,hchart⟩ :=
    costaMeridian_actual_nonlinear_chart_smooth_boundary_hessian_of_trace D ha H O K R hR
  refine ⟨Kq,hKq,B,η,hη,δ,hδ,?_⟩
  intro ε hε he hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu heq hbc t₀ W hRW
  obtain ⟨Q,hsol,hgrad,hhess,hb1,hb2,hc,hmatrix,hcontrols,hderivative⟩ := hchart ε hε he hr u hu heq hbc t₀ W hRW
  refine ⟨Q,hsol,hgrad,hhess,hb1,hb2,hc,hmatrix,hcontrols,?_⟩
  intro MC LC hMC hLC hcoeff
  apply hderivative MC LC hMC hLC
  intro f hf
  obtain ⟨Df,hfcont,hDfcont,hfder,hbound,hholder⟩ := hcoeff f hf
  exact ⟨fun z => Df z (1,0),
    costaGTInner_tangentialTrace_of_oneSidedJet f Df hfcont hDfcont hfder,hbound,hholder⟩

end SteklovLean.Costa
