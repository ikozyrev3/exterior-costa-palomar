module

public import SteklovLean.Costa.MeridianDifferentiatedBulkHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

/-- Differentiating the exact non-divergence equation in the tangential
direction gives the bulk equation for the tangential solution derivative. -/
theorem costaGTFlatObliqueProblem_tangential_interior_equation
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (x : CostaGTPlane) (hx : x ∈ costaGTOuterHalfSquareInterior)
    (hC3 : ContDiffAt ℝ 3 P.solution x)
    (hD : ∀ f ∈ [P.source,P.a11,P.a12,P.a22], DifferentiableAt ℝ f x) :
    P.a11 x * fderiv ℝ P.solutionHessian x (1,0) ![(1,0),(1,0)] +
      P.a12 x * (fderiv ℝ P.solutionHessian x (1,0) ![(1,0),(0,1)] +
        fderiv ℝ P.solutionHessian x (1,0) ![(0,1),(1,0)]) +
      P.a22 x * fderiv ℝ P.solutionHessian x (1,0) ![(0,1),(0,1)] =
      fderiv ℝ P.source x (1,0) -
        fderiv ℝ P.a11 x (1,0) * P.solutionHessian x ![(1,0),(1,0)] -
        fderiv ℝ P.a12 x (1,0) * (P.solutionHessian x ![(1,0),(0,1)] +
          P.solutionHessian x ![(0,1),(1,0)]) -
        fderiv ℝ P.a22 x (1,0) * P.solutionHessian x ![(0,1),(0,1)] := by
  let H := P.solutionHessian
  let w : CostaGTPlane := (1,0)
  let v : CostaGTPlane := (0,1)
  let line : ℝ → CostaGTPlane := fun t => x+(t,0)
  have hline : HasDerivAt line w 0 := by
    have he := (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
    simpa [line,w] using he.const_add x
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
  have hHline : HasDerivAt (H ∘ line) (fderiv ℝ H x w) 0 := by
    have hh : HasFDerivAt H (fderiv ℝ H x) (line 0) := by rw [hline0]; exact hH.hasFDerivAt
    exact hh.comp_hasDerivAt 0 hline
  have hscalar (a b : CostaGTPlane) : HasDerivAt (fun t => H (line t) ![a,b])
      (fderiv ℝ H x w ![a,b]) 0 := by
    let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ ![a,b]
    simpa [E,Function.comp_def] using E.hasFDerivAt.comp_hasDerivAt 0 hHline
  have hfield (f : CostaGTPlane → ℝ) (hf : DifferentiableAt ℝ f x) :
      HasDerivAt (fun t => f (line t)) (fderiv ℝ f x w) 0 := by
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
  simp only [Pi.add_apply,hline0] at hEquality
  dsimp [H,v,w] at hEquality ⊢
  linarith

/-- On the scaled inner chart the exact Hölder bulk source is the right-hand
side of the tangentially differentiated interior equation. -/
theorem costaGTFlatObliqueProblem_scaled_tangential_interior_equation
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (hC3 : ContDiffOn ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (F : CostaGTPlane → ℝ)
    (hF : ∀ z ∈ interior costaGTQuarterHalfSquare,
      let y := costaGTSpatialDilation (1/4) z
      F z = fderiv ℝ P.source y (1,0) -
        fderiv ℝ P.a11 y (1,0) * P.solutionHessian y ![(1,0),(1,0)] -
        fderiv ℝ P.a12 y (1,0) * (P.solutionHessian y ![(1,0),(0,1)] +
          P.solutionHessian y ![(0,1),(1,0)]) -
        fderiv ℝ P.a22 y (1,0) * P.solutionHessian y ![(0,1),(0,1)])
    (hD : ∀ z ∈ interior costaGTQuarterHalfSquare,
      ∀ f ∈ [P.source,P.a11,P.a12,P.a22],
        DifferentiableAt ℝ f (costaGTSpatialDilation (1/4) z)) :
    ∀ z ∈ interior costaGTQuarterHalfSquare,
      let y := costaGTSpatialDilation (1/4) z
      P.a11 y * fderiv ℝ P.solutionHessian y (1,0) ![(1,0),(1,0)] +
        P.a12 y * (fderiv ℝ P.solutionHessian y (1,0) ![(1,0),(0,1)] +
          fderiv ℝ P.solutionHessian y (1,0) ![(0,1),(1,0)]) +
        P.a22 y * fderiv ℝ P.solutionHessian y (1,0) ![(0,1),(0,1)] = F z := by
  intro z hz y
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hz' : z ∈ costaGTOuterHalfSquareInterior := interior_mono hsub hz
  have hy0 : y ∈ interior costaGTInnerHalfSquare := costaGTQuarterDilation_outerInterior_to_innerInterior hz'
  have hy : y ∈ costaGTOuterHalfSquareInterior :=
    (costaGTInnerHalfSquareInterior_tangential_overlap 0 (by norm_num) hy0).1
  have hzC3 : ContDiffAt ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q)) z :=
    (hC3 z (interior_subset hz)).contDiffAt (mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset)
  have hpoint : (4 : ℝ) • y = z := by
    dsimp [y,costaGTSpatialDilation]
    rw [smul_smul]
    norm_num
  have hcomp : ContDiffAt ℝ 3 (fun q => P.solution
      (costaGTSpatialDilation (1/4) ((4 : ℝ) • q))) y := by
    have hzC3' : ContDiffAt ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q)) ((4:ℝ) • y) := by
      rw [hpoint]
      exact hzC3
    exact hzC3'.comp y ((contDiffAt_id : ContDiffAt ℝ 3 (fun q : CostaGTPlane => q) y).const_smul (4 : ℝ))
  have heq : (fun q : CostaGTPlane => P.solution (costaGTSpatialDilation (1/4) ((4 : ℝ) • q))) = P.solution := by
    funext q
    simp [costaGTSpatialDilation,smul_smul]
  have hC3y : ContDiffAt ℝ 3 P.solution y := by rwa [heq] at hcomp
  have he := costaGTFlatObliqueProblem_tangential_interior_equation K P hb1 hb2 hc y hy hC3y (hD z hz)
  exact he.trans (hF z hz).symm

/-- The same constructed solution satisfies both the differentiated
nonlinear interior equation and its differentiated Robin condition. -/
theorem costaArticle_constructed_C3Holder_differentiatedBoundary_and_bulkEquation
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hp : 0 < α) (hl : α < 1)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (he : costaChallengeEquivariantExtension D)
    (N : CostaNoEquivariantKernel) (I : GilbargTrudinger1983InteriorSchauder)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ δ M ρ₀ : ℝ, 0 < δ ∧ 0 < M ∧ 0 < ρ₀ ∧ ∃ K : CostaGTFlatObliqueControls, K.alpha = α ∧
    ∃ K' : CostaGTFlatObliqueControls, K'.alpha = K.alpha ∧ ∃ B : ℝ≥0,
    ∀ e : CostaSmallParameter (costaUniformSequenceCutoff H),
      e.val < δ → ∀ hr : e.val < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H e.val e.property.1 hr
      letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
      ∃ u : CostaUniformSequenceSource H K.alpha e, costaArticleXSize H K.alpha e u ≤ M*e.val ∧
      (∀ x : costaCarrierRegularSet e.val,
        costaWeightedHoleJacobiContinuousOperator H e.val e.property.1 K.alpha u.val x.val +
          costaRegularCarrierResidual D H e.val e.property.1 K.alpha u.val x = 0) ∧
      (∀ p : costaRegularExteriorSet e.val, SurfaceModel.IsBoundaryPoint p →
        costaChallengeTransportedEquation D
          (fun q : costaRegularExteriorSet e.val => D.position q.val)
          (fun q : costaRegularExteriorSet e.val => D.normal q.val)
          (fun q : costaRegularExteriorSet e.val => costaChallengeWeightedValue H e.val e.property.1 K.alpha u.val q.val)
          (fun q : costaRegularExteriorSet e.val => D.theta q.val) p) ∧
      (let X := costaChallengeWeightedSurface H e.val e.property.1 K.alpha u.val D ∘
        costaRegularExteriorHomeomorph H e.val (hr.trans_le (costaExteriorAtlasRadius_le H))
       Topology.IsClosedEmbedding X ∧ IsCostaSymmetric (range X) ∧
       ContMDiff SurfaceModel 𝓘(ℝ, Space) 3 X ∧
       (∀ p, Function.Injective (mvfderiv SurfaceModel X p)) ∧
       (∀ p, 1 ≤ ‖X p‖) ∧ (∀ p, ‖X p‖ = 1 ↔ SurfaceModel.IsBoundaryPoint p) ∧
       (∀ c ∈ IsManifold.maximalAtlas SurfaceModel ∞ (costaRegularExteriorSet e.val),
         ∀ p ∈ c.source,
           parametricMeanCurvatureTraceNumerator (X ∘ (c.extend SurfaceModel).symm)
             (c.extend SurfaceModel).target (c.extend SurfaceModel p) = 0 ∧
           (SurfaceModel.IsInteriorPoint p →
             ContDiffAt ℝ ∞ (X ∘ (c.extend SurfaceModel).symm) (c.extend SurfaceModel p))) ∧
       ∀ p, SurfaceModel.IsBoundaryPoint p → X p ∈ Set.range (mvfderiv SurfaceModel X p)) ∧
      (∃ Q : ℝ, 0 < Q ∧ ∃ ends : Fin 3 → Set (CostaArticleExteriorDomain e.val),
        let f := fun i : Fin 3 => costaUnscaledEndProfile e.val
          (costaSolvedEndProfileFamily H e.val e.property.1 K.alpha u.val i)
        let μ : Fin 3 → ℝ := ![0,-costaCatenoidLogCoefficient / e.val,costaCatenoidLogCoefficient / e.val]
        (∀ i, IsOpen (ends i)) ∧
        (∀ i j, i ≠ j → Disjoint (ends i) (ends j)) ∧
        (∃ core : Set (CostaArticleExteriorDomain e.val), IsCompact core ∧
          ∀ p, p ∉ core ↔ ∃ i, p ∈ ends i) ∧
        (∀ i, ∃ chart : {x : CostaEndPlane | Q < ‖x‖} ≃ₜ ends i,
          ∀ x, costaChallengeWeightedSurface H e.val e.property.1 K.alpha u.val D (chart x).val =
            costaEndGraphPoint (f i) x.val) ∧
        (∃ ζ B : Fin 3 → ℝ, ∀ i, 0 ≤ B i ∧
          ContDiffOn ℝ ∞ (f i) {x | Q < ‖x‖} ∧
          (∀ x : CostaEndPlane, Q ≤ ‖x‖ →
            |f i x - (μ i * Real.log ‖x‖ + ζ i)| ≤ B i / ‖x‖) ∧
          IsMazetMendesRegularEndGraph (f i) (μ i) (ζ i) ∧ CostaGradientVanishes (f i)) ) ∧
      ∀ p : costaRegularExteriorSet e.val, SurfaceModel.IsBoundaryPoint p →
        ∃ W : CostaActualGTChartAssembly H e.val e.property.1 K.alpha u.val 0 K,
          (⟨p.val,p.property.2⟩ : CostaPhysicalHoleCarrier e.val) =
            costaGTPhysicalArticleCarrierMap e.val W.rho W.delta W.rho_pos W.delta_pos
              W.rho_eq W.delta_small W.gamma 0 W.chart W.level_closed 0 ∧ W.rho = ρ₀ ∧
          ContDiffOn ℝ 3 (fun q => W.problem.solution (costaGTSpatialDilation (1/4) q))
            costaGTQuarterHalfSquare ∧
          (∃ C : ℝ≥0, HolderOnWith C K.alpha
            (iteratedFDerivWithin ℝ 3 (fun q => W.problem.solution (costaGTSpatialDilation (1/4) q))
              costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
          ∃ Q : CostaGTFlatObliqueProblem K', Q.solution = W.problem.solution ∧
            Q.solutionGradient = W.problem.solutionGradient ∧ Q.solutionHessian = W.problem.solutionHessian ∧
            Q.b1 = 0 ∧ Q.b2 = 0 ∧ Q.c = 0 ∧
            (∀ x (hx : x ∈ costaGTOuterHalfSquare),
              let ψ := costaGTPhysicalArticleMap W.gamma 0 e.val W.rho W.chart
              let E := costaGTPhysicalArticleMap_fderivEquiv e.val e.property.1 W.rho W.rho_pos W.rho_le
                W.gamma W.gamma_smooth 0 W.chart W.speed_lower W.acceleration_bound x hx
              let P := costaGTChartSymbolFrame E (fderiv ℝ (costaArticleSectionKernel D)
                (ψ x,e.val * W.problem.solution x))
                (costaGTPhysicalGradientFromJet e.val E (W.problem.solutionGradient x))
              let F := costaGTChartHeightOperator e.val E (iteratedFDeriv ℝ 2 ψ x)
                (costaArticleSectionKernel D) (ψ x,e.val * W.problem.solution x) (W.problem.solutionGradient x)
              Q.a11 x = e.val^2*W.rho^2*inner ℝ P.1 P.1 ∧
              Q.a12 x = e.val^2*W.rho^2*inner ℝ P.1 P.2 ∧
              Q.a22 x = e.val^2*W.rho^2*inner ℝ P.2 P.2 ∧
              Q.source x = -(e.val*W.rho^2)*F 0) ∧
            CostaGTBoundaryVectorFirstOrderControls K' Q B B ∧
            (∀ x ∈ costaGTBoundaryInterval,
              ContDiffAt ℝ ∞ Q.beta1 x ∧ ContDiffAt ℝ ∞ Q.beta2 x ∧
              ContDiffAt ℝ ∞ Q.boundaryDerivative x) ∧
            (∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
              (∀ x ∈ Icc (-(1/128:ℝ)) (1/128), DifferentiableAt ℝ (costaGTTangentialRobinData K' Q) x) ∧
              costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) K'.alpha M L
                (deriv (costaGTTangentialRobinData K' Q))) ∧
            (∃ C : ℝ≥0, ∃ F : CostaGTPlane → ℝ,
              HolderOnWith C K.alpha F costaGTQuarterHalfSquare ∧
              (∀ z ∈ interior costaGTQuarterHalfSquare,
                let y := costaGTSpatialDilation (1/4) z
                F z = fderiv ℝ Q.source y (1,0) -
                  fderiv ℝ Q.a11 y (1,0) * W.problem.solutionHessian y ![(1,0),(1,0)] -
                  fderiv ℝ Q.a12 y (1,0) * (W.problem.solutionHessian y ![(1,0),(0,1)] +
                    W.problem.solutionHessian y ![(0,1),(1,0)]) -
                  fderiv ℝ Q.a22 y (1,0) * W.problem.solutionHessian y ![(0,1),(0,1)]) ∧
              (∀ z ∈ interior costaGTQuarterHalfSquare,
                ∀ f ∈ [Q.source,Q.a11,Q.a12,Q.a22],
                  DifferentiableAt ℝ f (costaGTSpatialDilation (1/4) z)) ∧
              (∀ z ∈ interior costaGTQuarterHalfSquare,
                let y := costaGTSpatialDilation (1/4) z
                Q.a11 y * fderiv ℝ W.problem.solutionHessian y (1,0) ![(1,0),(1,0)] +
                  Q.a12 y * (fderiv ℝ W.problem.solutionHessian y (1,0) ![(1,0),(0,1)] +
                    fderiv ℝ W.problem.solutionHessian y (1,0) ![(0,1),(1,0)]) +
                  Q.a22 y * fderiv ℝ W.problem.solutionHessian y (1,0) ![(0,1),(0,1)] = F z)) ∧
            ∀ x ∈ costaGTBoundaryIntervalInterior,
              (Q.beta1 x * W.problem.solutionHessian (x,0) ![(1,0),(1,0)] +
               Q.beta2 x * W.problem.solutionHessian (x,0) ![(1,0),(0,1)] +
               W.problem.solutionGradient (x,0) (1,0) = costaGTTangentialRobinData K' Q x) ∧
              HasDerivAt (costaGTTangentialRobinData K' Q)
                (deriv Q.boundaryDerivative x -
                  (deriv (deriv Q.beta1) x * W.problem.solutionGradient (x,0) (1,0) +
                    deriv Q.beta1 x * W.problem.solutionHessian (x,0) ![(1,0),(1,0)]) -
                  (deriv (deriv Q.beta2) x * W.problem.solutionGradient (x,0) (0,1) +
                    deriv Q.beta2 x * W.problem.solutionHessian (x,0) ![(1,0),(0,1)])) x := by
  have hglobal0 := costaArticle_constructed_C3Holder_differentiatedRobin_and_bulkHolder H α hp hl D ha he N I O
  obtain ⟨δ,M,ρ₀,hδ,hM,hρ₀,K,hKα,K',hK',B,hglobal⟩ := hglobal0
  refine ⟨δ,M,ρ₀,hδ,hM,hρ₀,K,hKα,K',hK',B,?_⟩
  intro e he' hr
  letI := costaExteriorChartedSpace H e.val e.property.1 hr
  letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
  have hselected := hglobal e he' hr
  obtain ⟨u,hu,heq,hbc,hgeo,hends,hcharts⟩ := hselected
  refine ⟨u,hu,heq,hbc,hgeo,hends,?_⟩
  intro p hp'
  have hchart0 := hcharts p hp'
  obtain ⟨W,hcenter,hrho,hC3,hholder,Q,hsol,hgrad,hhess,hb1,hb2,hc,hmatrix,hcontrols,hregular,hrobinHolder,hbulk,hrobin⟩ := hchart0
  obtain ⟨C,F,hFholder,hF,hD⟩ := hbulk
  have hQC3 : ContDiffOn ℝ 3 (fun q => Q.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare := by
    simpa only [hsol] using hC3
  have hFQ : ∀ z ∈ interior costaGTQuarterHalfSquare,
      let y := costaGTSpatialDilation (1/4) z
      F z = fderiv ℝ Q.source y (1,0) -
        fderiv ℝ Q.a11 y (1,0) * Q.solutionHessian y ![(1,0),(1,0)] -
        fderiv ℝ Q.a12 y (1,0) * (Q.solutionHessian y ![(1,0),(0,1)] +
          Q.solutionHessian y ![(0,1),(1,0)]) -
        fderiv ℝ Q.a22 y (1,0) * Q.solutionHessian y ![(0,1),(0,1)] := by
    intro z hz
    simpa only [hhess] using hF z hz
  have hbulkEquation := costaGTFlatObliqueProblem_scaled_tangential_interior_equation K' Q hb1 hb2 hc hQC3 F hFQ hD
  have heqW : ∀ z ∈ interior costaGTQuarterHalfSquare,
      let y := costaGTSpatialDilation (1/4) z
      Q.a11 y * fderiv ℝ W.problem.solutionHessian y (1,0) ![(1,0),(1,0)] +
        Q.a12 y * (fderiv ℝ W.problem.solutionHessian y (1,0) ![(1,0),(0,1)] +
          fderiv ℝ W.problem.solutionHessian y (1,0) ![(0,1),(1,0)]) +
        Q.a22 y * fderiv ℝ W.problem.solutionHessian y (1,0) ![(0,1),(0,1)] = F z := by
    simpa only [hhess] using hbulkEquation
  exact ⟨W,hcenter,hrho,hC3,hholder,Q,hsol,hgrad,hhess,hb1,hb2,hc,hmatrix,hcontrols,hregular,hrobinHolder,⟨C,F,hFholder,hF,hD,heqW⟩,hrobin⟩

end SteklovLean.Costa
