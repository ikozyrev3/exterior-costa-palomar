module

public import SteklovLean.Costa.MeridianRepeatTangentialTraceActual
public import SteklovLean.Costa.MeridianTangentialAssembledSchauder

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

/-- The assembled differentiated problem has a Hölder pure normal Hessian derivative on the closed quarter chart. -/
theorem costaArticle_constructed_repeatedPureNormal_hessianTrace
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hp : 0 < α) (hl : α < 1)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (he : costaChallengeEquivariantExtension D)
    (N : CostaNoEquivariantKernel) (I : GilbargTrudinger1983InteriorSchauder)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ δ M ρ₀ : ℝ, 0 < δ ∧ 0 < M ∧ 0 < ρ₀ ∧ ∃ K : CostaGTFlatObliqueControls, K.alpha = α ∧
    ∃ K' : CostaGTFlatObliqueControls, K'.alpha = K.alpha ∧ ∃ B CS : ℝ≥0, 0 < CS ∧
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
          (let G := fun q => W.problem.solutionGradient (costaGTSpatialDilation (1/4) q)
           ContDiffOn ℝ 2 G costaGTQuarterHalfSquare ∧
           ∃ A : ℝ≥0, HolderOnWith A K.alpha
             (iteratedFDerivWithin ℝ 2 G costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
          (let f := fun q => W.problem.solution (costaGTSpatialDilation (1/4) q)
           let v := fun z => fderivWithin ℝ f costaGTQuarterHalfSquare z (1,0)
           ContDiffOn ℝ 2 v costaGTQuarterHalfSquare ∧
           (∀ z ∈ costaGTQuarterHalfSquare,
             v z = (1/4:ℝ) * W.problem.solutionGradient (costaGTSpatialDilation (1/4) z) (1,0)) ∧
           (∃ A : ℝ≥0, HolderOnWith A K.alpha (iteratedFDerivWithin ℝ 2 v costaGTQuarterHalfSquare)
             costaGTQuarterHalfSquare) ∧
           (∃ J : CostaGTClosedOneSidedJets (fun z => v (costaGTSpatialDilation (1/4) z)),
             ∃ A : ℝ≥0, HolderOnWith A K.alpha J.hessian costaGTOuterHalfSquare ∧
               ∀ z ∈ costaGTOuterHalfSquare,
                 J.hessian z = (1/16:ℝ) • iteratedFDerivWithin ℝ 2 v costaGTQuarterHalfSquare
                   (costaGTSpatialDilation (1/4) z))) ∧
          ∃ Q : CostaGTFlatObliqueProblem K', Q.solution = W.problem.solution ∧
            Q.solutionGradient = W.problem.solutionGradient ∧ Q.solutionHessian = W.problem.solutionHessian ∧
            Q.b1 = 0 ∧ Q.b2 = 0 ∧ Q.c = 0 ∧
            (let J := fun q => (Q.solution (costaGTSpatialDilation (1/4) q),
              Q.solutionGradient (costaGTSpatialDilation (1/4) q))
             ContDiffOn ℝ 2 J costaGTQuarterHalfSquare ∧
             ∃ A : ℝ≥0, HolderOnWith A K'.alpha
               (iteratedFDerivWithin ℝ 2 J costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
            (let ψ := costaGTPhysicalArticleMap W.gamma 0 e.val W.rho W.chart
             let J := fun q => (ψ (costaGTSpatialDilation (1/4) q),
               (Q.solution (costaGTSpatialDilation (1/4) q), Q.solutionGradient (costaGTSpatialDilation (1/4) q)))
             ContDiffOn ℝ 2 J costaGTQuarterHalfSquare ∧
             ∃ A : ℝ≥0, HolderOnWith A K'.alpha
               (iteratedFDerivWithin ℝ 2 J costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
            (let A := fun q => (Q.a11 (costaGTSpatialDilation (1/4) q),
              Q.a12 (costaGTSpatialDilation (1/4) q), Q.a22 (costaGTSpatialDilation (1/4) q))
             ContDiffOn ℝ 2 A costaGTQuarterHalfSquare ∧
             ∃ CA : ℝ≥0, HolderOnWith CA K'.alpha
               (iteratedFDerivWithin ℝ 2 A costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
            (let F := fun q => Q.source (costaGTSpatialDilation (1/4) q)
             ContDiffOn ℝ 2 F costaGTQuarterHalfSquare ∧
             ∃ CF : ℝ≥0, HolderOnWith CF K'.alpha
               (iteratedFDerivWithin ℝ 2 F costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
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
            (∀ x ∈ costaGTBoundaryIntervalInterior,
              (Q.beta1 x * W.problem.solutionHessian (x,0) ![(1,0),(1,0)] +
               Q.beta2 x * W.problem.solutionHessian (x,0) ![(1,0),(0,1)] +
               W.problem.solutionGradient (x,0) (1,0) = costaGTTangentialRobinData K' Q x) ∧
              HasDerivAt (costaGTTangentialRobinData K' Q)
                (deriv Q.boundaryDerivative x -
                  (deriv (deriv Q.beta1) x * W.problem.solutionGradient (x,0) (1,0) +
                    deriv Q.beta1 x * W.problem.solutionHessian (x,0) ![(1,0),(1,0)]) -
                  (deriv (deriv Q.beta2) x * W.problem.solutionGradient (x,0) (0,1) +
                    deriv Q.beta2 x * W.problem.solutionHessian (x,0) ![(1,0),(0,1)])) x) ∧
            (let f := fun q => W.problem.solution (costaGTSpatialDilation (1/4) q)
          let v := fun z => fderivWithin ℝ f costaGTQuarterHalfSquare z (1,0)
          ∃ J : CostaGTClosedOneSidedJets (fun z => v (costaGTSpatialDilation (1/4) z)), ∃ A : ℝ≥0,
            HolderOnWith A K.alpha J.hessian costaGTOuterHalfSquare ∧
            (∀ z ∈ costaGTOuterHalfSquare,
              J.hessian z = (1/16:ℝ) • iteratedFDerivWithin ℝ 2 v costaGTQuarterHalfSquare
                (costaGTSpatialDilation (1/4) z)) ∧
            ∃ C : ℝ≥0, ∃ F : CostaGTPlane → ℝ,
              HolderOnWith C K.alpha F costaGTQuarterHalfSquare ∧
              (ContDiffOn ℝ 1 F costaGTQuarterHalfSquare ∧
                ∃ C₁ : ℝ≥0, HolderOnWith C₁ K'.alpha
                  (fderivWithin ℝ F costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
              (∃ C' : ℝ≥0, HolderOnWith C' K.alpha
                (fun z => (1/1024:ℝ) * F (costaGTSpatialDilation (1/4) z)) costaGTOuterHalfSquare) ∧
              (∀ z ∈ interior costaGTQuarterHalfSquare,
                let y := costaGTSpatialDilation (1/4) z
                F z = fderiv ℝ Q.source y (1,0) -
                  fderiv ℝ Q.a11 y (1,0) * W.problem.solutionHessian y ![(1,0),(1,0)] -
                  fderiv ℝ Q.a12 y (1,0) * (W.problem.solutionHessian y ![(1,0),(0,1)] +
                    W.problem.solutionHessian y ![(0,1),(1,0)]) -
                  fderiv ℝ Q.a22 y (1,0) * W.problem.solutionHessian y ![(0,1),(0,1)]) ∧
              (∀ z ∈ costaGTOuterHalfSquareInterior,
                let y := costaGTSpatialDilation (1/4) (costaGTSpatialDilation (1/4) z)
                Q.a11 y * J.hessian z ![(1,0),(1,0)] +
                  Q.a12 y * (J.hessian z ![(1,0),(0,1)] + J.hessian z ![(0,1),(1,0)]) +
                  Q.a22 y * J.hessian z ![(0,1),(0,1)] =
                    (1/1024:ℝ) * F (costaGTSpatialDilation (1/4) z)) ∧
            (∃ A' M' L' : ℝ, 0 ≤ A' ∧ 0 ≤ M' ∧ 0 ≤ L' ∧
              (∀ x ∈ costaGTBoundaryInterval,
                ‖(1/4:ℝ) * costaGTTangentialRobinData K' Q ((1/16:ℝ)*x)‖ ≤ A' ∧
                HasDerivAt (fun t => (1/4:ℝ) * costaGTTangentialRobinData K' Q ((1/16:ℝ)*t))
                  ((1/64:ℝ) * deriv (costaGTTangentialRobinData K' Q) ((1/16:ℝ)*x)) x) ∧
              costaGTRealHolderBound costaGTBoundaryInterval K'.alpha M' L'
                (fun x => (1/64:ℝ) * deriv (costaGTTangentialRobinData K' Q) ((1/16:ℝ)*x))) ∧
            (∀ x ∈ costaGTBoundaryInterval,
              costaGTScaledBeta1 (1/4) (costaGTScaledBeta1 (1/4) Q.beta1) x * J.gradient (x,0) (1,0) +
              costaGTScaledBeta2 (1/4) (costaGTScaledBeta2 (1/4) Q.beta2) x * J.gradient (x,0) (0,1) +
              v (costaGTSpatialDilation (1/4) (x,0)) =
                (1/4:ℝ) * costaGTTangentialRobinData K' Q ((1/16:ℝ)*x)) ∧
            ∃ R : CostaGTFlatObliqueProblem (costaGTQuarterControls (costaGTQuarterControls K')),
              R.a11 = costaGTScaledA11 (1/4) (costaGTScaledA11 (1/4) Q.a11) ∧
              R.a12 = costaGTScaledA12 (1/4) (costaGTScaledA12 (1/4) Q.a12) ∧
              R.a22 = costaGTScaledA22 (1/4) (costaGTScaledA22 (1/4) Q.a22) ∧
              (let A := fun z => (R.a11 z,R.a12 z,R.a22 z);
                ContDiffOn ℝ 1 A costaGTOuterHalfSquare ∧
                ∃ CA : ℝ≥0, HolderOnWith CA K'.alpha
                  (fderivWithin ℝ A costaGTOuterHalfSquare) costaGTOuterHalfSquare) ∧
              R.b1 = 0 ∧ R.b2 = 0 ∧ R.c = 0 ∧
              R.beta1 = costaGTScaledBeta1 (1/4) (costaGTScaledBeta1 (1/4) Q.beta1) ∧
              R.beta2 = costaGTScaledBeta2 (1/4) (costaGTScaledBeta2 (1/4) Q.beta2) ∧
              R.solution = (fun z => v (costaGTSpatialDilation (1/4) z)) ∧
              R.solutionGradient = J.gradient ∧ R.solutionHessian = J.hessian ∧
              R.source = (fun z => (1/1024:ℝ)*F (costaGTSpatialDilation (1/4) z)) ∧
              (ContDiffOn ℝ 1 R.source costaGTOuterHalfSquare ∧
                (∀ z ∈ costaGTOuterHalfSquare, fderivWithin ℝ R.source costaGTOuterHalfSquare z =
                  (1/4096:ℝ) • fderivWithin ℝ F costaGTQuarterHalfSquare (costaGTSpatialDilation (1/4) z)) ∧
                ∃ C₂ : ℝ≥0, HolderOnWith C₂ K'.alpha
                  (fderivWithin ℝ R.source costaGTOuterHalfSquare) costaGTOuterHalfSquare) ∧
              R.boundaryData = (fun x => (1/4:ℝ)*costaGTTangentialRobinData K' Q ((1/16:ℝ)*x)) ∧
              R.boundaryDerivative = (fun x => (1/64:ℝ)*deriv (costaGTTangentialRobinData K' Q) ((1/16:ℝ)*x)) ∧
              (∃ M₄ L₄ : ℝ, 0 ≤ M₄ ∧ 0 ≤ L₄ ∧
                (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ R.boundaryDerivative x) ∧
                costaGTRealHolderBound (Ioo (-(1/32:ℝ)) (1/32)) K'.alpha M₄ L₄
                  (deriv R.boundaryDerivative)) ∧
              CostaGTRepeatTangentialControls (costaGTQuarterControls (costaGTQuarterControls K')) R ∧
              CostaGTBoundaryVectorFirstOrderControls
                (costaGTQuarterControls (costaGTQuarterControls K')) R B B ∧
              (∃ A₄ : ℝ≥0, ∃ T₄ : CostaGTPlane → (CostaGTPlane [×2]→L[ℝ] ℝ),
                HolderOnWith A₄ K'.alpha T₄ costaGTQuarterHalfSquare ∧
                ∀ z ∈ costaGTQuarterHalfSquare,
                  HasDerivAt (fun t : ℝ => R.solutionHessian
                    (costaGTSpatialDilation (1/4) z + (t,0))) (T₄ z) 0) ∧
              (∃ C₄ : ℝ≥0, ∃ N₄ : CostaGTPlane → ℝ,
                HolderOnWith C₄ K'.alpha N₄ costaGTQuarterHalfSquare ∧
                ∀ z ∈ interior costaGTQuarterHalfSquare,
                  fderiv ℝ R.solutionHessian (costaGTSpatialDilation (1/4) z) (0,1) ![(0,1),(0,1)] = N₄ z) ∧
              (let f₄ := fun q => R.solution (costaGTSpatialDilation (1/4) q)
               ContDiffOn ℝ 3 f₄ costaGTQuarterHalfSquare ∧
               ∃ C₅ : ℝ≥0, HolderOnWith C₅ K'.alpha
                 (iteratedFDerivWithin ℝ 3 f₄ costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
              costaGTFlatObliqueConclusion (costaGTQuarterControls (costaGTQuarterControls K')) R CS ∧
              (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ R.beta1 x ∧ ContDiffAt ℝ ∞ R.beta2 x) ∧
              (∀ b ∈ [R.beta1,R.beta2], ∃ M₁ L₁ M₂ L₂ : ℝ,
                0 ≤ M₁ ∧ 0 ≤ L₁ ∧ 0 ≤ M₂ ∧ 0 ≤ L₂ ∧
                costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) K'.alpha M₁ L₁ (deriv b) ∧
                costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) K'.alpha M₂ L₂ (deriv (deriv b))) ∧
              (∃ M₃ L₃ : ℝ, 0 ≤ M₃ ∧ 0 ≤ L₃ ∧
                (∀ x ∈ Icc (-(1/128:ℝ)) (1/128), DifferentiableAt ℝ R.boundaryDerivative x) ∧
                costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) K'.alpha M₃ L₃
                  (deriv R.boundaryDerivative))) := by
  have hglobal0 := costaArticle_constructed_repeatedTangential_hessianTrace H α hp hl D ha he N I O
  obtain ⟨δ,M,ρ₀,hδ,hM,hρ₀,K,hKα,K',hK',B,CS,hCS,hglobal⟩ := hglobal0
  have hinterior0 := costaMeridian_actual_rescaledTangential_smoothInterior D ha H O K
  obtain ⟨η,hη,ε₀,hε₀,hinterior⟩ := hinterior0
  let d0 := min δ (min ε₀ (η/(M+1)))
  have hd0 : 0 < d0 := by dsimp [d0]; positivity
  refine ⟨d0,M,ρ₀,hd0,hM,hρ₀,K,hKα,K',hK',B,CS,hCS,?_⟩
  intro e he' hr'
  letI := costaExteriorChartedSpace H e.val e.property.1 hr'
  letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr'
  have hbounds : e.val < δ ∧ e.val < ε₀ ∧ e.val < η/(M+1) := by
    simpa [d0,lt_min_iff] using he'
  have hselected := hglobal e hbounds.1 hr'
  obtain ⟨u,hu,heq,hbc,hgeo,hends,hcharts⟩ := hselected
  have hnorm : ‖u.val‖ ≤ M*e.val :=
    ((costaPhysicalHoleWeightedArticleSize_comparison H e.val e.property.1 K.alpha u.val).1).trans hu
  have hsmall : ‖u.val‖ < η := by
    have hmul : e.val * (M+1) < η := (lt_div_iff₀ (by positivity)).mp hbounds.2.2
    nlinarith [e.property.1]
  refine ⟨u,hu,heq,hbc,hgeo,hends,?_⟩
  intro p hp'
  have hchart0 := hcharts p hp'
  obtain ⟨W,hcenter,hrho,hC3,hholder,hgradient,hVdata,Q,hsol,hgrad,hhess,hb1,hb2,hc,
    hjoint,hphysical,hprincipal,hsourceJet,hmatrix,hcontrols,hbeta,hrobin,hbulk,hboundary,hfinal⟩ := hchart0
  obtain ⟨hv,hread,hvH,hvjets⟩ := hVdata
  obtain ⟨J,A,hJ,hJform,C,F,hF,hF1,hFscaled,hFeq,hbulkScaled,hbdata,hrobinScaled,
    R,hr11,hr12,hr22,hrprincipal,hrb1,hrb2,hrc,hrβ1,hrβ2,hrsolution,hrgradient,hrhessian,
    hrsource,hrsourceC1,hrdata,hrbd,houter,hrepeat,hrcontrols,htrace,hrrest⟩ := hfinal
  let v := fun z => fderivWithin ℝ (fun q => W.problem.solution (costaGTSpatialDilation (1/4) q))
    costaGTQuarterHalfSquare z (1,0)
  have hsmooth := hinterior e.val e.property.1 hbounds.2.1 u.val hsmall heq 0 W v hread
    (costaGTQuarterControls (costaGTQuarterControls K')) R hrsolution
  obtain ⟨hRsource,hRder,Cs,hRsourceH⟩ := hrsourceC1
  obtain ⟨hRa,CA,hRaH⟩ := hrprincipal
  obtain ⟨CT,T,hTH,hTder⟩ := htrace
  have hRC3 : ∀ z ∈ interior costaGTQuarterHalfSquare,
      ContDiffAt ℝ 3 R.solution (costaGTSpatialDilation (1/4) z) := by
    intro z hz
    exact (hsmooth z hz).of_le (by simp)
  have hpure := costaGTQuarter_pureNormal_holder_of_C1Jets O
    (costaGTQuarterControls (costaGTQuarterControls K')) R B B hrcontrols hrb1 hrb2 hrc Cs CA CT T
    hTH hTder hRsource hRsourceH hRa hRaH hRC3
  obtain ⟨CN,N22,hN22,hNp⟩ := hpure
  obtain ⟨C3,hthird⟩ := hholder
  have hfQ : ContDiffOn ℝ 3 (fun q => Q.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare := by
    simpa only [hsol] using hC3
  have hthirdQ : HolderOnWith C3 K'.alpha
      (iteratedFDerivWithin ℝ 3 (fun q => Q.solution (costaGTSpatialDilation (1/4) q))
        costaGTQuarterHalfSquare) costaGTQuarterHalfSquare := by
    simpa only [hsol,hK'] using hthird
  have hβQ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ Q.beta1 x ∧ ContDiffAt ℝ ∞ Q.beta2 x :=
    fun x hx => ⟨(hbeta x hx).1,(hbeta x hx).2.1⟩
  have hdQ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ Q.boundaryDerivative x :=
    fun x hx => (hbeta x hx).2.2
  have hVinterior : let d := costaGTSpatialDilation (1/4)
      let v := fun z => fderivWithin ℝ (fun q => Q.solution (d q)) costaGTQuarterHalfSquare z (1,0)
      ∀ z ∈ interior costaGTQuarterHalfSquare, ContDiffAt ℝ ∞ (fun q => v (d q)) (d z) := by
    intro d v z hz
    have hh := hsmooth z hz
    rw [hrsolution] at hh
    simpa only [v,hsol] using hh
  have hR3a := costaGTTwiceQuarter_assembledTangential_C3Holder_of_bundledJets O K' Q hb1 hb2 hc
    B B hcontrols hβQ hdQ C3 hfQ hthirdQ hprincipal hsourceJet hVinterior
  have hR3 : let f := fun q => R.solution (costaGTSpatialDilation (1/4) q)
      ContDiffOn ℝ 3 f costaGTQuarterHalfSquare ∧
      ∃ C : ℝ≥0, HolderOnWith C K'.alpha (iteratedFDerivWithin ℝ 3 f costaGTQuarterHalfSquare)
        costaGTQuarterHalfSquare := by
    simpa only [hrsolution,hsol] using hR3a
  exact ⟨W,hcenter,hrho,hC3,⟨C3,hthird⟩,hgradient,⟨hv,hread,hvH,hvjets⟩,Q,hsol,hgrad,hhess,hb1,hb2,hc,
    hjoint,hphysical,hprincipal,hsourceJet,hmatrix,hcontrols,hbeta,hrobin,hbulk,hboundary,
    J,A,hJ,hJform,C,F,hF,hF1,hFscaled,hFeq,hbulkScaled,hbdata,hrobinScaled,
    R,hr11,hr12,hr22,⟨hRa,CA,hRaH⟩,hrb1,hrb2,hrc,hrβ1,hrβ2,hrsolution,hrgradient,hrhessian,
    hrsource,⟨hRsource,hRder,Cs,hRsourceH⟩,hrdata,hrbd,houter,hrepeat,hrcontrols,
    ⟨CT,T,hTH,hTder⟩,⟨CN,N22,hN22,hNp⟩,hR3,hrrest⟩

end SteklovLean.Costa
