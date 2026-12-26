module

public import SteklovLean.Costa.MeridianOuterHolderDilationAllOrders
public import SteklovLean.Costa.MeridianTangentialC2Holder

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

/-- The quarter dilation maps the standard closed half-square bijectively
onto the quarter half-square, including its boundary. -/
theorem costaGTQuarterDilation_preimage_quarter :
    costaGTSpatialDilation (1/4) ⁻¹' costaGTQuarterHalfSquare = costaGTOuterHalfSquare := by
  ext z
  change ((1/4:ℝ)*z.1 ∈ Icc (-(1/128:ℝ)) (1/128) ∧
    (1/4:ℝ)*z.2 ∈ Icc (-(1/128:ℝ)) 0) ↔
    (z.1 ∈ Icc (-(1/32:ℝ)) (1/32) ∧ z.2 ∈ Icc (-(1/32:ℝ)) 0)
  constructor <;> intro h <;> rcases h with ⟨⟨h1,h2⟩,h3,h4⟩ <;>
    constructor <;> constructor <;> linarith

/-- The tangential derivative, pulled back to the standard Schauder square,
retains genuine closed-domain C² jets and a Hölder Hessian. -/
theorem costaGTQuarter_rescaled_C2Holder_jets
    (α C : ℝ≥0) (v : CostaGTPlane → ℝ)
    (hv : ContDiffOn ℝ 2 v costaGTQuarterHalfSquare)
    (hH : HolderOnWith C α (iteratedFDerivWithin ℝ 2 v costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare) :
    let V := fun z => v (costaGTSpatialDilation (1/4) z)
    ∃ J : CostaGTClosedOneSidedJets V, ∃ A : ℝ≥0,
      HolderOnWith A α J.hessian costaGTOuterHalfSquare ∧
      (∀ z ∈ costaGTOuterHalfSquare,
        J.hessian z = (1/16:ℝ) • iteratedFDerivWithin ℝ 2 v costaGTQuarterHalfSquare
          (costaGTSpatialDilation (1/4) z)) := by
  intro V
  let d := costaGTSpatialDilation (1/4)
  let L : CostaGTPlane →L[ℝ] CostaGTPlane := (1/4:ℝ) • ContinuousLinearMap.id ℝ CostaGTPlane
  have hd : d = L := by funext z; simp [d,L,costaGTSpatialDilation]
  have hpre : L ⁻¹' costaGTQuarterHalfSquare = costaGTOuterHalfSquare := by
    rw [← hd]
    exact costaGTQuarterDilation_preimage_quarter
  have hpreuniq : UniqueDiffOn ℝ (L ⁻¹' costaGTQuarterHalfSquare) := by
    rw [hpre]
    exact costaGTOuterHalfSquare_uniqueDiffOn
  have hV : ContDiffOn ℝ 2 V costaGTOuterHalfSquare := by
    have hh := hv.comp_continuousLinearMap L
    rw [hpre] at hh
    change ContDiffOn ℝ 2 (v ∘ d) costaGTOuterHalfSquare
    rw [hd]
    exact hh
  let J := costaGTClosedOneSidedJets_of_contDiffOn V hV
  have hmap : MapsTo d costaGTOuterHalfSquare costaGTQuarterHalfSquare :=
    costaGTQuarterDilation_outer_to_quarter
  have heq (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) :
      J.hessian z = (1/16:ℝ) • iteratedFDerivWithin ℝ 2 v costaGTQuarterHalfSquare (d z) := by
    change iteratedFDerivWithin ℝ 2 V costaGTOuterHalfSquare z = _
    have hh := L.iteratedFDerivWithin_comp_right hv costaGTQuarter_uniqueDiffOn hpreuniq
      (x := z) (i := 2) (by simpa only [← hd] using hmap hz) (by norm_num)
    rw [hpre] at hh
    change iteratedFDerivWithin ℝ 2 (v ∘ L) costaGTOuterHalfSquare z = _ at hh
    have hVL : V = v ∘ L := by
      funext z
      change v (d z) = v (L z)
      rw [hd]
    rw [hVL,hh]
    rw [hd]
    apply ContinuousMultilinearMap.ext
    intro m
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,smul_apply]
    have hm : (fun i : Fin 2 => L (m i)) = fun i => (1/4:ℝ) • m i := by
      funext i
      simp [L]
    rw [hm,ContinuousMultilinearMap.map_smul_univ]
    norm_num
  obtain ⟨_,A,hscaled⟩ := costaGTOuter_dilation_CnHolder 2 α C v hv hH
  refine ⟨J,A,?_,heq⟩
  change HolderOnWith A α (iteratedFDerivWithin ℝ 2 V costaGTOuterHalfSquare) costaGTOuterHalfSquare
  exact hscaled

/-- The rescaled tangential derivative carries every finite Hölder jet
inherited from the next jet of the original height. -/
theorem costaGTOuter_tangentialDerivative_CnHolder
    (n : ℕ) (α C : ℝ≥0) (f : CostaGTPlane → ℝ)
    (hf : ContDiffOn ℝ (n+1) f costaGTQuarterHalfSquare)
    (hH : HolderOnWith C α (iteratedFDerivWithin ℝ (n+1) f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare) :
    let v := fun z => fderivWithin ℝ f costaGTQuarterHalfSquare z (1,0)
    let V := fun z => v (costaGTSpatialDilation (1/4) z)
    ContDiffOn ℝ n V costaGTOuterHalfSquare ∧
    ∃ A : ℝ≥0, HolderOnWith A α (iteratedFDerivWithin ℝ n V costaGTOuterHalfSquare)
      costaGTOuterHalfSquare := by
  obtain ⟨hv,_,A,hvH⟩ := costaGTQuarter_tangentialDerivative_CnHolder n α C f hf hH
  exact costaGTOuter_dilation_CnHolder n α A _ hv hvH

/-- The general outer tangential jet builds the genuine closed jets used by
 the twice-scaled problem, preserving the exact Hessian reading. -/
theorem costaGTOuter_tangentialDerivative_C2Holder_jets_from_height
    (α C : ℝ≥0) (f : CostaGTPlane → ℝ)
    (hf : ContDiffOn ℝ 3 f costaGTQuarterHalfSquare)
    (hH : HolderOnWith C α (iteratedFDerivWithin ℝ 3 f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare) :
    let v := fun z => fderivWithin ℝ f costaGTQuarterHalfSquare z (1,0)
    let V := fun z => v (costaGTSpatialDilation (1/4) z)
    ∃ J : CostaGTClosedOneSidedJets V, ∃ A : ℝ≥0,
      HolderOnWith A α J.hessian costaGTOuterHalfSquare ∧
      (∀ z ∈ costaGTOuterHalfSquare,
        J.hessian z = (1/16:ℝ) • iteratedFDerivWithin ℝ 2 v costaGTQuarterHalfSquare
          (costaGTSpatialDilation (1/4) z)) := by
  intro v V
  obtain ⟨hv,_,CV,hvH⟩ := costaGTQuarter_tangentialDerivative_CnHolder 2 α C f hf hH
  obtain ⟨J,_,_,hscale⟩ := costaGTQuarter_rescaled_C2Holder_jets α CV v hv hvH
  obtain ⟨hreg,A,hholder⟩ := costaGTOuter_tangentialDerivative_CnHolder 2 α C f hf hH
  let J' := costaGTClosedOneSidedJets_of_contDiffOn V hreg
  have heq : Set.EqOn J'.hessian J.hessian costaGTOuterHalfSquare := by
    have hinter : Set.EqOn J'.hessian J.hessian costaGTOuterHalfSquareInterior := by
      intro z hz
      rw [J'.hessian_eq_iteratedFDeriv z hz,J.hessian_eq_iteratedFDeriv z hz]
    exact hinter.of_subset_closure J'.hessian_continuous J.hessian_continuous interior_subset
      (by rw [costaGTOuterHalfSquareInterior_closure])
  refine ⟨J',A,?_,?_⟩
  · change HolderOnWith A α (iteratedFDerivWithin ℝ 2 V costaGTOuterHalfSquare) costaGTOuterHalfSquare
    exact hholder
  · intro z hz
    rw [heq hz]
    exact hscale z hz

/-- The actual tangential derivative has standard-square C²,α jets in
every selected boundary chart of the same constructed surface. -/
theorem costaArticle_constructed_tangentialDerivative_rescaledJets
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
  have hglobal0 := costaArticle_constructed_tangentialDerivative_C2Holder H α hp hl D ha he N I O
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
  obtain ⟨W,hcenter,hrho,hC3,hholder,hVdata,Q,hsol,hgrad,hhess,hb1,hb2,hc,hmatrix,hcontrols,hregular,hrobinHolder,hbulk,hrobin⟩ := hchart0
  obtain ⟨hV,hread,⟨A,hVH⟩⟩ := hVdata
  obtain ⟨C3,hthird⟩ := hholder
  have hscaled := costaGTOuter_tangentialDerivative_C2Holder_jets_from_height K.alpha C3
    (fun q => W.problem.solution (costaGTSpatialDilation (1/4) q)) hC3 hthird
  exact ⟨W,hcenter,hrho,hC3,⟨C3,hthird⟩,⟨hV,hread,⟨A,hVH⟩,hscaled⟩,Q,hsol,hgrad,hhess,hb1,hb2,hc,hmatrix,hcontrols,hregular,hrobinHolder,hbulk,hrobin⟩

end SteklovLean.Costa
