module

public import SteklovLean.Costa.MeridianDifferentiatedRobin

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Manifold Filter
open scoped NNReal Manifold ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

/-- A locally C¹ scalar on the fixed compact boundary segment has a finite
α-Hölder bound for any exponent at most one. -/
theorem costaGTBoundary_small_smooth_holder
    (α : ℝ≥0) (hα : α ≤ 1) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Icc (-(1/128:ℝ)) (1/128), ContDiffAt ℝ 1 f x) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) α M L f := by
  let S : Set ℝ := Icc (-(1/128:ℝ)) (1/128)
  have hcompact : IsCompact S := isCompact_Icc
  have hcont : ContinuousOn f S := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := hcompact.exists_bound_of_continuousOn hcont
  have hloc : LocallyLipschitzOn S f := by
    intro x hx
    obtain ⟨L,U,hU,hLip⟩ := (hf x hx).exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hLip⟩
  obtain ⟨C,hC⟩ := hloc.exists_lipschitzOnWith_of_compact hcompact
  obtain ⟨C',hC'⟩ := HolderOnWith.exists_holderOnWith_of_le ⟨C,hC.holderOnWith⟩ hα hcompact.isBounded
  refine ⟨max M 0,C',le_max_right _ _,NNReal.coe_nonneg _,?_⟩
  constructor
  · intro x hx
    exact (hM x hx).trans (le_max_left _ _)
  · intro x hx y hy
    exact hC'.dist_le hx hy

/-- Corrected oblique Schauder control and the actual smooth boundary
coefficients give C¹,α control of the differentiated Robin datum. -/
theorem costaGTTangentialRobinData_derivative_holder
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K) (B H : ℝ≥0)
    (hP : CostaGTBoundaryVectorFirstOrderControls K P B H)
    (hbeta : ∀ x ∈ costaGTBoundaryInterval,
      ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x)
    (hdata : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ 2 P.boundaryDerivative x) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ x ∈ Icc (-(1/128:ℝ)) (1/128), DifferentiableAt ℝ (costaGTTangentialRobinData K P) x) ∧
      costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) K.alpha M L
        (deriv (costaGTTangentialRobinData K P)) := by
  let S : Set ℝ := Icc (-(1/128:ℝ)) (1/128)
  have hsub : S ⊆ costaGTBoundaryIntervalInterior := by
    intro x hx
    change x ∈ interior (Icc (-(1/32:ℝ)) (1/32))
    exact mem_interior_iff_mem_nhds.mpr (Icc_mem_nhds (by linarith [hx.1]) (by linarith [hx.2]))
  have hαle : K.alpha ≤ 1 := K.alpha_lt_one.le
  have hb11 : ∀ x ∈ S, ContDiffAt ℝ 1 (deriv P.beta1) x := by
    intro x hx
    exact ((hbeta x (interior_subset (hsub hx))).1.derivWithin (m := 1) (by simp))
  have hb12 : ∀ x ∈ S, ContDiffAt ℝ 1 (deriv (deriv P.beta1)) x := by
    intro x hx
    exact (((hbeta x (interior_subset (hsub hx))).1.derivWithin (m := 2) (by simp)).derivWithin (m := 1) (by norm_num))
  have hb21 : ∀ x ∈ S, ContDiffAt ℝ 1 (deriv P.beta2) x := by
    intro x hx
    exact ((hbeta x (interior_subset (hsub hx))).2.derivWithin (m := 1) (by simp))
  have hb22 : ∀ x ∈ S, ContDiffAt ℝ 1 (deriv (deriv P.beta2)) x := by
    intro x hx
    exact (((hbeta x (interior_subset (hsub hx))).2.derivWithin (m := 2) (by simp)).derivWithin (m := 1) (by norm_num))
  have hd1 : ∀ x ∈ S, ContDiffAt ℝ 1 (deriv P.boundaryDerivative) x := by
    intro x hx
    exact (hdata x (interior_subset (hsub hx))).derivWithin (m := 1) (by norm_num)
  obtain ⟨M11,L11,hM11,hL11,h11⟩ := costaGTBoundary_small_smooth_holder K.alpha hαle _ hb11
  obtain ⟨M12,L12,hM12,hL12,h12⟩ := costaGTBoundary_small_smooth_holder K.alpha hαle _ hb12
  obtain ⟨M21,L21,hM21,hL21,h21⟩ := costaGTBoundary_small_smooth_holder K.alpha hαle _ hb21
  obtain ⟨M22,L22,hM22,hL22,h22⟩ := costaGTBoundary_small_smooth_holder K.alpha hαle _ hb22
  obtain ⟨Md,Ld,hMd,hLd,hd⟩ := costaGTBoundary_small_smooth_holder K.alpha hαle _ hd1
  obtain ⟨N,T,hN,hT,hjets⟩ := costaGTQuarter_boundary_shifted_jet_bounds_schauder_corrected O K P B H hP
  have hg1 : costaGTRealHolderBound S K.alpha N T (fun x => P.solutionGradient (x,0) (1,0)) := by
    simpa only [add_zero] using hjets 0 (by norm_num) (fun x => P.solutionGradient (x+0,0) (1,0)) (by simp)
  have hg2 : costaGTRealHolderBound S K.alpha N T (fun x => P.solutionGradient (x,0) (0,1)) := by
    simpa only [add_zero] using hjets 0 (by norm_num) (fun x => P.solutionGradient (x+0,0) (0,1)) (by simp)
  have hh1 : costaGTRealHolderBound S K.alpha N T (fun x => P.solutionHessian (x,0) ![(1,0),(1,0)]) := by
    simpa only [add_zero] using hjets 0 (by norm_num) (fun x => P.solutionHessian (x+0,0) ![(1,0),(1,0)]) (by simp)
  have hh2 : costaGTRealHolderBound S K.alpha N T (fun x => P.solutionHessian (x,0) ![(1,0),(0,1)]) := by
    simpa only [add_zero] using hjets 0 (by norm_num) (fun x => P.solutionHessian (x+0,0) ![(1,0),(0,1)]) (by simp)
  have ht1 := costaGTRealHolderBound_mul hM12 hN h12 hg1
  have ht2 := costaGTRealHolderBound_mul hM11 hN h11 hh1
  have ht3 := costaGTRealHolderBound_mul hM22 hN h22 hg2
  have ht4 := costaGTRealHolderBound_mul hM21 hN h21 hh2
  have hsum := costaGTRealHolderBound_sub (costaGTRealHolderBound_sub hd
    (costaGTRealHolderBound_add ht1 ht2)) (costaGTRealHolderBound_add ht3 ht4)
  let M := Md + (M12*N + M11*N) + (M22*N + M21*N)
  let L := Ld + ((M12*T+N*L12)+(M11*T+N*L11)) + ((M22*T+N*L22)+(M21*T+N*L21))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hformula (x : ℝ) (hx : x ∈ S) :
      HasDerivAt (costaGTTangentialRobinData K P)
        (deriv P.boundaryDerivative x -
          (deriv (deriv P.beta1) x * P.solutionGradient (x,0) (1,0) +
            deriv P.beta1 x * P.solutionHessian (x,0) ![(1,0),(1,0)]) -
          (deriv (deriv P.beta2) x * P.solutionGradient (x,0) (0,1) +
            deriv P.beta2 x * P.solutionHessian (x,0) ![(1,0),(0,1)])) x :=
    costaGTTangentialRobinData_hasDerivAt K P x (hsub hx)
      ((hb11 x hx).differentiableAt (by norm_num)) ((hb21 x hx).differentiableAt (by norm_num))
      ((hdata x (interior_subset (hsub hx))).differentiableAt (by norm_num))
  refine ⟨M,L,hM,hL,fun x hx => (hformula x hx).differentiableAt,?_⟩
  constructor
  · intro x hx
    rw [(hformula x hx).deriv]
    exact hsum.1 x hx
  · intro x hx y hy
    rw [(hformula x hx).deriv,(hformula y hy).deriv]
    exact hsum.2 x hx y hy

/-- The differentiated Robin datum of the actual constructed surface is
C¹,α on the inner boundary segment at every boundary chart. -/
theorem costaArticle_constructed_C3Holder_differentiatedRobin_C1Holder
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
  have hglobal0 := costaArticle_constructed_C3Holder_with_differentiatedRobin H α hp hl D ha he N I O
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
  obtain ⟨W,hcenter,hrho,hC3,hholder,Q,hsol,hgrad,hhess,hb1,hb2,hc,hmatrix,hcontrols,hregular,hrobin⟩ := hchart0
  have hQholder := costaGTTangentialRobinData_derivative_holder O K' Q B B hcontrols
    (fun x hx => ⟨(hregular x hx).1,(hregular x hx).2.1⟩)
    (fun x hx => ((hregular x hx).2.2).of_le (by simp))
  exact ⟨W,hcenter,hrho,hC3,hholder,Q,hsol,hgrad,hhess,hb1,hb2,hc,hmatrix,hcontrols,hregular,hQholder,hrobin⟩

end SteklovLean.Costa
