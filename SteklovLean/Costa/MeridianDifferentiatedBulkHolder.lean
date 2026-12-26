module

public import SteklovLean.Costa.MeridianDifferentiatedRobinHolder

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

/-- Inputs to the true differentiated non-divergence source: first
coefficient derivatives and the original one-sided Hessian. -/
abbrev CostaGTTangentialBulkInputs := (ℝ × ℝ × ℝ × ℝ) × (CostaGTPlane [×2]→L[ℝ] ℝ)

def costaGTTangentialBulkFromJets (p : CostaGTTangentialBulkInputs) : ℝ :=
  p.1.1 - p.1.2.1 * p.2 ![(1,0),(1,0)] -
    p.1.2.2.1 * (p.2 ![(1,0),(0,1)] + p.2 ![(0,1),(1,0)]) -
    p.1.2.2.2 * p.2 ![(0,1),(0,1)]

/-- The differentiated source is a smooth algebraic function of its jets. -/
theorem costaGTTangentialBulkFromJets_contDiff : ContDiff ℝ ∞ costaGTTangentialBulkFromJets := by
  have h1 : ContDiff ℝ ∞ (fun p : CostaGTTangentialBulkInputs => p.1.1) := contDiff_fst.fst
  have h2 : ContDiff ℝ ∞ (fun p : CostaGTTangentialBulkInputs => p.1.2.1) := contDiff_fst.snd.fst
  have h3 : ContDiff ℝ ∞ (fun p : CostaGTTangentialBulkInputs => p.1.2.2.1) := contDiff_fst.snd.snd.fst
  have h4 : ContDiff ℝ ∞ (fun p : CostaGTTangentialBulkInputs => p.1.2.2.2) := contDiff_fst.snd.snd.snd
  have hH : ContDiff ℝ ∞ (fun p : CostaGTTangentialBulkInputs => p.2) := contDiff_snd
  have hval (a b : CostaGTPlane) : ContDiff ℝ ∞ (fun p : CostaGTTangentialBulkInputs => p.2 ![a,b]) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ ![a,b]).contDiff.comp hH
  exact ((h1.sub (h2.mul (hval (1,0) (1,0)))).sub
    (h3.mul ((hval (1,0) (0,1)).add (hval (0,1) (1,0))))).sub
      (h4.mul (hval (0,1) (0,1)))

/-- Hölder coefficient-derivative jets and the actual Schauder Hessian
produce the Hölder bulk source for the tangentially differentiated equation. -/
theorem costaGTTangentialBulkFromJets_holder
    (α : ℝ≥0) (hα : 0 < α) (K : CostaGTFlatObliqueControls)
    (Q : CostaGTFlatObliqueProblem K) (hαq : K.alpha = α)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (Bβ Hβ : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K Q Bβ Hβ)
    (Ds D11 D12 D22 : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ)
    (Cs C11 C12 C22 : ℝ≥0)
    (hDs : HolderOnWith Cs α Ds costaGTInnerHalfSquare)
    (hD11 : HolderOnWith C11 α D11 costaGTInnerHalfSquare)
    (hD12 : HolderOnWith C12 α D12 costaGTInnerHalfSquare)
    (hD22 : HolderOnWith C22 α D22 costaGTInnerHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    let J : CostaGTPlane → CostaGTTangentialBulkInputs := fun z =>
      ((Ds (d z) (1,0),D11 (d z) (1,0),D12 (d z) (1,0),D22 (d z) (1,0)),
        Q.solutionHessian (d z))
    ∃ C : ℝ≥0, HolderOnWith C α (costaGTTangentialBulkFromJets ∘ J) costaGTQuarterHalfSquare := by
  intro d J
  let E : (CostaGTPlane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1,0)
  have hEv : LipschitzOnWith ‖E‖₊ E Set.univ := E.lipschitzWith.lipschitzOnWith
  have hread (F : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ) (C : ℝ≥0)
      (hF : HolderOnWith C α F costaGTInnerHalfSquare) :
      HolderOnWith (‖E‖₊*C) α (fun z => F (d z) (1,0)) costaGTQuarterHalfSquare := by
    have hinner : HolderOnWith (‖E‖₊*C) α (fun z => F z (1,0)) costaGTInnerHalfSquare := by
      simpa [E,Function.comp_def] using hEv.holderOnWith.comp hF (by intro z hz; trivial)
    simpa only [d] using costaGTQuarter_dilate_innerHolder α (‖E‖₊*C) (fun z => F z (1,0)) hinner
  have hs := hread Ds Cs hDs
  have h11 := hread D11 C11 hD11
  have h12 := hread D12 C12 hD12
  have h22 := hread D22 C22 hD22
  obtain ⟨CH,hCH,hest⟩ := O.apply K Bβ Hβ
  let N := Q.solutionSup + Q.sourceSup + Q.sourceHolder + Q.boundarySup +
    Q.boundaryDerivativeSup + Q.boundaryDerivativeHolder
  have hH : HolderOnWith (CH*N) α Q.solutionHessian costaGTInnerHalfSquare := by
    simpa only [N,hαq] using (hest Q hP).2
  have hHq := costaGTQuarter_dilate_innerHolder α (CH*N) Q.solutionHessian hH
  have hder := costaHolderOnWith_prod _ α _ _ (fun z => Ds (d z) (1,0))
    (fun z => (D11 (d z) (1,0),D12 (d z) (1,0),D22 (d z) (1,0))) hs
    (costaHolderOnWith_prod _ α _ _ (fun z => D11 (d z) (1,0))
      (fun z => (D12 (d z) (1,0),D22 (d z) (1,0))) h11
      (costaHolderOnWith_prod _ α _ _ (fun z => D12 (d z) (1,0)) (fun z => D22 (d z) (1,0)) h12 h22))
  have hJ := costaHolderOnWith_prod _ α _ _ _ _ hder hHq
  exact costaGTQuarter_localSmooth_holder α _ hα J hJ costaGTTangentialBulkFromJets
    (fun _ _ => costaGTTangentialBulkFromJets_contDiff.contDiffAt.of_le (by simp))

/-- The Hölder bulk source is the exact tangential derivative of the
actual nonlinear source minus the coefficient-derivative Hessian terms. -/
theorem costaMeridian_actual_differentiated_bulk_source_holder
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) :
    ∃ η > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ →
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε K.alpha), ‖u‖ ≤ η →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H ε hε K.alpha u t₀ K)
        (Kq : CostaGTFlatObliqueControls) (Q : CostaGTFlatObliqueProblem Kq)
        (hαq : Kq.alpha = K.alpha) (hess : Q.solutionHessian = W.problem.solutionHessian)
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
      ∃ C : ℝ≥0, ∃ F : CostaGTPlane → ℝ,
        HolderOnWith C K.alpha F costaGTQuarterHalfSquare ∧
        (∀ z ∈ interior costaGTQuarterHalfSquare,
          let y := costaGTSpatialDilation (1/4) z
          F z = fderiv ℝ Q.source y (1,0) -
            fderiv ℝ Q.a11 y (1,0) * W.problem.solutionHessian y ![(1,0),(1,0)] -
            fderiv ℝ Q.a12 y (1,0) * (W.problem.solutionHessian y ![(1,0),(0,1)] +
              W.problem.solutionHessian y ![(0,1),(1,0)]) -
            fderiv ℝ Q.a22 y (1,0) * W.problem.solutionHessian y ![(0,1),(0,1)]) ∧
        ∀ z ∈ interior costaGTQuarterHalfSquare,
          ∀ f ∈ [Q.source,Q.a11,Q.a12,Q.a22],
            DifferentiableAt ℝ f (costaGTSpatialDilation (1/4) z) := by
  have hα1 : K.alpha ≤ 1 := K.alpha_lt_one.le
  obtain ⟨η,hη,δs,hδs,hsource⟩ :=
    costaActualGTChart_nonlinearSource_oneSidedHolderJet H D ha K.alpha K.alpha_pos hα1 K O
  obtain ⟨δp,hδp,hprincipal⟩ :=
    costaActualGTChart_principalCoefficients_oneSidedHolderJets H D ha K.alpha K.alpha_pos hα1 K O
  refine ⟨η,hη,min δs δp,lt_min hδs hδp,?_⟩
  intro ε hε he u hu t₀ W Kq Q hαq hess Bβ Hβ hP hmatrix
  have hes : ε < δs := he.trans_le (min_le_left _ _)
  have hep : ε < δp := he.trans_le (min_le_right _ _)
  have hmatsource (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) := (hmatrix z hz).2.2.2
  obtain ⟨Cs,Ds,hScont,hDscont,hDs,hDsder⟩ :=
    hsource ε hε hes u hu t₀ W Kq Q hαq hess Bβ Hβ hP hmatsource
  have hp0 := hprincipal ε hε hep u t₀ W Kq Q hαq hess Bβ Hβ hP
    (fun z hz => ⟨(hmatrix z hz).1,(hmatrix z hz).2.1,(hmatrix z hz).2.2.1⟩)
  obtain ⟨C11,D11,h11cont,hD11cont,hD11,hD11der⟩ := hp0 Q.a11 (by simp)
  obtain ⟨C12,D12,h12cont,hD12cont,hD12,hD12der⟩ := hp0 Q.a12 (by simp)
  obtain ⟨C22,D22,h22cont,hD22cont,hD22,hD22der⟩ := hp0 Q.a22 (by simp)
  let d := costaGTSpatialDilation (1/4)
  let J : CostaGTPlane → CostaGTTangentialBulkInputs := fun z =>
    ((Ds (d z) (1,0),D11 (d z) (1,0),D12 (d z) (1,0),D22 (d z) (1,0)),
      Q.solutionHessian (d z))
  have hholder0 := costaGTTangentialBulkFromJets_holder K.alpha K.alpha_pos Kq Q hαq O Bβ Hβ hP
    Ds D11 D12 D22 Cs C11 C12 C22 hDs hD11 hD12 hD22
  obtain ⟨C,hholder⟩ := hholder0
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hinter (z : CostaGTPlane) (hz : z ∈ interior costaGTQuarterHalfSquare) :
      costaGTSpatialDilation (1/4) z ∈ costaGTOuterHalfSquareInterior := by
    have hz' : z ∈ costaGTOuterHalfSquareInterior := interior_mono hsub hz
    have hy0 := costaGTQuarterDilation_outerInterior_to_innerInterior hz'
    exact (costaGTInnerHalfSquareInterior_tangential_overlap 0 (by norm_num) hy0).1
  refine ⟨C,costaGTTangentialBulkFromJets ∘ J,hholder,?_,?_⟩
  · intro z hz y
    have hy : y ∈ costaGTOuterHalfSquareInterior := hinter z hz
    have hDs' := (hDsder y hy).fderiv
    have hD11' := (hD11der y hy).fderiv
    have hD12' := (hD12der y hy).fderiv
    have hD22' := (hD22der y hy).fderiv
    simp only [Function.comp_apply,J,costaGTTangentialBulkFromJets,hess,d,hDs',hD11',hD12',hD22']
    rfl
  · intro z hz f hf
    have hy := hinter z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (hDsder _ hy).differentiableAt
    · exact (hD11der _ hy).differentiableAt
    · exact (hD12der _ hy).differentiableAt
    · exact (hD22der _ hy).differentiableAt

/-- For the actual constructed solution, both differentiated Robin data
and the exact differentiated bulk source have Hölder control. -/
theorem costaArticle_constructed_C3Holder_differentiatedRobin_and_bulkHolder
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
              ∀ z ∈ interior costaGTQuarterHalfSquare,
                ∀ f ∈ [Q.source,Q.a11,Q.a12,Q.a22],
                  DifferentiableAt ℝ f (costaGTSpatialDilation (1/4) z)) ∧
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
  have hglobal0 := costaArticle_constructed_C3Holder_differentiatedRobin_C1Holder H α hp hl D ha he N I O
  obtain ⟨δ,M,ρ₀,hδ,hM,hρ₀,K,hKα,K',hK',B,hglobal⟩ := hglobal0
  have hbulk0 := costaMeridian_actual_differentiated_bulk_source_holder D ha H O K
  obtain ⟨η,hη,δb,hδb,hbulk⟩ := hbulk0
  let d := min δ (min δb (η/(M+1)))
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d,M,ρ₀,hd,hM,hρ₀,K,hKα,K',hK',B,?_⟩
  intro e he' hr
  letI := costaExteriorChartedSpace H e.val e.property.1 hr
  letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
  have heδ : e.val < δ := he'.trans_le (min_le_left _ _)
  have heδb : e.val < δb := (he'.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have heη : e.val < η/(M+1) := (he'.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hselected := hglobal e heδ hr
  obtain ⟨u,hu,heq,hbc,hgeo,hends,hcharts⟩ := hselected
  have hnorm : ‖u.val‖ ≤ M*e.val :=
    ((costaPhysicalHoleWeightedArticleSize_comparison H e.val e.property.1 K.alpha u.val).1).trans hu
  have hsmall : ‖u.val‖ ≤ η := by
    have hmul : e.val * (M+1) < η := (lt_div_iff₀ (by positivity)).mp heη
    nlinarith [e.property.1]
  refine ⟨u,hu,heq,hbc,hgeo,hends,?_⟩
  intro p hp'
  have hchart0 := hcharts p hp'
  obtain ⟨W,hcenter,hrho,hC3,hholder,Q,hsol,hgrad,hhess,hb1,hb2,hc,hmatrix,hcontrols,hregular,hrobinHolder,hrobin⟩ := hchart0
  have hbulk' := hbulk e.val e.property.1 heδb u.val hsmall 0 W K' Q hK' hhess B B hcontrols hmatrix
  exact ⟨W,hcenter,hrho,hC3,hholder,Q,hsol,hgrad,hhess,hb1,hb2,hc,hmatrix,hcontrols,hregular,hrobinHolder,hbulk',hrobin⟩

end SteklovLean.Costa
