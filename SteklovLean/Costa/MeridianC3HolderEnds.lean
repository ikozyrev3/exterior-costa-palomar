module

public import SteklovLean.Costa.ArticleCorrectedEndConfiguration
public import SteklovLean.Costa.MeridianC3PhysicalInverse

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

theorem costaGTScaledSolution_iteratedFDerivWithin_two
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) :
    iteratedFDerivWithin ℝ 2 (fun q => P.solution (costaGTSpatialDilation (1/4) q))
      costaGTQuarterHalfSquare z =
    (1/16:ℝ) • P.solutionHessian (costaGTSpatialDilation (1/4) z) := by
  let S := costaGTQuarterHalfSquare
  let d := costaGTSpatialDilation (1/4)
  let F := fun q => P.solution (d q)
  let G := fun q => P.solutionGradient (d q)
  let H := fun q => P.solutionHessian (d q)
  have huniq : UniqueDiffOn ℝ S := costaGTQuarter_uniqueDiffOn
  have hF (q : CostaGTPlane) (hq : q ∈ S) :
      fderivWithin ℝ F S q = (1/4:ℝ) • G q := by
    exact (costaGTQuarter_compWithinDerivative P.solution P.solutionGradient
      (costaGTFlatObliqueProblem_solution_hasFDerivWithinAt K P) q hq).fderivWithin (huniq q hq)
  have hG : HasFDerivWithinAt (fun q => (1/4:ℝ) • G q)
      ((1/16:ℝ) • costaGTHessianCurry (H z)) S z := by
    have h := (costaGTQuarter_compWithinDerivative P.solutionGradient
      (fun y => costaGTHessianCurry (P.solutionHessian y))
      (costaGTFlatObliqueProblem_gradient_hasFDerivWithinAt K P) z hz).const_smul (1/4:ℝ)
    convert h using 1; simp [H,d,smul_smul]; norm_num
  have hG' : HasFDerivWithinAt (fun q => fderivWithin ℝ F S q)
      ((1/16:ℝ) • costaGTHessianCurry (H z)) S z := by
    apply hG.congr
    · intro q hq
      exact hF q hq
    · exact hF z hz
  apply ContinuousMultilinearMap.ext
  intro m
  rw [iteratedFDerivWithin_succ_apply_right huniq hz m]
  rw [iteratedFDerivWithin_one_apply (huniq z hz)]
  rw [hG'.fderivWithin (huniq z hz)]
  have hm : ![Fin.init m 0,m 1] = m := by
    funext i
    fin_cases i <;> rfl
  simp [H, d, costaGTHessianCurry_apply, hm]


theorem costaGTScaledSolution_iteratedFDerivWithin_three_holder
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (C : ℝ≥0) (DH : CostaGTPlane → CostaGTPlane →L[ℝ] (CostaGTPlane [×2]→L[ℝ] ℝ))
    (hDH : HolderOnWith C K.alpha DH costaGTQuarterHalfSquare)
    (hH : ∀ z ∈ costaGTQuarterHalfSquare,
      HasFDerivWithinAt (fun q => P.solutionHessian (costaGTSpatialDilation (1/4) q))
        ((1/4:ℝ) • DH z) costaGTQuarterHalfSquare z) :
    ∃ C' : ℝ≥0, HolderOnWith C' K.alpha
      (iteratedFDerivWithin ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q))
        costaGTQuarterHalfSquare) costaGTQuarterHalfSquare := by
  let S := costaGTQuarterHalfSquare
  let d := costaGTSpatialDilation (1/4)
  let F := fun q => P.solution (d q)
  let H := fun q => P.solutionHessian (d q)
  let J : (CostaGTPlane →L[ℝ] (CostaGTPlane [×2]→L[ℝ] ℝ)) →L[ℝ] (CostaGTPlane [×3]→L[ℝ] ℝ) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 => CostaGTPlane) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have huniq : UniqueDiffOn ℝ S := costaGTQuarter_uniqueDiffOn
  have h2 (z : CostaGTPlane) (hz : z ∈ S) : iteratedFDerivWithin ℝ 2 F S z = (1/16:ℝ) • H z :=
    costaGTScaledSolution_iteratedFDerivWithin_two K P z hz
  have h3 (z : CostaGTPlane) (hz : z ∈ S) :
      iteratedFDerivWithin ℝ 3 F S z = J ((1/64:ℝ) • DH z) := by
    have hder : HasFDerivWithinAt (fun q => (1/16:ℝ) • H q) ((1/64:ℝ) • DH z) S z := by
      have h := (hH z hz).const_smul (1/16:ℝ)
      convert h using 1; simp [smul_smul]; norm_num
    have hder' : HasFDerivWithinAt (iteratedFDerivWithin ℝ 2 F S) ((1/64:ℝ) • DH z) S z := by
      apply hder.congr
      · intro q hq
        exact h2 q hq
      · exact h2 z hz
    rw [iteratedFDerivWithin_succ_eq_comp_left]
    change J (fderivWithin ℝ (iteratedFDerivWithin ℝ 2 F S) S z) = _
    rw [hder'.fderivWithin (huniq z hz)]
  have hΦ : ContDiff ℝ ∞ (fun v => J ((1/64:ℝ) • v)) := J.contDiff.comp (contDiff_id.const_smul _)
  obtain ⟨C',hholder⟩ := costaGTQuarter_localSmooth_holder K.alpha C K.alpha_pos DH hDH
    (fun v => J ((1/64:ℝ) • v)) (fun z hz => hΦ.contDiffAt.of_le (by simp))
  refine ⟨C',?_⟩
  intro x hx y hy
  rw [h3 x hx,h3 y hy]
  exact hholder x hx y hy

/-- The constructed C³ surface and its three regular ends have, at every
boundary point, an actual scaled chart with Hölder third derivative. -/
theorem costaArticle_constructed_C3Holder_free_boundary_geometry_and_regularEnds
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hp : 0 < α) (hl : α < 1)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (he : costaChallengeEquivariantExtension D)
    (N : CostaNoEquivariantKernel) (I : GilbargTrudinger1983InteriorSchauder)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ δ M ρ₀ : ℝ, 0 < δ ∧ 0 < M ∧ 0 < ρ₀ ∧ ∃ K : CostaGTFlatObliqueControls, K.alpha = α ∧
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
          ∃ C : ℝ≥0, HolderOnWith C K.alpha
            (iteratedFDerivWithin ℝ 3 (fun q => W.problem.solution (costaGTSpatialDilation (1/4) q))
              costaGTQuarterHalfSquare) costaGTQuarterHalfSquare := by
  have hglobal0 := costaArticle_constructed_C3_free_boundary_geometry H α hp hl D ha he N I O
  obtain ⟨δ,M,ρ₀,hδ,hM,hρ₀,K,hKα,hglobal⟩ := hglobal0
  have hα1 : (K.alpha : ℝ) < 1 := by exact_mod_cast K.alpha_lt_one
  have hends0 := costaArticleSolvedSurface_compatible_regular_end_charts_corrected D ha H O K.alpha K.alpha_pos hα1 M hM
  obtain ⟨s,ε₀,hs,hε₀,hends⟩ := hends0
  have hjet0 := costaMeridian_actual_nonlinear_chart_hessian_withinDerivative D ha H O K ρ₀ hρ₀
  obtain ⟨η,hη,δj,hδj,hjet⟩ := hjet0
  let d := min δ (min ε₀ (min δj (min (s/(M+1)) (η/(M+1)))))
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d,M,ρ₀,hd,hM,hρ₀,K,hKα,?_⟩
  intro e he' hr
  letI := costaExteriorChartedSpace H e.val e.property.1 hr
  letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
  have hsall : e.val < δ ∧ e.val < ε₀ ∧ e.val < δj ∧ e.val < s/(M+1) ∧ e.val < η/(M+1) := by
    simpa [d,lt_min_iff] using he'
  have hselected := hglobal e hsall.1 hr
  obtain ⟨u,hu,heq,hbc,hgeo,hcharts⟩ := hselected
  have hnorm : ‖u.val‖ ≤ M*e.val :=
    ((costaPhysicalHoleWeightedArticleSize_comparison H e.val e.property.1 K.alpha u.val).1).trans hu
  have hsmall : ‖u.val‖ < s := by
    have hmul : e.val * (M+1) < s := (lt_div_iff₀ (by positivity)).mp hsall.2.2.2.1
    nlinarith [e.property.1]
  have hsmallj : ‖u.val‖ < η := by
    have hmul : e.val * (M+1) < η := (lt_div_iff₀ (by positivity)).mp hsall.2.2.2.2
    nlinarith [e.property.1]
  have hend := hends e.val e.property.1 hsall.2.1 u.val hsmall hnorm heq
  refine ⟨u,hu,heq,hbc,hgeo,hend,?_⟩
  intro p hp'
  have hchart0 := hcharts p hp'
  obtain ⟨W,hcenter,hrho,hcenterX,hC3,hphysical,hreal,hcover⟩ := hchart0
  have hjet1 := hjet e.val e.property.1 hsall.2.2.1 hr u.val hsmallj heq hbc 0 W
    (by rw [hrho])
  obtain ⟨C,DH,hDH,hinter,hwithin⟩ := hjet1
  have hsolutionC3 := costaGTFlatObliqueProblem_scaled_contDiffOn_three K W.problem DH
    (hDH.continuousOn K.alpha_pos) hwithin
  have hholder := costaGTScaledSolution_iteratedFDerivWithin_three_holder K W.problem C DH hDH hwithin
  exact ⟨W,hcenter,hrho,hsolutionC3,hholder⟩

end SteklovLean.Costa
