module

public import SteklovLean.Costa.BoundaryHessianFullJet

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8

/-- The closed quarter chart has unique within-derivatives. -/
theorem costaGTQuarter_uniqueDiffOn : UniqueDiffOn ℝ costaGTQuarterHalfSquare := by
  unfold costaGTQuarterHalfSquare
  exact (uniqueDiffOn_Icc (by norm_num)).prod (uniqueDiffOn_Icc (by norm_num))

/-- Pull back a within-derivative through the actual quarter dilation. -/
theorem costaGTQuarter_compWithinDerivative
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : CostaGTPlane → Y) (F : CostaGTPlane → CostaGTPlane →L[ℝ] Y)
    (hf : ∀ y ∈ costaGTOuterHalfSquare, HasFDerivWithinAt f (F y) costaGTOuterHalfSquare y)
    (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) :
    HasFDerivWithinAt (fun q => f (costaGTSpatialDilation (1/4) q))
      ((1/4:ℝ) • F (costaGTSpatialDilation (1/4) z)) costaGTQuarterHalfSquare z := by
  let d := costaGTSpatialDilation (1/4)
  let L : CostaGTPlane →L[ℝ] CostaGTPlane := (1/4:ℝ) • ContinuousLinearMap.id ℝ CostaGTPlane
  have hdEq : d = fun z => L z := by
    funext z
    simp [d,L,costaGTSpatialDilation]
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun y hy =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hy).1)
  have hmap : MapsTo d costaGTQuarterHalfSquare costaGTOuterHalfSquare := by
    intro y hy
    exact hsub (costaGTQuarterDilation_outer_to_quarter (hsub hy))
  have hd : HasFDerivWithinAt d L costaGTQuarterHalfSquare z := by
    rw [hdEq]
    exact L.hasFDerivAt.hasFDerivWithinAt
  have hh := (hf (d z) (hmap hz)).comp z hd hmap
  have he : (F (d z)).comp L = (1/4:ℝ) • F (d z) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [L]
  change HasFDerivWithinAt (f ∘ d) ((1/4:ℝ) • F (d z)) costaGTQuarterHalfSquare z
  rwa [he] at hh

/-- A continuous within-derivative of the scaled Hessian upgrades the actual
flat solution to C³ on the closed scaled chart. -/
theorem costaGTFlatObliqueProblem_scaled_contDiffOn_three
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (DH : CostaGTPlane → CostaGTPlane →L[ℝ] (CostaGTPlane [×2]→L[ℝ] ℝ))
    (hDH : ContinuousOn DH costaGTQuarterHalfSquare)
    (hH : ∀ z ∈ costaGTQuarterHalfSquare,
      HasFDerivWithinAt (fun q => P.solutionHessian (costaGTSpatialDilation (1/4) q))
        ((1/4:ℝ) • DH z) costaGTQuarterHalfSquare z) :
    ContDiffOn ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare := by
  let S := costaGTQuarterHalfSquare
  let d := costaGTSpatialDilation (1/4)
  let H := fun z => P.solutionHessian (d z)
  let G := fun z => P.solutionGradient (d z)
  let F := fun z => P.solution (d z)
  have huniq : UniqueDiffOn ℝ S := costaGTQuarter_uniqueDiffOn
  have hDH0 : ContDiffOn ℝ 0 (fun z => (1/4:ℝ) • DH z) S := by
    apply contDiffOn_zero.mpr
    exact (continuousOn_const : ContinuousOn (fun _ : CostaGTPlane => (1/4:ℝ)) S).smul hDH
  have hH1 : ContDiffOn ℝ 1 H S := by
    have hh : ContDiffOn ℝ (0+1) H S :=
      (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0) huniq).2
        ⟨by simp,_,hDH0,hH⟩
    simpa using hh
  have hCurry1 : ContDiffOn ℝ 1 (fun z => costaGTHessianCurry (H z)) S := by
    simpa only [costaGTHessianCurryMap_apply,Function.comp_def] using
      costaGTHessianCurryMap.contDiff.comp_contDiffOn hH1
  have hGder : ContDiffOn ℝ 1 (fun z => (1/4:ℝ) • costaGTHessianCurry (H z)) S := hCurry1.const_smul _
  have hG2 : ContDiffOn ℝ 2 G S := by
    have hh : ContDiffOn ℝ (1+1) G S :=
      (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 1) huniq).2
        ⟨by simp,_,hGder,by
          intro z hz
          exact costaGTQuarter_compWithinDerivative P.solutionGradient
            (fun y => costaGTHessianCurry (P.solutionHessian y))
            (costaGTFlatObliqueProblem_gradient_hasFDerivWithinAt K P) z hz⟩
    have he : (1 : ℕ∞ω) + 1 = 2 := by norm_num
    rw [he] at hh
    exact hh
  have hFder : ContDiffOn ℝ 2 (fun z => (1/4:ℝ) • G z) S := hG2.const_smul _
  have hF3 : ContDiffOn ℝ (2+1) F S :=
    (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 2) huniq).2
      ⟨by simp,_,hFder,by
        intro z hz
        exact costaGTQuarter_compWithinDerivative P.solution P.solutionGradient
          (costaGTFlatObliqueProblem_solution_hasFDerivWithinAt K P) z hz⟩
  have he : (2 : ℕ∞ω) + 1 = 3 := by norm_num
  rw [he] at hF3
  exact hF3

/-- Every sufficiently small actual nonlinear Costa solution is C³ on the
closed quarter chart after the displayed coordinate dilation. -/
theorem costaMeridian_actual_nonlinear_chart_contDiffOn_three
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
      ContDiffOn ℝ 3 (fun q => W.problem.solution (costaGTSpatialDilation (1/4) q))
        costaGTQuarterHalfSquare := by
  obtain ⟨η,hη,δ,hδ,hfull⟩ :=
    costaMeridian_actual_nonlinear_chart_hessian_withinDerivative D ha H O K R hR
  refine ⟨η,hη,δ,hδ,?_⟩
  intro ε hε he hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu heq hbc t₀ W hRW
  obtain ⟨C,DH,hDH,hinter,hwithin⟩ := hfull ε hε he hr u hu heq hbc t₀ W hRW
  exact costaGTFlatObliqueProblem_scaled_contDiffOn_three K W.problem DH
    (hDH.continuousOn K.alpha_pos) hwithin


/-- The article section flow along the actual closed weighted source has C³
regularity on the closed quarter chart. -/
theorem costaMeridian_actual_closedSource_section_chart_contDiffOn_three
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
      ContDiffOn ℝ 3 (fun q =>
        let z := costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart (costaGTSpatialDilation (1/4) q)
        costaArticleSectionKernel D (z,
          openLiftReading (costaPhysicalHoleClosedLift ε) (costaPhysicalHoleClosedReading ε)
            (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H ε) u.val.1) z))
        costaGTQuarterHalfSquare := by
  obtain ⟨η,hη,δ,hδ,hC3⟩ :=
    costaMeridian_actual_nonlinear_chart_contDiffOn_three D ha H O K R hR
  obtain ⟨e,he,hregular⟩ := costaSaddleCarrier_all_lifts_regular_nonzero H D
  refine ⟨η,hη,min δ e,lt_min hδ he,?_⟩
  intro ε hε he' hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu heq hbc t₀ W hRW
  have heδ : ε < δ := he'.trans_le (min_le_left _ _)
  have hee : ε < e := he'.trans_le (min_le_right _ _)
  let d := costaGTSpatialDilation (1/4)
  let ψ := costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart
  let P := costaGTPhysicalArticleCarrierMap ε W.rho W.delta W.rho_pos W.delta_pos
    W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed
  have hcenter := costaGTPhysicalArticleCarrierMap_center_weight_eq H ε W.rho W.delta hε W.scale_lt
    W.rho_pos W.delta_pos W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed
  change costaPhysicalHoleWeight H ε (P 0) = ε at hcenter
  have hreg (z) (hz : z ∈ costaGTOuterHalfSquare) :
      ψ z ∈ costaRegularParameters ∧ costaEuclideanCover (ψ z) ≠ 0 := by
    have hball := costaActualGTChartAssembly_carrier_in_center_ball H K.alpha K ε hε u t₀ W z hz
    change P z ∈ ball (P 0) (costaPhysicalHoleWeight H ε (P 0)/(8*Real.pi)) at hball
    have hproj : costaTorusProjection (ψ z) = (P z).val := by
      simp [P,ψ,costaGTPhysicalArticleCarrierMap,hz]
    exact hregular ε hε (P 0) (P z) (by simpa [hcenter] using hee) hball _ hproj
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hmap (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) : d z ∈ costaGTOuterHalfSquare :=
    hsub (costaGTQuarterDilation_outer_to_quarter (hsub hz))
  have hψ : ContDiffOn ℝ 3 (fun z => ψ (d z)) costaGTQuarterHalfSquare := by
    intro z hz
    have hψat : ContDiffAt ℝ ∞ ψ (d z) :=
      costaGTPhysicalArticleMap_contDiffAt_smooth ε W.rho W.rho_pos W.rho_le W.gamma t₀ W.chart (d z) (hmap z hz)
    have hdat : ContDiffAt ℝ ∞ d z := by
      change ContDiffAt ℝ ∞ (fun z : CostaGTPlane => (1/4:ℝ) • z) z
      exact contDiffAt_id.const_smul _
    exact (((hψat.comp z hdat).of_le (by norm_num)).contDiffWithinAt)
  have hvalue : ContDiffOn ℝ 3 (fun z => ε * W.problem.solution (d z)) costaGTQuarterHalfSquare := by
    simpa only [smul_eq_mul] using (hC3 ε hε heδ hr u hu heq hbc t₀ W hRW).const_smul ε
  have hpair : ContDiffOn ℝ 3 (fun z => (ψ (d z),ε * W.problem.solution (d z))) costaGTQuarterHalfSquare :=
    hψ.prodMk hvalue
  have hsection : ContDiffOn ℝ 3 (fun z => costaArticleSectionKernel D (ψ (d z),ε * W.problem.solution (d z)))
      costaGTQuarterHalfSquare := by
    intro z hz
    have hh := costaArticleSectionKernel_smooth D ha (hreg (d z) (hmap z hz)).1
      (hreg (d z) (hmap z hz)).2 (ε * W.problem.solution (d z))
    exact (hh.of_le (by norm_num)).comp_contDiffWithinAt z (hpair z hz)
  apply hsection.congr
  intro z hz
  congr 1
  rw [W.problem_solution_eq]
  simp [costaActualGTWeightedSourceLocalSolution,ne_of_gt hε,ψ,d]

/-- The article's rescaled section flow is C³ up to the closed chart
boundary for every sufficiently small actual nonlinear solution. -/
theorem costaMeridian_actual_rescaledSection_chart_contDiffOn_three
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
      ContDiffOn ℝ 3 (fun q =>
        let z := costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart (costaGTSpatialDilation (1/4) q)
        ε⁻¹ • costaArticleSectionKernel D (z,
          openLiftReading (costaPhysicalHoleClosedLift ε) (costaPhysicalHoleClosedReading ε)
            (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H ε) u.val.1) z))
        costaGTQuarterHalfSquare := by
  obtain ⟨η,hη,δ,hδ,hC3⟩ :=
    costaMeridian_actual_closedSource_section_chart_contDiffOn_three D ha H O K R hR
  refine ⟨η,hη,δ,hδ,?_⟩
  intro ε hε he hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu heq hbc t₀ W hRW
  exact (hC3 ε hε he hr u hu heq hbc t₀ W hRW).const_smul ε⁻¹

end SteklovLean.Costa
