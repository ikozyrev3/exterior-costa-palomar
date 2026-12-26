module

public import SteklovLean.Costa.BoundaryChartContDiffThree
public import SteklovLean.Costa.MeridianActualFreeBoundaryGeometry
public import SteklovLean.Costa.MeridianCorrectedExistence

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Manifold
open scoped NNReal Manifold ContDiff RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

/-- Choose the actual meridian solution below any prescribed source-norm
threshold, retaining its exact interior and transported boundary equations. -/
theorem costaArticle_small_transported_residual_solution
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hp : 0 < α) (hl : α < 1)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (he : costaChallengeEquivariantExtension D)
    (N : CostaNoEquivariantKernel) (I : GilbargTrudinger1983InteriorSchauder)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
    ∀ e : CostaSmallParameter (costaUniformSequenceCutoff H),
      e.val < δ → ∀ hr : e.val < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H e.val e.property.1 hr
      letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
      ∃ u : CostaUniformSequenceSource H α e, costaArticleXSize H α e u ≤ M*e.val ∧
        ‖u‖ < η ∧
        (∀ x : costaCarrierRegularSet e.val,
          costaWeightedHoleJacobiContinuousOperator H e.val e.property.1 α u.val x.val +
            costaRegularCarrierResidual D H e.val e.property.1 α u.val x = 0) ∧
        ∀ p : costaRegularExteriorSet e.val, SurfaceModel.IsBoundaryPoint p →
          costaChallengeTransportedEquation D
            (fun q : costaRegularExteriorSet e.val => D.position q.val)
            (fun q : costaRegularExteriorSet e.val => D.normal q.val)
            (fun q : costaRegularExteriorSet e.val => costaChallengeWeightedValue H e.val e.property.1 α u.val q.val)
            (fun q : costaRegularExteriorSet e.val => D.theta q.val) p := by
  have hsol0 := costaArticle_meridian_residual_solution_corrected H α D ha he N I O hp hl
  obtain ⟨a,M,ha',hM,hsol⟩ := hsol0
  let δ := min a (min (η/M) (min (costaPhysicalHoleFrontierRadius H) (2*D.radius)))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min ha' (lt_min (div_pos hη hM)
      (lt_min (costaPhysicalHoleFrontierRadius_pos H) (mul_pos (by norm_num) D.radius_pos)))
  refine ⟨δ,M,hδ,hM,?_⟩
  intro e he' hr
  letI := costaExteriorChartedSpace H e.val e.property.1 hr
  letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
  have hall : e.val < a ∧ e.val < η/M ∧ e.val < costaPhysicalHoleFrontierRadius H ∧ e.val < 2*D.radius := by
    simpa [δ,lt_min_iff] using he'
  obtain ⟨u,hu,heq,hmeridian⟩ := hsol e hall.1 hr
  have hsmall : ‖u‖ < η :=
    (costaPhysicalHoleWeightedArticleSize_comparison H e.val e.property.1 α u.val).1.trans_lt
      (hu.trans_lt (by have := (lt_div_iff₀ hM).mp hall.2.1; nlinarith))
  refine ⟨u,hu,hsmall,heq,?_⟩
  intro p hp'
  exact (costaChallenge_boundary_transport_iff_meridian H D ha e.val e.property.1 hr
    hall.2.2.1 hall.2.2.2 _ p hp').mpr (hmeridian p hp')

/-- Extract controls whose exponent is the requested exponent and a uniform actual chart family. -/
theorem costaActualGT_global_controls_and_chartFamily (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hp : 0 < α) (hl : α < 1) :
  ∃ K : CostaGTFlatObliqueControls, K.alpha = α ∧ ∃ e0 ρ₀ : ℝ, 0 < e0 ∧ 0 < ρ₀ ∧
  ∀ ε (hε : 0 < ε), ε < e0 → ∀ y : ℂ, ‖y‖ = 1 →
    ∀ u : CostaPhysicalHoleWeightedSource H ε hε K.alpha, ∀ t₀ : ℝ,
      ∃ W : CostaActualGTChartAssembly H ε hε K.alpha u t₀ K,
        W.direction = y ∧ W.rho = ρ₀ := by
  obtain ⟨e0,he0,K,ρ₀,hρ₀,Ccurve,hCcurve,hcharts⟩ := costaActualGTFlatObliqueProblem_global_chart H α hp hl
  let s : ℝ := e0/2
  have hs : 0 < s := by dsimp [s]; positivity
  have hs0 : s < e0 := by dsimp [s]; linarith
  obtain ⟨W0,hWdir,hWrho,hWcurve⟩ := hcharts s hs hs0 1 (by simp) (0 : CostaPhysicalHoleWeightedSource H s hs α) 0
  have hKα : K.alpha = α := W0.alpha_eq
  refine ⟨K,hKα,e0,ρ₀,he0,hρ₀,?_⟩
  rw [hKα]
  intro ε hε he' y hy u t₀
  obtain ⟨W,hd,hr,_⟩ := hcharts ε hε he' y hy u t₀
  exact ⟨W,hd,hr⟩

/-- Apply the constructed-solution and chart estimates for a fixed actual
uniform chart family. -/
theorem costaArticle_constructed_C2_C3_for_chartFamily
    (H : HoffmanMeeks1985CostaEmbeddedness) (K : CostaGTFlatObliqueControls)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (he : costaChallengeEquivariantExtension D)
    (N : CostaNoEquivariantKernel) (I : GilbargTrudinger1983InteriorSchauder)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (ρ₀ e0 : ℝ) (hρ₀ : 0 < ρ₀) (he0 : 0 < e0)
    (hcharts : ∀ ε (hε : 0 < ε), ε < e0 → ∀ y : ℂ, ‖y‖ = 1 →
      ∀ u : CostaPhysicalHoleWeightedSource H ε hε K.alpha, ∀ t₀ : ℝ,
        ∃ W : CostaActualGTChartAssembly H ε hε K.alpha u t₀ K,
          W.direction = y ∧ W.rho = ρ₀) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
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
       ContMDiff SurfaceModel 𝓘(ℝ, Space) 2 X ∧
       (∀ p, Function.Injective (mvfderiv SurfaceModel X p)) ∧
       (∀ p, 1 ≤ ‖X p‖) ∧ (∀ p, ‖X p‖ = 1 ↔ SurfaceModel.IsBoundaryPoint p) ∧
       (∀ c ∈ IsManifold.maximalAtlas SurfaceModel ∞ (costaRegularExteriorSet e.val),
         ∀ p ∈ c.source,
           parametricMeanCurvatureTraceNumerator (X ∘ (c.extend SurfaceModel).symm)
             (c.extend SurfaceModel).target (c.extend SurfaceModel p) = 0 ∧
           (SurfaceModel.IsInteriorPoint p →
             ContDiffAt ℝ ∞ (X ∘ (c.extend SurfaceModel).symm) (c.extend SurfaceModel p))) ∧
       ∀ p, SurfaceModel.IsBoundaryPoint p → X p ∈ Set.range (mvfderiv SurfaceModel X p)) ∧
      ∀ y : ℂ, ‖y‖ = 1 → ∀ t₀ : ℝ,
        ∃ W : CostaActualGTChartAssembly H e.val e.property.1 K.alpha u.val t₀ K,
          W.direction = y ∧ W.rho = ρ₀ ∧
          ContDiffOn ℝ 3 (fun q =>
            let z := costaGTPhysicalArticleMap W.gamma t₀ e.val W.rho W.chart (costaGTSpatialDilation (1/4) q)
            e.val⁻¹ • costaArticleSectionKernel D (z,
              openLiftReading (costaPhysicalHoleClosedLift e.val) (costaPhysicalHoleClosedReading e.val)
                (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H e.val) u.val.val.1) z))
            costaGTQuarterHalfSquare := by
  have hgeometry0 := costaMeridian_actual_solution_C2_free_boundary_geometry N H D ha K.alpha K.alpha_pos K.alpha_lt_one O I
  obtain ⟨ηg,hηg,b,hb,hbatlas,hgeometry⟩ := hgeometry0
  have hC30 := costaMeridian_actual_rescaledSection_chart_contDiffOn_three D ha H O K ρ₀ hρ₀
  obtain ⟨ηc,hηc,c,hc,hC3⟩ := hC30
  let η := min ηg ηc
  have hη : 0 < η := lt_min hηg hηc
  have hsol0 := costaArticle_small_transported_residual_solution H K.alpha K.alpha_pos K.alpha_lt_one D ha he N I O η hη
  obtain ⟨a,M,ha',hM,hsol⟩ := hsol0
  let δ := min a (min b (min c e0))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,M,hδ,hM,?_⟩
  intro e he' hr
  letI := costaExteriorChartedSpace H e.val e.property.1 hr
  letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
  have ha0 : e.val < a := he'.trans_le (min_le_left _ _)
  have hb0 : e.val < b := (he'.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hc0 : e.val < c := ((he'.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have he00 : e.val < e0 := ((he'.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hselected := hsol e ha0 hr
  obtain ⟨u,hu,hsmall,heq,hbc⟩ := hselected
  have hgeo := hgeometry e hb0 hr u (hsmall.trans_le (min_le_left _ _)) heq hbc
  let E := costaRegularExteriorHomeomorph H e.val (hr.trans_le (costaExteriorAtlasRadius_le H))
  let X := costaChallengeWeightedSurface H e.val e.property.1 K.alpha u.val D ∘ E
  have hscale : e.val < costaArticleScaleRadius H := costaUniformSequenceParameter_lt_articleScaleRadius H e
  have hrange : range (fun p => e.val • X p) =
      D.deform (costaChallengeWeightedValue H e.val e.property.1 K.alpha u.val) ''
        {p | p ∈ costaRegular ∧ e.val ≤ ‖D.position p‖} := by
    change range ((fun q => e.val • costaChallengeWeightedSurface H e.val e.property.1 K.alpha u.val D q) ∘ E) = _
    rw [E.surjective.range_comp]
    exact costaChallengeWeightedSurface_range H e.val e.property.1 hscale K.alpha u.val D ha
  have hsym : IsCostaSymmetric (range X) := costaChallengeWeightedValue_symmetry
    H e.val e.property.1 hscale K.alpha u.val D ha he u.property X hrange
  refine ⟨u,hu,heq,hbc,?_,?_⟩
  · exact ⟨hgeo.1,hsym,hgeo.2⟩
  · intro y hy t₀
    have hchart0 := hcharts e.val e.property.1 he00 y hy u.val t₀
    obtain ⟨W,hdir,hrho⟩ := hchart0
    refine ⟨W,hdir,hrho,?_⟩
    apply hC3 e.val e.property.1 hc0 hr u.val
      (hsmall.trans_le (min_le_right _ _)) heq hbc t₀ W
    simpa only [hrho] using (le_refl ρ₀)


end SteklovLean.Costa
