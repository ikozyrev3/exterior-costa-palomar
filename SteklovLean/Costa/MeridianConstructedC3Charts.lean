module

public import SteklovLean.Costa.MeridianConstructedC3ChartInputs
public import SteklovLean.Costa.MeridianSectionChartRealization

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

/-- The constructed C² free-boundary surface has, for every direction and
center, an actual C³ section chart of one uniform positive radius. Every
chart point is identified with the same global rescaled surface. -/
theorem costaArticle_constructed_C2_geometry_with_C3_boundaryCharts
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
            costaGTQuarterHalfSquare ∧
          ∀ q ∈ costaGTQuarterHalfSquare,
            let z := costaGTPhysicalArticleMap W.gamma t₀ e.val W.rho W.chart (costaGTSpatialDilation (1/4) q)
            ∃ p : costaRegularExteriorSet e.val,
              (costaRegularExteriorHomeomorph H e.val (hr.trans_le (costaExteriorAtlasRadius_le H)) p).val.val =
                costaSquareProjection z ∧
              e.val⁻¹ • costaArticleSectionKernel D (z,
                openLiftReading (costaPhysicalHoleClosedLift e.val) (costaPhysicalHoleClosedReading e.val)
                  (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H e.val) u.val.val.1) z) =
                (costaChallengeWeightedSurface H e.val e.property.1 K.alpha u.val D ∘
                  costaRegularExteriorHomeomorph H e.val (hr.trans_le (costaExteriorAtlasRadius_le H))) p := by
  have hfam0 := costaActualGT_global_controls_and_chartFamily H α hp hl
  obtain ⟨K,hKα,e0,ρ₀,he0,hρ₀,hfam⟩ := hfam0
  have hresult0 := costaArticle_constructed_C2_C3_for_chartFamily H K D ha he N I O ρ₀ e0 hρ₀ he0 hfam
  obtain ⟨δ,M,hδ,hM,hresult⟩ := hresult0
  have hregular0 := costaActualGTChartAssembly_regular_uniform H K.alpha K
  obtain ⟨eR,heR,hregular⟩ := hregular0
  refine ⟨min δ eR,M,ρ₀,lt_min hδ heR,hM,hρ₀,K,hKα,?_⟩
  intro e he' hr
  letI := costaExteriorChartedSpace H e.val e.property.1 hr
  letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
  have heδ : e.val < δ := he'.trans_le (min_le_left _ _)
  have heR' : e.val < eR := he'.trans_le (min_le_right _ _)
  have hselected := hresult e heδ hr
  obtain ⟨u,hu,heq,hbc,hgeo,hchartsC3⟩ := hselected
  refine ⟨u,hu,heq,hbc,hgeo,?_⟩
  intro y hy t₀
  have hchart0 := hchartsC3 y hy t₀
  obtain ⟨W,hdir,hrho,hC3⟩ := hchart0
  refine ⟨W,hdir,hrho,hC3,?_⟩
  intro q hq z
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun x hx =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hx).1)
  have hp : costaGTSpatialDilation (1/4) q ∈ costaGTOuterHalfSquare :=
    hsub (costaGTQuarterDilation_outer_to_quarter (hsub hq))
  have hz : z ∈ costaRegularParameters :=
    hregular e.val e.property.1 heR' u.val t₀ W _ hp
  have hflow0 := costaActualGTChart_closedSection_eq_weightedSurface H D e.val e.property.1
    W.scale_lt K.alpha u.val t₀ K W _ hp hz
  obtain ⟨r,hrproj,hflow⟩ := hflow0
  let E := costaRegularExteriorHomeomorph H e.val (hr.trans_le (costaExteriorAtlasRadius_le H))
  obtain ⟨p,hpE⟩ := E.surjective r
  refine ⟨p,?_,?_⟩
  · change (E p).val.val = costaSquareProjection z
    rw [hpE]
    exact hrproj
  · change _ = costaChallengeWeightedSurface H e.val e.property.1 K.alpha u.val D (E p)
    rw [hpE]
    exact hflow

end SteklovLean.Costa
