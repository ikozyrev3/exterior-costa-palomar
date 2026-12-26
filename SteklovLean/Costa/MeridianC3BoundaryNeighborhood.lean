module

public import SteklovLean.Costa.MeridianC3BoundaryCoverage

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Manifold
open scoped NNReal Manifold ContDiff RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

/-- The actual chart region used in the C³ estimate covers a definite ball
in the physical carrier, including its boundary points. -/
theorem costaActualGTChartAssembly_quarter_boundary_ball
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (t₀ : ℝ) (K : CostaGTFlatObliqueControls)
    (W : CostaActualGTChartAssembly H ε hε α u t₀ K) :
    let P := costaGTPhysicalArticleCarrierMap ε W.rho W.delta W.rho_pos W.delta_pos
      W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed
    ∀ q : CostaPhysicalHoleCarrier ε, dist q (P 0) < ε * W.rho / (2048 * Real.pi) →
      ∃ z ∈ costaGTQuarterHalfSquare, P (costaGTSpatialDilation (1/4) z) = q := by
  intro P q hq
  have hscaleMul : Real.pi * costaSaddleScaleRadius ≤ 4 * (1 / 8 : ℝ) :=
    mul_le_mul Real.pi_le_four costaSaddleScaleRadius_le costaSaddleScaleRadius_pos.le (by norm_num)
  have hscaleRho : costaSaddleScaleRho ≤ 1 := by dsimp [costaSaddleScaleRho]; nlinarith [hscaleMul]
  have hεle : ε ≤ 1 := (W.scale_lt.trans_le ((costaArticleScaleRadius_le H).trans hscaleRho)).le
  have hgraphSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv W.chart.graphFunction x‖ ≤ 1 :=
    W.chart.graph_deriv_norm_le_one W.gamma W.gamma_smooth W.acceleration_bound t₀ W.speed_lower
  have hzero : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
    change (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧ (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
    norm_num
  have hcenter : (P 0).val = costaTorusProjection
      (costaArticleGraphAffineMap W.gamma t₀ (ε / Real.pi) omega (0 : CostaGTPlane)) := by
    simp only [P, costaGTPhysicalArticleCarrierMap, dite_eq_left hzero]
    rw [costaGTPhysicalArticleMap]
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add]
    rw [CostaBoundaryProjectionFlatteningChart.graph_value_center W.gamma t₀ W.chart]
    rfl
  have houterRadius : ε * W.rho / (2048 * Real.pi) ≤ ε * W.rho / (128 * Real.pi) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply mul_le_mul_of_nonneg_left
    · nlinarith [Real.pi_pos]
    · exact mul_nonneg hε.le W.rho_pos.le
  have hqOuter : dist q.val (costaTorusProjection
      (costaArticleGraphAffineMap W.gamma t₀ (ε / Real.pi) omega (0 : CostaGTPlane))) <
      ε * W.rho / (128 * Real.pi) := by
    rw [← hcenter, ← Subtype.dist_eq]
    exact hq.trans_le houterRadius
  obtain ⟨p,hp,hmap⟩ := costaGTPhysicalArticleCarrierMap_contains_boundary_ball
    ε W.rho W.delta hε W.rho_pos W.rho_le W.delta_pos W.rho_eq W.delta_small
    W.gamma t₀ W.chart W.speed_lower hgraphSlope W.level_closed q hqOuter
  have hanti := costaGTPhysicalArticleCarrierMap_antilipschitzOn
    ε W.rho W.delta hε hεle W.rho_pos W.rho_le W.delta_pos W.rho_eq W.delta_small
    W.gamma t₀ W.chart W.speed_lower W.speed_upper hgraphSlope W.level_closed p hp 0 hzero
  have hpDist : dist p 0 < 1 / 512 := by
    calc
      dist p 0 ≤ (4 * Real.pi / (ε * W.rho)) * dist (P p) (P 0) := by simpa only [P] using hanti
      _ < (4 * Real.pi / (ε * W.rho)) * (ε * W.rho / (2048 * Real.pi)) := by
        have hmap' : P p = q := hmap
        rw [hmap']
        exact mul_lt_mul_of_pos_left hq (div_pos (mul_pos (by norm_num) Real.pi_pos) (mul_pos hε W.rho_pos))
      _ = 1 / 512 := by field_simp [ne_of_gt hε, ne_of_gt W.rho_pos, Real.pi_ne_zero]; ring
  have hpNorm : ‖p‖ < 1 / 512 := by simpa only [dist_eq_norm, sub_zero] using hpDist
  have hp1 : |p.1| < 1 / 512 := (norm_fst_le p).trans_lt hpNorm
  have hp2 : |p.2| < 1 / 512 := (norm_snd_le p).trans_lt hpNorm
  let z : CostaGTPlane := (4 : ℝ) • p
  have hz : z ∈ costaGTQuarterHalfSquare := by
    change z.1 ∈ Icc (-(1 / 128 : ℝ)) (1 / 128) ∧ z.2 ∈ Icc (-(1 / 128 : ℝ)) 0
    change p.1 ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧ p.2 ∈ Icc (-(1 / 32 : ℝ)) 0 at hp
    have hp1' := abs_lt.mp hp1
    have hp2' := abs_lt.mp hp2
    change (4 * p.1 ∈ Icc (-(1 / 128 : ℝ)) (1 / 128)) ∧
      (4 * p.2 ∈ Icc (-(1 / 128 : ℝ)) 0)
    constructor <;> constructor <;> linarith [hp.2.2]
  refine ⟨z,hz,?_⟩
  have hd : costaGTSpatialDilation (1/4) z = p := by
    dsimp [costaGTSpatialDilation,z]
    rw [smul_smul]
    norm_num
  simpa only [hd, P] using hmap

/-- The C³ section at every boundary point covers a physical neighborhood
of that point on the actual constructed global surface. -/
theorem costaArticle_constructed_C2_geometry_with_C3_boundaryNeighborhoods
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
      ∀ p : costaRegularExteriorSet e.val, SurfaceModel.IsBoundaryPoint p →
        ∃ W : CostaActualGTChartAssembly H e.val e.property.1 K.alpha u.val 0 K,
          (⟨p.val,p.property.2⟩ : CostaPhysicalHoleCarrier e.val) =
            costaGTPhysicalArticleCarrierMap e.val W.rho W.delta W.rho_pos W.delta_pos
            W.rho_eq W.delta_small W.gamma 0 W.chart W.level_closed 0 ∧ W.rho = ρ₀ ∧
          (let z := costaGTPhysicalArticleMap W.gamma 0 e.val W.rho W.chart 0
           e.val⁻¹ • costaArticleSectionKernel D (z,
              openLiftReading (costaPhysicalHoleClosedLift e.val) (costaPhysicalHoleClosedReading e.val)
                (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H e.val) u.val.val.1) z) =
              (costaChallengeWeightedSurface H e.val e.property.1 K.alpha u.val D ∘
                costaRegularExteriorHomeomorph H e.val (hr.trans_le (costaExteriorAtlasRadius_le H))) p) ∧
          ContDiffOn ℝ 3 (fun q =>
            let z := costaGTPhysicalArticleMap W.gamma 0 e.val W.rho W.chart (costaGTSpatialDilation (1/4) q)
            e.val⁻¹ • costaArticleSectionKernel D (z,
              openLiftReading (costaPhysicalHoleClosedLift e.val) (costaPhysicalHoleClosedReading e.val)
                (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H e.val) u.val.val.1) z))
            costaGTQuarterHalfSquare ∧
          (∀ q ∈ costaGTQuarterHalfSquare,
            let z := costaGTPhysicalArticleMap W.gamma 0 e.val W.rho W.chart (costaGTSpatialDilation (1/4) q)
            ∃ p : costaRegularExteriorSet e.val,
              (costaRegularExteriorHomeomorph H e.val (hr.trans_le (costaExteriorAtlasRadius_le H)) p).val.val =
                costaSquareProjection z ∧
              e.val⁻¹ • costaArticleSectionKernel D (z,
                openLiftReading (costaPhysicalHoleClosedLift e.val) (costaPhysicalHoleClosedReading e.val)
                  (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H e.val) u.val.val.1) z) =
                (costaChallengeWeightedSurface H e.val e.property.1 K.alpha u.val D ∘
                  costaRegularExteriorHomeomorph H e.val (hr.trans_le (costaExteriorAtlasRadius_le H))) p) ∧
          ∀ r : costaRegularExteriorSet e.val,
            dist r.val p.val < e.val * ρ₀ / (2048 * Real.pi) →
            ∃ z ∈ costaGTQuarterHalfSquare,
              (costaChallengeWeightedSurface H e.val e.property.1 K.alpha u.val D ∘
                costaRegularExteriorHomeomorph H e.val (hr.trans_le (costaExteriorAtlasRadius_le H))) r =
              (let w := costaGTPhysicalArticleMap W.gamma 0 e.val W.rho W.chart (costaGTSpatialDilation (1/4) z)
               e.val⁻¹ • costaArticleSectionKernel D (w,
                openLiftReading (costaPhysicalHoleClosedLift e.val) (costaPhysicalHoleClosedReading e.val)
                  (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H e.val) u.val.val.1) w)) := by
  have hresult0 := costaArticle_constructed_C2_geometry_with_C3_covering_boundaryCharts H α hp hl D ha he N I O
  obtain ⟨δ,M,ρ₀,hδ,hM,hρ₀,K,hKα,hresult⟩ := hresult0
  refine ⟨δ,M,ρ₀,hδ,hM,hρ₀,K,hKα,?_⟩
  intro e he' hr
  letI := costaExteriorChartedSpace H e.val e.property.1 hr
  letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
  have hselected := hresult e he' hr
  obtain ⟨u,hu,heq,hbc,hgeo,hcharts⟩ := hselected
  refine ⟨u,hu,heq,hbc,hgeo,?_⟩
  intro p hp
  have hchart0 := hcharts p hp
  obtain ⟨W,hcenter,hrho,hcenterX,hC3,hreal⟩ := hchart0
  refine ⟨W,hcenter,hrho,hcenterX,hC3,hreal,?_⟩
  intro r hrball
  let P := costaGTPhysicalArticleCarrierMap e.val W.rho W.delta W.rho_pos W.delta_pos
    W.rho_eq W.delta_small W.gamma 0 W.chart W.level_closed
  let qr : CostaPhysicalHoleCarrier e.val := ⟨r.val,r.property.2⟩
  change (⟨p.val,p.property.2⟩ : CostaPhysicalHoleCarrier e.val) = P 0 at hcenter
  have hball : dist qr (P 0) < e.val * W.rho / (2048 * Real.pi) := by
    rw [hrho, ← hcenter]
    exact hrball
  have hquarter0 := costaActualGTChartAssembly_quarter_boundary_ball H e.val e.property.1 K.alpha u.val 0 K W
  obtain ⟨z,hz,hmap⟩ := hquarter0 qr hball
  have hreal0 := hreal z hz
  obtain ⟨r',hproj,hsection⟩ := hreal0
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun x hx =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hx).1)
  have hzouter : costaGTSpatialDilation (1/4) z ∈ costaGTOuterHalfSquare :=
    hsub (costaGTQuarterDilation_outer_to_quarter (hsub hz))
  have hmapVal := congrArg Subtype.val hmap
  simp only [qr, costaGTPhysicalArticleCarrierMap, dite_eq_left hzouter] at hmapVal
  have hr'eq : r' = r := by
    apply Subtype.ext
    change r'.val = costaTorusProjection (costaGTPhysicalArticleMap W.gamma 0 e.val W.rho W.chart
      (costaGTSpatialDilation (1/4) z)) at hproj
    exact hproj.trans hmapVal
  subst r'
  exact ⟨z,hz,hsection.symm⟩

end SteklovLean.Costa
