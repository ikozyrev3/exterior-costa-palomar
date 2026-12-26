module

public import SteklovLean.Costa.MeridianConstructedC3Charts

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

/-- The direction of any physical hole boundary point determines the center
of every actual GT chart in that direction. This does not select a solution
or assume any regularity estimate. -/
theorem costaActualGTBoundaryPoint_direction_centers_all_charts
    (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε (hε : 0 < ε), ε < ε₀ →
      ∀ q : CostaPhysicalHoleCarrier ε, q.val ∈ frontier (costaPhysicalHoleDomain ε) →
      ∃ y : ℂ, ‖y‖ = 1 ∧ ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α)
        (K : CostaGTFlatObliqueControls) (W : CostaActualGTChartAssembly H ε hε α u 0 K),
        W.direction = y →
        q = costaGTPhysicalArticleCarrierMap ε W.rho W.delta W.rho_pos W.delta_pos
          W.rho_eq W.delta_small W.gamma 0 W.chart W.level_closed 0 := by
  obtain ⟨εB,hεB,hBoundary⟩ := costaPhysicalHoleBoundary_exists_global_article_parameter H
  obtain ⟨εR,hεR,hRoot⟩ := saddleRescaledSphereLevel_existsUnique_radial_root
  refine ⟨min εB εR,lt_min hεB hεR,?_⟩
  intro ε hε hs q hq
  have hb : ε < εB := hs.trans_le (min_le_left _ _)
  have hr : ε < εR := hs.trans_le (min_le_right _ _)
  obtain ⟨y,hy,radius,hradius,hrootBoundary,hboundaryPoint⟩ := hBoundary ε hε hb q.val hq
  obtain ⟨_rRoot,_hrRoot,hUnique⟩ := hRoot ε hε hr y hy
  refine ⟨y,hy,?_⟩
  intro α u K W hDirection
  have hrootW := W.boundaryRadius_spec 0
  rw [hDirection] at hrootW
  have hrootW' : W.boundaryRadius 0 ∈ Ioo (1 / 2) (3 / 2) ∧
      ε • W.boundaryRadius 0 • y ∈ saddleHorizontalChart.target ∧
      ‖ε • W.boundaryRadius 0 • y‖ ^ 2 +
        saddleGraphHeight (ε • W.boundaryRadius 0 • y) ^ 2 = ε ^ 2 := by
    simpa [saddleUnitCircleDirection] using hrootW
  have hrootBoundary' : radius 0 ∈ Ioo (1 / 2) (3 / 2) ∧
      ε • radius 0 • y ∈ saddleHorizontalChart.target ∧
      ‖ε • radius 0 • y‖ ^ 2 + saddleGraphHeight (ε • radius 0 • y) ^ 2 = ε ^ 2 := by
    simpa [saddleUnitCircleDirection] using hrootBoundary
  have hradiusEq : W.boundaryRadius 0 = radius 0 :=
    (hUnique (W.boundaryRadius 0) hrootW').trans (hUnique (radius 0) hrootBoundary').symm
  have hgamma0 : W.gamma 0 = saddleRescaledBoundaryArticleCoordinate ε radius y 0 := by
    calc
      W.gamma 0 = saddleRescaledBoundaryArticleCoordinate ε W.boundaryRadius W.direction 0 :=
        congrFun W.gamma_eq 0
      _ = saddleRescaledBoundaryArticleCoordinate ε radius y 0 := by
        unfold saddleRescaledBoundaryArticleCoordinate
        rw [hDirection, hradiusEq]
  let carrier := costaGTPhysicalArticleCarrierMap ε W.rho W.delta W.rho_pos W.delta_pos
    W.rho_eq W.delta_small W.gamma 0 W.chart W.level_closed
  have hzero : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
    change (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧ (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
    norm_num
  have hcenter : (carrier 0).val = costaTorusProjection
      (costaArticleGraphAffineMap W.gamma 0 (ε / Real.pi) omega (0 : CostaGTPlane)) := by
    simp only [carrier, costaGTPhysicalArticleCarrierMap, dite_eq_left hzero]
    rw [costaGTPhysicalArticleMap]
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add]
    rw [CostaBoundaryProjectionFlatteningChart.graph_value_center W.gamma 0 W.chart]
    rfl
  apply Subtype.ext
  calc
    q.val = costaTorusProjection (omega + ((ε / Real.pi : ℝ) : ℂ) *
        saddleRescaledBoundaryArticleCoordinate ε radius y 0) := hboundaryPoint
    _ = costaTorusProjection (omega + ((ε / Real.pi : ℝ) : ℂ) * W.gamma 0) := by rw [hgamma0]
    _ = costaTorusProjection (costaArticleGraphAffineMap W.gamma 0 (ε / Real.pi) omega
        (0 : CostaGTPlane)) := by simp [costaArticleGraphAffineMap, costaArticleGraphFrameLinearMap]
    _ = (carrier 0).val := hcenter.symm

/-- Every point of the actual hole boundary is the center of one of the
uniform C³ section charts of the constructed global solution, with the
boundary point expressed in its actual exterior manifold. -/
theorem costaArticle_constructed_C2_geometry_with_C3_covering_boundaryCharts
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
          ∀ q ∈ costaGTQuarterHalfSquare,
            let z := costaGTPhysicalArticleMap W.gamma 0 e.val W.rho W.chart (costaGTSpatialDilation (1/4) q)
            ∃ p : costaRegularExteriorSet e.val,
              (costaRegularExteriorHomeomorph H e.val (hr.trans_le (costaExteriorAtlasRadius_le H)) p).val.val =
                costaSquareProjection z ∧
              e.val⁻¹ • costaArticleSectionKernel D (z,
                openLiftReading (costaPhysicalHoleClosedLift e.val) (costaPhysicalHoleClosedReading e.val)
                  (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H e.val) u.val.val.1) z) =
                (costaChallengeWeightedSurface H e.val e.property.1 K.alpha u.val D ∘
                  costaRegularExteriorHomeomorph H e.val (hr.trans_le (costaExteriorAtlasRadius_le H))) p := by
  have hresult0 := costaArticle_constructed_C2_geometry_with_C3_boundaryCharts H α hp hl D ha he N I O
  obtain ⟨δ,M,ρ₀,hδ,hM,hρ₀,K,hKα,hresult⟩ := hresult0
  have hboundary0 := costaActualGTBoundaryPoint_direction_centers_all_charts H
  obtain ⟨δB,hδB,hboundary⟩ := hboundary0
  refine ⟨min δ (min δB (costaPhysicalHoleFrontierRadius H)),M,ρ₀,
    lt_min hδ (lt_min hδB (costaPhysicalHoleFrontierRadius_pos H)),hM,hρ₀,K,hKα,?_⟩
  intro e he' hr
  letI := costaExteriorChartedSpace H e.val e.property.1 hr
  letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
  have heδ : e.val < δ := he'.trans_le (min_le_left _ _)
  have heB : e.val < δB := (he'.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have heF : e.val < costaPhysicalHoleFrontierRadius H :=
    (he'.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hselected := hresult e heδ hr
  obtain ⟨u,hu,heq,hbc,hgeo,hcharts⟩ := hselected
  refine ⟨u,hu,heq,hbc,hgeo,?_⟩
  intro p hp
  let q : CostaPhysicalHoleCarrier e.val := ⟨p.val,p.property.2⟩
  have hnorm := (costaRegularExterior_boundary_iff H e.val e.property.1 hr heF p).mp hp
  have hlevel : costaTorusPositionNorm p.val = e.val := by
    change ‖costaEuclideanTorusMap ⟨p.val,p.property.1⟩‖ = e.val
    change ‖e.val⁻¹ • costaEuclideanTorusMap ⟨p.val,p.property.1⟩‖ = 1 at hnorm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr e.property.1)] at hnorm
    rw [← div_eq_inv_mul] at hnorm
    exact (div_eq_one_iff_eq (ne_of_gt e.property.1)).mp hnorm
  have hq : q.val ∈ frontier (costaPhysicalHoleDomain e.val) := by
    rw [costaPhysicalHoleDomain_frontier_eq_sphere H e.val e.property.1 heF]
    exact ⟨p.property.1,hlevel⟩
  have hcenter0 := hboundary e.val e.property.1 heB q hq
  obtain ⟨y,hy,hcenter⟩ := hcenter0
  have hchart0 := hcharts y hy 0
  obtain ⟨W,hdir,hrho,hC3,hreal⟩ := hchart0
  have hcenter' := hcenter K.alpha u.val K W hdir
  have hzero : (0 : CostaGTPlane) ∈ costaGTQuarterHalfSquare := by
    change (0 : ℝ) ∈ Icc (-(1 / 128 : ℝ)) (1 / 128) ∧ (0 : ℝ) ∈ Icc (-(1 / 128 : ℝ)) 0
    norm_num
  have houter : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
    change (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧ (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
    norm_num
  have hreal0 := hreal 0 hzero
  obtain ⟨p',hp',hsection⟩ := hreal0
  have hcenterVal := congrArg Subtype.val hcenter'
  simp only [q, costaGTPhysicalArticleCarrierMap, dite_eq_left houter] at hcenterVal
  have hp'eq : p' = p := by
    apply Subtype.ext
    change p'.val = costaSquareProjection (costaGTPhysicalArticleMap W.gamma 0 e.val W.rho W.chart
      (costaGTSpatialDilation (1/4) 0)) at hp'
    simp only [costaGTSpatialDilation, smul_zero] at hp'
    change p'.val = costaTorusProjection (costaGTPhysicalArticleMap W.gamma 0 e.val W.rho W.chart 0) at hp'
    exact hp'.trans hcenterVal.symm
  subst p'
  refine ⟨W,hcenter',hrho,?_,hC3,hreal⟩
  simpa [costaGTSpatialDilation] using hsection

end SteklovLean.Costa
