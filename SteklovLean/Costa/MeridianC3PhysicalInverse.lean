module

public import SteklovLean.Costa.MeridianC3BoundaryNeighborhood

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Manifold Filter
open scoped NNReal Manifold ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- Near the center, the true physical closed carrier is exactly the
below-boundary side of the actual flattening coordinates. -/
theorem costaActualGTChartAssembly_closedLift_iff_near_center
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (t₀ : ℝ) (K : CostaGTFlatObliqueControls)
    (W : CostaActualGTChartAssembly H ε hε α u t₀ K)
    (p : CostaGTPlane) (hp : ‖p‖ < 1 / 512) :
    costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart p ∈ costaPhysicalHoleClosedLift ε ↔ p.2 ≤ 0 := by
  have hp1 : |p.1| ≤ 1 / 512 := (norm_fst_le p).trans (le_of_lt hp)
  have hp2 : |p.2| ≤ 1 / 512 := (norm_snd_le p).trans (le_of_lt hp)
  have hxabs : |W.rho * p.1| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos W.rho_pos]
    calc
      W.rho * |p.1| ≤ (1 / 8) * (1 / 512) :=
        mul_le_mul W.rho_le hp1 (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 32 := by norm_num
  have hx : W.rho * p.1 ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) := abs_le.mp hxabs
  have hstrip : |(W.rho * p.2 + W.chart.graphFunction (W.rho * p.1)) -
      W.chart.graphFunction (W.rho * p.1)| ≤ W.delta := by
    rw [show (W.rho * p.2 + W.chart.graphFunction (W.rho * p.1)) -
      W.chart.graphFunction (W.rho * p.1) = W.rho * p.2 by ring,
      abs_mul, abs_of_pos W.rho_pos, W.rho_eq]
    calc
      16 * W.delta * |p.2| ≤ 16 * W.delta * (1 / 512) :=
        mul_le_mul_of_nonneg_left hp2 (mul_nonneg (by norm_num) W.delta_pos.le)
      _ ≤ W.delta := by nlinarith [W.delta_pos]
  have hs := W.level_closed (W.rho * p.1) hx _ hstrip
  have hside : W.rho * p.2 + W.chart.graphFunction (W.rho * p.1) ≤
      W.chart.graphFunction (W.rho * p.1) ↔ p.2 ≤ 0 := by
    constructor <;> intro h <;> nlinarith [W.rho_pos]
  change ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
    (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart p) ↔ p.2 ≤ 0
  simpa [costaGTPhysicalArticleMap, costaArticleGraphAffineMap] using hs.trans hside

/-- C³ regularity of a section in the actual quarter chart transfers to the
physical closed carrier at the boundary center through a smooth inverse. -/
theorem costaActualGTChartAssembly_contDiffWithinAt_of_section
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (t₀ : ℝ) (K : CostaGTFlatObliqueControls)
    (W : CostaActualGTChartAssembly H ε hε α u t₀ K) (f : ℂ → Space)
    (hf : ContDiffOn ℝ 3 (fun q => f (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart
      (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare) :
    ContDiffWithinAt ℝ 3 f (costaPhysicalHoleClosedLift ε)
      (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart 0) := by
  let ψ := costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart
  have houter : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
    change (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧ (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
    norm_num
  have hquarter : (0 : CostaGTPlane) ∈ costaGTQuarterHalfSquare := by
    change (0 : ℝ) ∈ Icc (-(1 / 128 : ℝ)) (1 / 128) ∧ (0 : ℝ) ∈ Icc (-(1 / 128 : ℝ)) 0
    norm_num
  have hψ : ContDiffAt ℝ ∞ ψ 0 :=
    costaGTPhysicalArticleMap_contDiffAt_smooth ε W.rho W.rho_pos W.rho_le W.gamma t₀ W.chart 0 houter
  let L := costaGTPhysicalArticleMap_fderivEquiv ε hε W.rho W.rho_pos W.rho_le
    W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound 0 houter
  have hderiv : HasFDerivAt ψ (L : CostaGTPlane →L[ℝ] ℂ) 0 := by
    change HasFDerivAt ψ (fderiv ℝ ψ 0) 0
    exact (hψ.differentiableAt (by simp)).hasFDerivAt
  let g : ℂ → CostaGTPlane := hψ.localInverse hderiv (by simp)
  have hg : ContDiffAt ℝ ∞ g (ψ 0) := hψ.to_localInverse hderiv (by simp)
  have hg0 : g (ψ 0) = 0 := hψ.localInverse_apply_image hderiv (by simp)
  have hright : ∀ᶠ z : ℂ in 𝓝 (ψ 0), ψ (g z) = z := by
    have hs := hψ.hasStrictFDerivAt' hderiv (by simp)
    have hh := hs.eventually_right_inverse
    simpa [g, ContDiffAt.localInverse] using hh
  have hsmall : ∀ᶠ z : ℂ in 𝓝 (ψ 0), ‖g z‖ < 1 / 512 := by
    have h := hg.continuousAt.eventually (Metric.ball_mem_nhds (g (ψ 0)) (show (0 : ℝ) < 1 / 512 by norm_num))
    filter_upwards [h] with z hz
    simpa [Metric.mem_ball, dist_eq_norm, hg0] using hz
  let j : ℂ → CostaGTPlane := fun z => (4 : ℝ) • g z
  have hj0 : j (ψ 0) = 0 := by simp [j,hg0]
  have hj : ContDiffWithinAt ℝ 3 j (costaPhysicalHoleClosedLift ε) (ψ 0) := by
    exact ((hg.of_le (by simp)).const_smul (4 : ℝ)).contDiffWithinAt
  have hmaps : j ⁻¹' costaGTQuarterHalfSquare ∈ 𝓝[costaPhysicalHoleClosedLift ε] (ψ 0) := by
    filter_upwards [hright.filter_mono nhdsWithin_le_nhds, hsmall.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hzright hzsmall hzclosed
    have hzside : (g z).2 ≤ 0 := by
      apply (costaActualGTChartAssembly_closedLift_iff_near_center H ε hε α u t₀ K W (g z) hzsmall).mp
      simpa only [ψ, hzright] using hzclosed
    have hp1 : |(g z).1| < 1 / 512 := (norm_fst_le (g z)).trans_lt hzsmall
    have hp2 : |(g z).2| < 1 / 512 := (norm_snd_le (g z)).trans_lt hzsmall
    have hp1' := abs_lt.mp hp1
    have hp2' := abs_lt.mp hp2
    change (4 * (g z).1 ∈ Icc (-(1 / 128 : ℝ)) (1 / 128)) ∧
      (4 * (g z).2 ∈ Icc (-(1 / 128 : ℝ)) 0)
    constructor <;> constructor <;> linarith
  have hcomp := (hf 0 hquarter).comp_of_preimage_mem_nhdsWithin_of_eq (ψ 0) hj hmaps hj0
  have heq : (fun z => f (ψ (costaGTSpatialDilation (1/4) (j z)))) =ᶠ[𝓝[costaPhysicalHoleClosedLift ε] (ψ 0)] f := by
    filter_upwards [hright.filter_mono nhdsWithin_le_nhds] with z hz
    have hjz : costaGTSpatialDilation (1/4) (j z) = g z := by
      dsimp [costaGTSpatialDilation,j]
      rw [smul_smul]
      norm_num
    simp only [hjz,hz]
  have heq0 : f (ψ (costaGTSpatialDilation (1/4) (j (ψ 0)))) = f (ψ 0) := by
    simp [j,hg0,costaGTSpatialDilation]
  exact hcomp.congr_of_eventuallyEq heq.symm heq0.symm

/-- A smooth local lift of the parameter torus transfers closed-carrier
regularity to the actual exterior manifold, provided the two readings agree. -/
theorem costaRegularExterior_contMDiffAt_of_physicalLift
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hr : ε < costaExteriorAtlasRadius H)
    (F : CostaParameterTorus → Space) (f : ℂ → Space)
    (p : costaRegularExteriorSet ε) (z₀ : ℂ) (hz₀ : costaTorusProjection z₀ = p.val)
    (hf : ContDiffWithinAt ℝ 3 f (costaPhysicalHoleClosedLift ε) z₀)
    (heq : ∀ z ∈ costaPhysicalHoleClosedLift ε, f z = F (costaTorusProjection z)) :
    letI := costaExteriorChartedSpace H ε hε hr
    letI := costaExteriorChartedSpace_isManifold H ε hε hr
    ContMDiffAt SurfaceModel 𝓘(ℝ, Space) 3 (fun q : costaRegularExteriorSet ε => F q.val) p := by
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  obtain ⟨c,hz,hc⟩ := isLocalHomeomorph_costaTorusProjection z₀
  have hcproj : (c : ℂ → CostaParameterTorus) = costaTorusProjection := hc.symm
  have hpTarget : p.val ∈ c.target := by
    have h := c.map_source hz
    simpa only [hcproj,hz₀] using h
  have hbase : c.symm p.val = z₀ := by
    rw [← hz₀, ← hcproj]
    exact c.left_inv hz
  have hL : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm p.val :=
    contMDiffAt_costa_cover_inverse c hcproj p.val hpTarget
  have hinc := (costaChallenge_exterior_inclusion_smooth H ε hr hε p).of_le
    (show (3 : WithTop ℕ∞) ≤ ∞ by norm_num)
  let g : costaRegularExteriorSet ε → ℂ := fun q => c.symm q.val
  have hg : ContMDiffAt SurfaceModel 𝓘(ℝ, ℂ) 3 g p := (hL.of_le (by norm_num)).comp p hinc
  let U : Set (costaRegularExteriorSet ε) := {q | q.val ∈ c.target}
  have hU : U ∈ 𝓝 p := (c.open_target.preimage continuous_subtype_val).mem_nhds hpTarget
  have hmap : MapsTo g U (costaPhysicalHoleClosedLift ε) := by
    intro q hq
    change costaTorusProjection (c.symm q.val) ∈ costaPhysicalHoleDomain ε
    rw [← hcproj, c.right_inv hq]
    exact q.property.2
  have hc3 := (hf.contMDiffWithinAt.comp_of_eq hg.contMDiffWithinAt hmap hbase)
  have hlocal := hc3.contMDiffAt hU
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [hU] with q hq
  change F q.val = f (c.symm q.val)
  have hz : c.symm q.val ∈ costaPhysicalHoleClosedLift ε := hmap hq
  rw [heq _ hz]
  rw [← hcproj,c.right_inv hq]

/-- The physical section is exactly the zero-extended global deformation on
all points of the closed carrier. -/
theorem costaArticleClosedSection_eq_globalDeformation
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α) (D : CostaBackground)
    (z : ℂ) (hz : z ∈ costaPhysicalHoleClosedLift ε) :
    ε⁻¹ • costaArticleSectionKernel D (z,
      openLiftReading (costaPhysicalHoleClosedLift ε) (costaPhysicalHoleClosedReading ε)
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H ε) u.val.1) z) =
    ε⁻¹ • D.deform (costaChallengeWeightedValue H ε hε α u) (costaTorusProjection z) := by
  have hread := openLiftReading_mem (costaPhysicalHoleClosedLift ε) (costaPhysicalHoleClosedReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H ε) u.val.1) ⟨z,hz⟩
  change openLiftReading (costaPhysicalHoleClosedLift ε) (costaPhysicalHoleClosedReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H ε) u.val.1) z =
      costaPhysicalHoleWeightedSourceValue H ε hε α u (costaPhysicalHoleClosedReading ε ⟨z,hz⟩) at hread
  have hv : costaChallengeWeightedValue H ε hε α u (costaTorusProjection z) =
      costaPhysicalHoleWeightedSourceValue H ε hε α u (costaPhysicalHoleClosedReading ε ⟨z,hz⟩) := by
    unfold costaChallengeWeightedValue
    split
    · rfl
    · rename_i hn
      exact (hn hz).elim
  change ε⁻¹ • D.flow
    (openLiftReading (costaPhysicalHoleClosedLift ε) (costaPhysicalHoleClosedReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H ε) u.val.1) z /
      D.theta (costaSquareProjection z)) (D.position (costaSquareProjection z)) =
    ε⁻¹ • D.flow (costaChallengeWeightedValue H ε hε α u (costaTorusProjection z) /
      D.theta (costaSquareProjection z)) (D.position (costaSquareProjection z))
  rw [hread,hv]

/-- The constructed C² solution has C³ physical closed-carrier readings
at every boundary center, with quantitative neighborhood coverage. -/
theorem costaArticle_constructed_C2_geometry_with_C3_physicalBoundary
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
          ContDiffWithinAt ℝ 3 (fun z =>
            e.val⁻¹ • costaArticleSectionKernel D (z,
              openLiftReading (costaPhysicalHoleClosedLift e.val) (costaPhysicalHoleClosedReading e.val)
                (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H e.val) u.val.val.1) z))
            (costaPhysicalHoleClosedLift e.val)
            (costaGTPhysicalArticleMap W.gamma 0 e.val W.rho W.chart 0) ∧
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
  have hresult0 := costaArticle_constructed_C2_geometry_with_C3_boundaryNeighborhoods H α hp hl D ha he N I O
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
  obtain ⟨W,hcenter,hrho,hcenterX,hC3,hreal,hcover⟩ := hchart0
  have hphysical := costaActualGTChartAssembly_contDiffWithinAt_of_section H e.val e.property.1 K.alpha u.val 0 K W
    (fun z => e.val⁻¹ • costaArticleSectionKernel D (z,
      openLiftReading (costaPhysicalHoleClosedLift e.val) (costaPhysicalHoleClosedReading e.val)
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H e.val) u.val.val.1) z)) hC3
  exact ⟨W,hcenter,hrho,hcenterX,hC3,hphysical,hreal,hcover⟩

/-- The constructed global free-boundary surface is C³, including its
boundary; interior smoothness and the exact free-boundary geometry persist. -/
theorem costaArticle_constructed_C3_free_boundary_geometry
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
          ContDiffWithinAt ℝ 3 (fun z =>
            e.val⁻¹ • costaArticleSectionKernel D (z,
              openLiftReading (costaPhysicalHoleClosedLift e.val) (costaPhysicalHoleClosedReading e.val)
                (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H e.val) u.val.val.1) z))
            (costaPhysicalHoleClosedLift e.val)
            (costaGTPhysicalArticleMap W.gamma 0 e.val W.rho W.chart 0) ∧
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
  have hresult0 := costaArticle_constructed_C2_geometry_with_C3_physicalBoundary H α hp hl D ha he N I O
  obtain ⟨δ,M,ρ₀,hδ,hM,hρ₀,K,hKα,hresult⟩ := hresult0
  refine ⟨δ,M,ρ₀,hδ,hM,hρ₀,K,hKα,?_⟩
  intro e he' hr
  letI := costaExteriorChartedSpace H e.val e.property.1 hr
  letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
  have hselected := hresult e he' hr
  obtain ⟨u,hu,heq,hbc,hgeo,hcharts⟩ := hselected
  let X := costaChallengeWeightedSurface H e.val e.property.1 K.alpha u.val D ∘
    costaRegularExteriorHomeomorph H e.val (hr.trans_le (costaExteriorAtlasRadius_le H))
  obtain ⟨hemb,hsym,hC2,hinj,hext,hbound,htrace,htangent⟩ := hgeo
  have hC3 : ContMDiff SurfaceModel 𝓘(ℝ, Space) 3 X := by
    intro p
    by_cases hb : SurfaceModel.IsBoundaryPoint p
    · have hchart0 := hcharts p hb
      obtain ⟨W,hcenter,hrho,hcenterX,hchartC3,hphysical,hreal,hcover⟩ := hchart0
      have houter : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
        change (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧ (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
        norm_num
      have hcenterVal := congrArg Subtype.val hcenter
      simp only [costaGTPhysicalArticleCarrierMap, dite_eq_left houter] at hcenterVal
      have hproj : costaTorusProjection (costaGTPhysicalArticleMap W.gamma 0 e.val W.rho W.chart 0) = p.val :=
        hcenterVal.symm
      have hregular0 := costaRegularExterior_contMDiffAt_of_physicalLift H e.val e.property.1 hr
        (fun q => e.val⁻¹ • D.deform (costaChallengeWeightedValue H e.val e.property.1 K.alpha u.val) q)
        (fun z => e.val⁻¹ • costaArticleSectionKernel D (z,
          openLiftReading (costaPhysicalHoleClosedLift e.val) (costaPhysicalHoleClosedReading e.val)
            (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H e.val) u.val.val.1) z))
        p _ hproj hphysical (costaArticleClosedSection_eq_globalDeformation H e.val e.property.1 K.alpha u.val D)
      exact hregular0
    · have hi : SurfaceModel.IsInteriorPoint p := (SurfaceModel.isInteriorPoint_iff_not_isBoundaryPoint p).mpr hb
      let c := chartAt (EuclideanHalfSpace 2) p
      have hc : c ∈ IsManifold.maximalAtlas SurfaceModel ∞ (costaRegularExteriorSet e.val) :=
        IsManifold.chart_mem_maximalAtlas p
      have hpc : p ∈ c.source := mem_chart_source _ _
      have hsmooth := (htrace c hc p hpc).2 hi
      apply contMDiffAt_iff_source.mpr
      exact ((hsmooth.of_le (by norm_num)).contDiffWithinAt).contMDiffWithinAt
  exact ⟨u,hu,heq,hbc,⟨hemb,hsym,hC3,hinj,hext,hbound,htrace,htangent⟩,hcharts⟩

end SteklovLean.Costa
