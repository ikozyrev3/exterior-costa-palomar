module

public import SteklovLean.Costa.MeridianArbitraryPhysicalInverse
public import SteklovLean.Costa.MeridianArbitraryScaledSection

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

/-- A selected physical chart transfers any finite height order to the surface. -/
theorem costaActualGTChart_boundary_contMDiffAt_order
    (n : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (s : ℝ) (hs : 0 < s)
    (hr : s < costaExteriorAtlasRadius H)
    (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (p : costaRegularExteriorSet s)
    (hcenter : (⟨p.val,p.property.2⟩ : CostaPhysicalHoleCarrier s) =
      costaGTPhysicalArticleCarrierMap s W.rho W.delta W.rho_pos W.delta_pos
        W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed 0)
    (hregular : ∀ z ∈ costaGTOuterHalfSquare,
      costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z ∈ costaRegularParameters ∧
      costaEuclideanCover (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z) ≠ 0)
    (hf : ContDiffOn ℝ n (fun z => W.problem.solution (costaGTSpatialDilation r z)) costaGTQuarterHalfSquare) :
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    ContMDiffAt SurfaceModel 𝓘(ℝ, Space) n
      (costaChallengeWeightedSurface H s hs α u D ∘
        costaRegularExteriorHomeomorph H s (hr.trans_le (costaExteriorAtlasRadius_le H))) p := by
  letI := costaExteriorChartedSpace H s hs hr
  letI := costaExteriorChartedSpace_isManifold H s hs hr
  have houter0 : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
    change (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧ (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
    norm_num
  have hcenterVal := congrArg Subtype.val hcenter
  simp only [costaGTPhysicalArticleCarrierMap, dite_eq_left houter0] at hcenterVal
  have hproj : costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart 0) = p.val := hcenterVal.symm
  let f : ℂ → Space := fun z => s⁻¹ • costaArticleSectionKernel D (z,
    openLiftReading (costaPhysicalHoleClosedLift s) (costaPhysicalHoleClosedReading s)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H s) u.val.1) z)
  have hsection := costaActualGTChart_scaled_section_Cn n r hr0 hr1 H D ha s hs α K u t₀ W hregular hf
  have hphys := costaActualGTChartAssembly_contDiffWithinAt_of_scaledSection n r hr0 H s hs α u t₀ K W f hsection
  exact costaRegularExterior_contMDiffAt_order_of_physicalLift n H s hs hr
    (fun q => s⁻¹ • D.deform (costaChallengeWeightedValue H s hs α u) q)
    f p _ hproj hphys (costaArticleClosedSection_eq_globalDeformation H s hs α u D)


end SteklovLean.Costa
