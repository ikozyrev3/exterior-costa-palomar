module

public import SteklovLean.Costa.MeridianArbitraryBoundaryGeometry
public import SteklovLean.Costa.MeridianFourthChartFifthUniform

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- Uniform smallness and the established fourth-order data give the fifth
height jet and smoothness of the same surface at the chart center. -/
theorem costaActualGTChart_uniform_fifthBoundaryGeometry
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls) :
    ∃ η > 0, ∃ ε > 0, ∀ s (hs : 0 < s), s < ε →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs K.alpha), ‖u‖ < η →
      (∀ x : costaCarrierRegularSet s,
        costaWeightedHoleJacobiContinuousOperator H s hs K.alpha u x.val +
          costaRegularCarrierResidual D H s hs K.alpha u x = 0) →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs K.alpha u t₀ K)
        (Kp : CostaGTFlatObliqueControls) (B : ℝ≥0),
      CostaActualFourthChartData H D s hs K.alpha K u t₀ W Kp B →
      ∀ (hr : s < costaExteriorAtlasRadius H) (p : costaRegularExteriorSet s),
      (⟨p.val,p.property.2⟩ : CostaPhysicalHoleCarrier s) =
        costaGTPhysicalArticleCarrierMap s W.rho W.delta W.rho_pos W.delta_pos
          W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed 0 →
      letI := costaExteriorChartedSpace H s hs hr
      letI := costaExteriorChartedSpace_isManifold H s hs hr
      ContMDiffAt SurfaceModel 𝓘(ℝ, Space) ∞
        (costaChallengeWeightedSurface H s hs K.alpha u D ∘
          costaRegularExteriorHomeomorph H s (hr.trans_le (costaExteriorAtlasRadius_le H))) p ∧
      (let d := costaGTSpatialDilation (1/4)
       let f := fun z => W.problem.solution (d (d (d (d (d (d (d z)))))))
       ContDiffOn ℝ 5 f costaGTQuarterHalfSquare ∧ ∃ C : ℝ≥0,
         HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 5 f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) := by
  have hbase := costaActualGTChart_sevenScaled_C5Holder_of_fourthData_uniform H D ha O K
  obtain ⟨η,hη,ε,hε,hfifth⟩ := hbase
  refine ⟨η,hη,ε,hε,?_⟩
  intro s hs hsε u hu heq t₀ W Kp B hdata hr p hcenter
  letI := costaExteriorChartedSpace H s hs hr
  letI := costaExteriorChartedSpace_isManifold H s hs hr
  obtain ⟨hreg,hall,hheight⟩ := hfifth s hs hsε u hu heq t₀ W Kp B hdata
  refine ⟨contMDiffAt_infty.mpr ?_,hheight⟩
  intro n
  obtain ⟨r,hr0,hr1,hjet⟩ := hall n
  exact costaActualGTChart_boundary_contMDiffAt_order n r hr0 hr1 H D ha s hs hr K.alpha K u t₀ W p hcenter hreg hjet

end SteklovLean.Costa
