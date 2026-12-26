module

public import SteklovLean.Costa.MeridianActualAllHeightJets

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- For small actual nonlinear solutions, fourth-order chart data imply the
seven-scale fifth jet and all finite orders on smaller charts, with chart regularity and kernel invertibility derived. -/
theorem costaActualGTChart_sevenScaled_C5Holder_of_fourthData_uniform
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
      (∀ z ∈ costaGTOuterHalfSquare,
        costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z ∈ costaRegularParameters ∧
        costaEuclideanCover (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z) ≠ 0) ∧
      (∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
        ContDiffOn ℝ n (fun z => W.problem.solution (costaGTSpatialDilation r z)) costaGTQuarterHalfSquare) ∧
      (let d := costaGTSpatialDilation (1/4)
       let f := fun z => W.problem.solution (d (d (d (d (d (d (d z)))))))
       ContDiffOn ℝ 5 f costaGTQuarterHalfSquare ∧ ∃ C : ℝ≥0,
         HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 5 f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) := by
  have hfifth0 := costaActualGTChart_sevenScaled_C5Holder_of_fourthData H D ha O K
  obtain ⟨η₁,hη₁,ε₁,hε₁,hfifth⟩ := hfifth0
  obtain ⟨η₃,hη₃,ε₃,hε₃,hsmooth⟩ := costaMeridian_actual_height_smoothInterior D ha H O K
  have hinverse0 := costaActualGTChart_kernelDifferential_inverse_holder H D ha K.alpha K.alpha_lt_one.le K
  obtain ⟨M,hM,C,η₂,hη₂,ε₂,hε₂,hinverse⟩ := hinverse0
  have hregular0 := costaSaddleCarrier_all_lifts_regular_nonzero H D
  obtain ⟨r,hr,hregular⟩ := hregular0
  let η := min η₁ η₂
  let ε := min r (min ε₁ ε₂)
  have hη : 0 < η := by dsimp [η]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨min η η₃,lt_min hη hη₃,min ε ε₃,lt_min hε hε₃,?_⟩
  intro s hs hsε' u hu' heq t₀ W Kp B hdata
  obtain ⟨hsε,hsε₃⟩ := lt_min_iff.mp hsε'
  obtain ⟨hu,hu₃⟩ := lt_min_iff.mp hu'
  have hbounds : s < r ∧ s < ε₁ ∧ s < ε₂ := by simpa [ε,lt_min_iff] using hsε
  have hubounds : ‖u‖ < η₁ ∧ ‖u‖ < η₂ := by simpa [η,lt_min_iff] using hu
  let P := costaGTPhysicalArticleCarrierMap s W.rho W.delta W.rho_pos W.delta_pos
    W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed
  have hweight := costaGTPhysicalArticleCarrierMap_center_weight_eq H s W.rho W.delta hs W.scale_lt
    W.rho_pos W.delta_pos W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed
  change costaPhysicalHoleWeight H s (P 0) = s at hweight
  have hreg (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) :
      costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z ∈ costaRegularParameters ∧
      costaEuclideanCover (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z) ≠ 0 := by
    have hball := costaActualGTChartAssembly_carrier_in_center_ball H K.alpha K s hs u t₀ W z hz
    change P z ∈ ball (P 0) (costaPhysicalHoleWeight H s (P 0)/(8*Real.pi)) at hball
    have hproj : costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z) = (P z).val := by
      simp [P,costaGTPhysicalArticleCarrierMap,hz]
    exact hregular s hs (P 0) (P z) (by simpa [hweight] using hbounds.1) hball _ hproj
  have hinv := (hinverse s hs hbounds.2.2 u hubounds.2.le t₀ W).1
  refine ⟨hreg,?_,hfifth s hs hbounds.2.1 u hubounds.1 heq t₀ W Kp B hdata hreg (fun z hz => (hinv z hz).1)⟩
  intro n
  obtain ⟨m,hjet,_⟩ := costaActualGTChart_allHeightJets H D ha O s hs K u t₀ W Kp B hdata
    (hsmooth s hs hsε₃ u hu₃ heq t₀ W) hreg (fun z hz => (hinv z hz).1) n
  refine ⟨(1/4:ℝ)^(2*m+1),by positivity,pow_le_one₀ (by norm_num) (by norm_num),?_⟩
  have he : costaGTSpatialDilation ((1/4:ℝ)^(2*m+1)) =
      (costaGTSpatialDilation (1/4))^[2*m+1] := by
    funext z
    exact (costaGTQuarter_iterate_apply _ z).symm
  rw [he]
  exact hjet.of_le (by exact_mod_cast Nat.le_add_right n 3)

end SteklovLean.Costa
