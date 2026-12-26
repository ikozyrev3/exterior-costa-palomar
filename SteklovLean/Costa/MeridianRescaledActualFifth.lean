module

public import SteklovLean.Costa.MeridianFifthHeightFromSecondSchauder
public import SteklovLean.Costa.MeridianRescaledActualC3Data

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- The actual article-chart height gains a fifth jet on the seven-times scaled chart. -/
theorem costaActualGTChart_sevenScaled_height_C5Holder
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (s : ℝ) (hs : 0 < s)
    (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (Kp : CostaGTFlatObliqueControls) (P₀ : CostaGTFlatObliqueProblem Kp)
    (hαp : Kp.alpha = K.alpha)
    (hsolP : P₀.solution = W.problem.solution)
    (hgradP : P₀.solutionGradient = W.problem.solutionGradient)
    (hb1 : P₀.b1 = 0) (hb2 : P₀.b2 = 0) (hc : P₀.c = 0)
    (B H0 : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls Kp P₀ B H0)
    (hβ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P₀.beta1 x ∧ ContDiffAt ℝ ∞ P₀.beta2 x)
    (hdP : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P₀.boundaryDerivative x)
    (C : ℝ≥0)
    (hf : ContDiffOn ℝ 3 (fun q => P₀.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith C Kp.alpha (iteratedFDerivWithin ℝ 3
      (fun q => P₀.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (C4 : ℝ≥0)
    (hf4 : let d := costaGTSpatialDilation (1/4); ContDiffOn ℝ 4
      (fun q => W.problem.solution (d (d (d q)))) costaGTQuarterHalfSquare)
    (hH4 : let d := costaGTSpatialDilation (1/4); HolderOnWith C4 K.alpha (iteratedFDerivWithin ℝ 4
      (fun q => W.problem.solution (d (d (d q)))) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hsmooth : ∀ z ∈ interior costaGTQuarterHalfSquare,
      ContDiffAt ℝ ∞ W.problem.solution (costaGTSpatialDilation (1/4) z))
    (hregular : ∀ z ∈ costaGTOuterHalfSquare,
      costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z ∈ costaRegularParameters ∧
      costaEuclideanCover (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z) ≠ 0)
    (hmatrix : ∀ z (hz : z ∈ costaGTOuterHalfSquare),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz
      let P := costaGTChartSymbolFrame E (fderiv ℝ (costaArticleSectionKernel D)
        (ψ z,s*W.problem.solution z)) (costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient z))
      P₀.a11 z = s^2*W.rho^2*inner ℝ P.1 P.1 ∧
      P₀.a12 z = s^2*W.rho^2*inner ℝ P.1 P.2 ∧
      P₀.a22 z = s^2*W.rho^2*inner ℝ P.2 P.2)
    (hinv : ∀ z ∈ costaGTOuterHalfSquare,
      (fderiv ℝ (costaArticleSectionKernel D)
        (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z,s*W.problem.solution z)).IsInvertible)
    (hsource : ∀ z (hz : z ∈ costaGTOuterHalfSquare),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz
      P₀.source z = -(s*W.rho^2) * costaGTChartHeightOperator s E (iteratedFDeriv ℝ 2 ψ z)
        (costaArticleSectionKernel D) (ψ z,s*W.problem.solution z) (W.problem.solutionGradient z) 0) :
    let d := costaGTSpatialDilation (1/4)
    let f := fun z => W.problem.solution (d (d (d (d (d (d (d z)))))))
    ContDiffOn ℝ 5 f costaGTQuarterHalfSquare ∧ ∃ C : ℝ≥0,
      HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 5 f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare := by
  let d := costaGTSpatialDilation (1/4)
  obtain ⟨Q,hb1Q,hb2Q,hcQ,hsolQ,hgradQ,hctrl,hβQ,⟨hdQ,CDQ,hdQH⟩,
    ⟨hfQ,CQ,hQH⟩,⟨hAQ,CAQ,hAQH⟩,⟨hsQ,CSQ,hsQH⟩,hchain⟩ :=
    costaActualGTChart_rescaledProblem_C4Holder_C3data H D ha s hs α K u t₀ W Kp P₀ hαp hsolP hgradP
      hb1 hb2 hc B H0 hP hβ hdP C hf hH C4 hf4 hH4 hregular hmatrix hinv hsource
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hsmoothQ : ∀ z ∈ interior costaGTQuarterHalfSquare, ContDiffAt ℝ ∞ Q.solution (d z) := by
    intro z hz
    have hz0 : z ∈ costaGTOuterHalfSquareInterior := interior_mono hsub hz
    have hx0 := costaGTQuarterDilation_outerInterior_to_innerInterior hz0
    have hx : d z ∈ costaGTOuterHalfSquareInterior := (costaGTInnerHalfSquareInterior_tangential_overlap 0 (by norm_num) hx0).1
    have hy : d (d z) ∈ interior costaGTQuarterHalfSquare := costaGTQuarterDilation_outerInterior_to_quarterInterior hx
    have hh := hsmooth (d (d z)) hy
    have hm : ContDiffAt ℝ ∞ (fun q => d (d q)) (d z) := by
      dsimp [d,costaGTSpatialDilation]
      fun_prop
    rw [hsolQ,hsolP]
    exact hh.comp (d z) hm
  have h5 := costaGTQuarter_fiveScaled_C5Holder_of_twoTangentialSchauder O _ Q hb1Q hb2Q hcQ B H0 hctrl hβQ
      CQ CAQ CSQ CDQ hfQ (by simpa [costaGTQuarterControls] using hQH)
      hAQ (by simpa [costaGTQuarterControls] using hAQH)
      hsQ (by simpa [costaGTQuarterControls] using hsQH)
      hdQ (by simpa [costaGTQuarterControls] using hdQH) hsmoothQ
  simpa only [hsolQ,hsolP,costaGTQuarterControls,hαp] using h5

end SteklovLean.Costa
