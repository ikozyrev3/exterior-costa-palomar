module

public import SteklovLean.Costa.MeridianActualHeightInteriorSmooth
public import SteklovLean.Costa.MeridianRescaledActualFifth

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- For small actual nonlinear solutions, interior smoothness is derived from the equation. -/
theorem costaActualGTChart_sevenScaled_C5Holder_of_nonlinearSolution
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls) :
    ∃ η > 0, ∃ ε > 0, ∀ s (hs : 0 < s), s < ε →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs K.alpha), ‖u‖ < η →
      (∀ x : costaCarrierRegularSet s,
        costaWeightedHoleJacobiContinuousOperator H s hs K.alpha u x.val +
          costaRegularCarrierResidual D H s hs K.alpha u x = 0) →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs K.alpha u t₀ K)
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
        (costaArticleSectionKernel D) (ψ z,s*W.problem.solution z) (W.problem.solutionGradient z) 0),
    let d := costaGTSpatialDilation (1/4)
    let f := fun z => W.problem.solution (d (d (d (d (d (d (d z)))))))
    ContDiffOn ℝ 5 f costaGTQuarterHalfSquare ∧ ∃ C : ℝ≥0,
      HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 5 f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare := by
  obtain ⟨η,hη,ε,hε,hsmooth⟩ := costaMeridian_actual_height_smoothInterior D ha H O K
  refine ⟨η,hη,ε,hε,?_⟩
  intro s hs hsε u hu heq t₀ W Kp P₀ hαp hsolP hgradP hb1 hb2 hc B H0 hP hβ hdP C hf hH C4 hf4 hH4
    hregular hmatrix hinv hsource
  exact costaActualGTChart_sevenScaled_height_C5Holder O H D ha s hs K.alpha K u t₀ W Kp P₀
    hαp hsolP hgradP hb1 hb2 hc B H0 hP hβ hdP C hf hH C4 hf4 hH4
    (hsmooth s hs hsε u hu heq t₀ W) hregular hmatrix hinv hsource

end SteklovLean.Costa
