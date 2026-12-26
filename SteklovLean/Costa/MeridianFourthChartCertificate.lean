module

public import SteklovLean.Costa.MeridianActualFifthFromEquation

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- Data already established on an actual chart at fourth order. -/
def CostaActualFourthChartData
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (s : ℝ) (hs : 0 < s) (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K) (Kp : CostaGTFlatObliqueControls) (B : ℝ≥0) : Prop :=
  ∃ P₀ : CostaGTFlatObliqueProblem Kp,
    Kp.alpha = K.alpha ∧ P₀.solution = W.problem.solution ∧ P₀.solutionGradient = W.problem.solutionGradient ∧
    P₀.b1 = 0 ∧ P₀.b2 = 0 ∧ P₀.c = 0 ∧ CostaGTBoundaryVectorFirstOrderControls Kp P₀ B B ∧
    (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P₀.beta1 x ∧ ContDiffAt ℝ ∞ P₀.beta2 x ∧
      ContDiffAt ℝ ∞ P₀.boundaryDerivative x) ∧
    (let d := costaGTSpatialDilation (1/4); let f := fun q => P₀.solution (d q);
      ContDiffOn ℝ 3 f costaGTQuarterHalfSquare ∧ ∃ C : ℝ≥0,
        HolderOnWith C Kp.alpha (iteratedFDerivWithin ℝ 3 f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
    (let d := costaGTSpatialDilation (1/4); let f := fun q => W.problem.solution (d (d (d q)));
      ContDiffOn ℝ 4 f costaGTQuarterHalfSquare ∧ ∃ C : ℝ≥0,
        HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 4 f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
    (∀ z (hz : z ∈ costaGTOuterHalfSquare),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz
      let V := costaGTChartSymbolFrame E (fderiv ℝ (costaArticleSectionKernel D)
        (ψ z,s*W.problem.solution z)) (costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient z))
      let F := costaGTChartHeightOperator s E (iteratedFDeriv ℝ 2 ψ z)
        (costaArticleSectionKernel D) (ψ z,s*W.problem.solution z) (W.problem.solutionGradient z)
      P₀.a11 z = s^2*W.rho^2*inner ℝ V.1 V.1 ∧
      P₀.a12 z = s^2*W.rho^2*inner ℝ V.1 V.2 ∧
      P₀.a22 z = s^2*W.rho^2*inner ℝ V.2 V.2 ∧ P₀.source z = -(s*W.rho^2)*F 0)

/-- The C⁵ step consumes only the preceding fourth-order chart data. -/
theorem costaActualGTChart_sevenScaled_C5Holder_of_fourthData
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
        costaEuclideanCover (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z) ≠ 0) →
      (∀ z ∈ costaGTOuterHalfSquare, (fderiv ℝ (costaArticleSectionKernel D)
        (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z,s*W.problem.solution z)).IsInvertible) →
      let d := costaGTSpatialDilation (1/4)
      let f := fun z => W.problem.solution (d (d (d (d (d (d (d z)))))))
      ContDiffOn ℝ 5 f costaGTQuarterHalfSquare ∧ ∃ C : ℝ≥0,
        HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 5 f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare := by
  obtain ⟨η,hη,ε,hε,hfifth⟩ := costaActualGTChart_sevenScaled_C5Holder_of_nonlinearSolution H D ha O K
  refine ⟨η,hη,ε,hε,?_⟩
  intro s hs hsε u hu heq t₀ W Kp B hdata hreg hinv
  obtain ⟨P₀,hαp,hsol,hgrad,hb1,hb2,hc,hctrl,hβ,⟨hf,C,hH⟩,⟨hf4,C4,hH4⟩,hmatrix⟩ := hdata
  have hβ' : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P₀.beta1 x ∧ ContDiffAt ℝ ∞ P₀.beta2 x :=
    fun x hx => ⟨(hβ x hx).1,(hβ x hx).2.1⟩
  have hd : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P₀.boundaryDerivative x := fun x hx => (hβ x hx).2.2
  exact hfifth s hs hsε u hu heq t₀ W Kp P₀ hαp hsol hgrad hb1 hb2 hc B B hctrl hβ' hd C hf hH C4 hf4 hH4
    hreg (by intro z hz; exact ⟨(hmatrix z hz).1,(hmatrix z hz).2.1,(hmatrix z hz).2.2.1⟩) hinv
    (by intro z hz; exact (hmatrix z hz).2.2.2)

end SteklovLean.Costa
