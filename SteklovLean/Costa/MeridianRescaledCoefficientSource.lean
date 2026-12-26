module

public import SteklovLean.Costa.MeridianRescaledPrincipalAllOrders
public import SteklovLean.Costa.MeridianRescaledSourceAllOrders

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- The actual rescaled principal matrix and source share the same finite Hölder regularity. -/
theorem costaActualGTChart_rescaledPrincipalSource_CnHolder
    (j : ℕ) (r : ℝ) (hr : r ≠ 0) (n : ℕ)
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (s : ℝ) (hs : 0 < s)
    (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (Kp : CostaGTFlatObliqueControls) (P₀ : CostaGTFlatObliqueProblem Kp)
    (Kq : CostaGTFlatObliqueControls) (Q : CostaGTFlatObliqueProblem Kq)
    (hαq : Kq.alpha = K.alpha)
    (hsolQ : let d := costaGTSpatialDilation (1/4); Q.solution = fun z => W.problem.solution (d^[j] z))
    (hgradQ : let d := costaGTSpatialDilation (1/4); ∀ z ∈ costaGTOuterHalfSquare,
      ∀ w : CostaGTPlane, Q.solutionGradient z w = r * W.problem.solutionGradient (d^[j] z) w)
    (C : ℝ≥0)
    (hf : ContDiffOn ℝ (n+1) (fun q => Q.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hthird : HolderOnWith C Kq.alpha
      (iteratedFDerivWithin ℝ (n+1) (fun q => Q.solution (costaGTSpatialDilation (1/4) q))
        costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (ha11 : Q.a11 = P₀.a11 ∘ (costaGTSpatialDilation (1/4))^[j])
    (ha12 : Q.a12 = P₀.a12 ∘ (costaGTSpatialDilation (1/4))^[j])
    (ha22 : Q.a22 = P₀.a22 ∘ (costaGTSpatialDilation (1/4))^[j])
    (hscaled : let d := costaGTSpatialDilation (1/4);
      Q.source = fun z => r^2 * P₀.source (d^[j] z))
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
    (let A := fun q => (Q.a11 (d q),Q.a12 (d q),Q.a22 (d q));
      ContDiffOn ℝ n A costaGTQuarterHalfSquare ∧ ∃ M : ℝ≥0,
        HolderOnWith M Kq.alpha (iteratedFDerivWithin ℝ n A costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
    (let f := fun q => Q.source (d q); ContDiffOn ℝ n f costaGTQuarterHalfSquare ∧ ∃ M : ℝ≥0,
      HolderOnWith M Kq.alpha (iteratedFDerivWithin ℝ n f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) := by
  exact ⟨costaActualGTChart_rescaledPrincipal_CnHolder j r hr n H D ha s hs α K u t₀ W Kp P₀ Kq Q
      hαq hsolQ hgradQ C hf hthird ha11 ha12 ha22 hregular hmatrix,
    costaActualGTChart_rescaledSource_CnHolder j r hr n H D ha s hs α K u t₀ W Kp P₀ Kq Q
      hαq hsolQ hgradQ C hf hthird hscaled hregular hinv hsource⟩

end SteklovLean.Costa
