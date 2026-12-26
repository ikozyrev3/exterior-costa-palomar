module

public import SteklovLean.Costa.MeridianRescaledCoefficientSource
public import SteklovLean.Costa.MeridianRescaledOriginalProblem
public import SteklovLean.Costa.MeridianTangentialFiniteChain

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- The existing fourth height jet supplies third-order nonlinear data for a genuine rescaled problem. -/
theorem costaActualGTChart_rescaledProblem_C4Holder_C3data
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
    ∃ Q : CostaGTFlatObliqueProblem (costaGTQuarterControls (costaGTQuarterControls Kp)),
      Q.b1 = 0 ∧ Q.b2 = 0 ∧ Q.c = 0 ∧
      Q.solution = (fun z => P₀.solution (d (d z))) ∧
      (∀ z ∈ costaGTOuterHalfSquare, ∀ w : CostaGTPlane,
        Q.solutionGradient z w = (1/16:ℝ) * P₀.solutionGradient (d (d z)) w) ∧
      CostaGTBoundaryVectorFirstOrderControls (costaGTQuarterControls (costaGTQuarterControls Kp)) Q B H0 ∧
      (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ Q.beta1 x ∧ ContDiffAt ℝ ∞ Q.beta2 x) ∧
      (ContDiffOn ℝ 3 Q.boundaryDerivative costaGTBoundaryInterval ∧ ∃ C : ℝ≥0,
        HolderOnWith C Kp.alpha (iteratedFDerivWithin ℝ 3 Q.boundaryDerivative costaGTBoundaryInterval) costaGTBoundaryInterval) ∧
      (let f := fun q => Q.solution (d q); ContDiffOn ℝ 4 f costaGTQuarterHalfSquare ∧ ∃ C : ℝ≥0,
        HolderOnWith C Kp.alpha (iteratedFDerivWithin ℝ 4 f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
      (let A := fun q => (Q.a11 (d q),Q.a12 (d q),Q.a22 (d q)); ContDiffOn ℝ 3 A costaGTQuarterHalfSquare ∧ ∃ C : ℝ≥0,
        HolderOnWith C Kp.alpha (iteratedFDerivWithin ℝ 3 A costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
      (let f := fun q => Q.source (d q); ContDiffOn ℝ 3 f costaGTQuarterHalfSquare ∧ ∃ C : ℝ≥0,
        HolderOnWith C Kp.alpha (iteratedFDerivWithin ℝ 3 f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
      CostaGTTangentialChain 2 (costaGTQuarterControls (costaGTQuarterControls Kp)) Q B H0 0 := by
  intro d
  have hcompact : IsCompact costaGTQuarterHalfSquare := isCompact_Icc.prod isCompact_Icc
  have hconv : Convex ℝ costaGTQuarterHalfSquare := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨hf2,C2,hH2⟩ := costaContDiffOn_lowerHolder_of_higher costaGTQuarterHalfSquare
    costaGTQuarter_uniqueDiffOn hcompact hconv 2 1 Kp.alpha C Kp.alpha_lt_one.le _
    (by convert hf using 1 <;> norm_num) (by simpa using hH)
  obtain ⟨Q,ha11,ha12,ha22,hb1Q,hb2Q,hcQ,hβ1Q,hβ2Q,hsolQ,hgradQ,_,hsourceQ,_,hbdQ,hctrl⟩ :=
    costaGTTwiceQuarter_rescale_original_problem Kp P₀ hb1 hb2 hc B H0 hP C2 hf2 hH2
  have hαq : (costaGTQuarterControls (costaGTQuarterControls Kp)).alpha = K.alpha := by
    simpa [costaGTQuarterControls] using hαp
  have hsolQ' : let d := costaGTSpatialDilation (1/4); Q.solution = fun z => W.problem.solution (d (d z)) := by
    simpa only [hsolP] using hsolQ
  have hgradQ' : let d := costaGTSpatialDilation (1/4); ∀ z ∈ costaGTOuterHalfSquare,
      ∀ w : CostaGTPlane, Q.solutionGradient z w = (1/16:ℝ) * W.problem.solutionGradient (d (d z)) w := by
    simpa only [hgradP] using hgradQ
  have hfQ : ContDiffOn ℝ 4 (fun q => Q.solution (d q)) costaGTQuarterHalfSquare := by
    simpa only [hsolQ'] using hf4
  have hHQ : HolderOnWith C4 (costaGTQuarterControls (costaGTQuarterControls Kp)).alpha
      (iteratedFDerivWithin ℝ 4 (fun q => Q.solution (d q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare := by
    simpa only [hsolQ',hαq] using hH4
  have hβQ := (costaGTTwiceScaledProblem_vector_regular Kp P₀ Q hβ hβ1Q hβ2Q).1
  have hdQ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ Q.boundaryDerivative x := by
    intro x hx
    have hy : (1/16:ℝ)*x ∈ costaGTBoundaryInterval := by
      change x ∈ Icc (-(1/32:ℝ)) (1/32) at hx
      change (1/16:ℝ)*x ∈ Icc (-(1/32:ℝ)) (1/32)
      constructor <;> linarith [hx.1,hx.2]
    rw [hbdQ]
    exact contDiffAt_const.mul ((hdP _ hy).comp x (contDiffAt_const.mul contDiffAt_id))
  have hbdJet := costaGTBoundary_smooth_CnHolder 3 Kp.alpha Kp.alpha_lt_one.le Q.boundaryDerivative hdQ
  have hdata := costaActualGTChart_rescaledPrincipalSource_CnHolder 2 (1/16) (by norm_num) 3 H D ha s hs α K u t₀ W Kp P₀
    _ Q hαq hsolQ' hgradQ' C4 hfQ hHQ ha11 ha12 ha22 (by norm_num; exact hsourceQ) hregular hmatrix hinv hsource
  have hjet : CostaGTTangentialJetData (costaGTQuarterControls (costaGTQuarterControls Kp)) Q B H0 2 := by
    refine ⟨hb1Q,hb2Q,hcQ,hctrl,hβQ,?_,?_,?_,?_⟩
    · exact ⟨hfQ,C4,hHQ⟩
    · convert hdata.1 using 1 <;> norm_num [d,costaGTQuarterControls]
    · convert hdata.2 using 1 <;> norm_num [d,costaGTQuarterControls]
    · convert hbdJet using 1 <;> norm_num [costaGTQuarterControls]
  have hchain := costaGTTangentialChain_of_finiteJets 2 0 _ Q B H0 (by simpa using hjet)
  refine ⟨Q,hb1Q,hb2Q,hcQ,hsolQ,hgradQ,hctrl,hβQ,hbdJet,?_,?_,?_,hchain⟩
  · exact ⟨hfQ,C4,by simpa [costaGTQuarterControls] using hHQ⟩
  · simpa [d,costaGTQuarterControls] using hdata.1
  · simpa [d,costaGTQuarterControls] using hdata.2

end SteklovLean.Costa
