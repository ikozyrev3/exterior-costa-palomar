module

public import SteklovLean.Costa.MeridianChartKernelOneSidedJet
public import SteklovLean.Costa.MeridianChartPhysicalGradientJet
public import SteklovLean.Costa.MeridianPhysicalGradientOuterHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter
open scoped NNReal ENNReal ContDiff Topology RealInnerProductSpace
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8

/-- On every sufficiently small actual Costa chart, the three exact principal
coefficients have continuous one-sided first derivatives that are Hölder on
the inner square. Their construction uses the actual source jets and the
named first-order oblique Schauder theorem. -/
theorem costaActualGTChart_principalCoefficients_oneSidedHolderJets
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (K : CostaGTFlatObliqueControls) (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ e > 0, ∀ s (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H s hs α u t₀ K)
        (Kq : CostaGTFlatObliqueControls) (Q : CostaGTFlatObliqueProblem Kq)
        (hαq : Kq.alpha = α) (hess : Q.solutionHessian = W.problem.solutionHessian)
        (Bβ Hβ : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls Kq Q Bβ Hβ),
      (∀ z (hz : z ∈ costaGTOuterHalfSquare),
        let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
        let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
          W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz
        let P := costaGTChartSymbolFrame E (fderiv ℝ (costaArticleSectionKernel D)
          (ψ z,s*W.problem.solution z)) (costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient z))
        Q.a11 z = s^2*W.rho^2*inner ℝ P.1 P.1 ∧
        Q.a12 z = s^2*W.rho^2*inner ℝ P.1 P.2 ∧
        Q.a22 z = s^2*W.rho^2*inner ℝ P.2 P.2) →
      ∀ f ∈ [Q.a11,Q.a12,Q.a22], ∃ C : ℝ≥0,
        ∃ Df : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ,
          ContinuousOn f costaGTOuterHalfSquare ∧ ContinuousOn Df costaGTOuterHalfSquare ∧
          HolderOnWith C α Df costaGTInnerHalfSquare ∧
          ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt f (Df z) z := by
  obtain ⟨e,he,hkernel⟩ := costaActualGTChart_kernelDifferential_oneSidedHolderJet_uniform H D ha α hα hα1 K
  refine ⟨e,he,?_⟩
  intro s hs hse u t₀ W Kq Q hαq hess Bβ Hβ hP hQ
  let T := fun z => fderiv ℝ (costaArticleSectionKernel D)
    (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z,s*W.problem.solution z)
  obtain ⟨AT,BT,DT,hTcont,hDTcont,hTH,hDTH,hTder⟩ := hkernel s hs hse u t₀ W
  obtain ⟨BG,G,DG,hG,hGcont,hDGcont,hDGH,hGder⟩ :=
    costaActualGTChart_physicalGradient_oneSidedHolderJet_of_schauder H α hα hα1 K s hs u t₀ W
      O Kq Q hαq hess Bβ Hβ hP
  obtain ⟨G',hG'spec,hG'H⟩ := costaActualGTChart_physicalGradient_holder_outer H α hα1 K s hs u t₀ W
  have hsub : costaGTInnerHalfSquare ⊆ costaGTOuterHalfSquare := by
    intro z hz
    exact (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1
  have heq : Set.EqOn G G' costaGTOuterHalfSquare := by
    intro z hz
    rw [hG z hz,hG'spec z hz]
  let AG : ℝ≥0 := Real.toNNReal
    ((4 * Real.pi * (144 / Real.pi^2 + 128 / Real.pi) + 24576) * W.rho * ‖u‖)
  have hGH : HolderOnWith AG α G costaGTInnerHalfSquare := by
    intro x hx y hy
    rw [heq (hsub hx),heq (hsub hy)]
    exact hG'H x (hsub hx) y (hsub hy)
  obtain ⟨BTG,DTG,hTGcont,hDTGcont,hTGH,hDTGH,hTGder⟩ :=
    costaGT_oneSidedInnerHolderJet_pair α AT AG BT BG T G DT DG
      hTcont hGcont hDTcont hDGcont hTH hGH hDTH hDGH hTder hGder
  obtain ⟨AR,BR,R,DR,hR,hRH,hDRH,hDR⟩ :=
    costaActualGTChart_normalizedInverse_oneSidedHolderJet H α hα1 K s hs u t₀ W
  have hRder : ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt R (DR z) z := by
    intro z hz
    exact hDR z (interior_subset hz)
  obtain ⟨BJ,DJ,hJcont,hDJcont,hJH,hDJH,hJder⟩ :=
    costaGT_oneSidedInnerHolderJet_pair α AR (max AT AG) BR BTG R (fun z => (T z,G z)) DR DTG
      (hRH.continuousOn hα) hTGcont (hDRH.continuousOn hα) hDTGcont
      (hRH.mono hsub) hTGH (hDRH.mono hsub) hDTGH hRder hTGder
  exact costaActualGTChart_principalCoefficient_innerHolderJets_of_inputJets H D α hα K s hs u t₀ W
    R G (max AR (max AT AG)) BJ DJ hR hG hJcont hDJcont hJH hDJH hJder Kq Q hQ

end SteklovLean.Costa
