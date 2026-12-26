module

public import SteklovLean.Costa.BoundedInverseHolder
public import SteklovLean.Costa.MeridianChartKernelOneSidedJet
public import SteklovLean.Costa.MeridianChartNormalizedLower

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter
open scoped NNReal ENNReal ContDiff Topology RealInnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8

/-- The three actual kernel fields used by the normalized source have a
joint one-sided first jet. Invertibility is derived uniformly for small
weighted sources; it is not imposed as an extra chart hypothesis. -/
theorem costaActualGTChart_kernelSourceInputs_oneSidedHolderJet_uniform
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ δ > 0, ∃ e > 0, ∀ s (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α), ‖u‖ ≤ δ →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      let T := fun z => fderiv ℝ (costaArticleSectionKernel D) (ψ z,s*W.problem.solution z)
      let F := fun z => (T z, s • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D))
        (ψ z,s*W.problem.solution z), (T z).inverse)
      ∃ A B : ℝ≥0, ∃ DF : CostaGTPlane → CostaGTPlane →L[ℝ]
          ((ℂ × ℝ →L[ℝ] Space) × (ℂ × ℝ →L[ℝ] (ℂ × ℝ →L[ℝ] Space)) ×
            (Space →L[ℝ] ℂ × ℝ)),
        ContinuousOn F costaGTOuterHalfSquare ∧ ContinuousOn DF costaGTOuterHalfSquare ∧
        HolderOnWith A α F costaGTInnerHalfSquare ∧ HolderOnWith B α DF costaGTInnerHalfSquare ∧
        ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt F (DF z) z := by
  obtain ⟨eJ,heJ,hJ⟩ := costaActualGTChart_kernelDifferentials_oneSidedHolderJet_uniform H D ha α hα hα1 K
  obtain ⟨M,hM,C,δ,hδ,eV,heV,hV⟩ := costaActualGTChart_kernelDifferential_inverse_holder H D ha α hα1 K
  refine ⟨δ,hδ,min eJ eV,lt_min heJ heV,?_⟩
  intro s hs hse u hu t₀ W ψ T F
  obtain ⟨A,B,DJ,hJcont,hDJcont,hJholder,hDJholder,hJder⟩ :=
    hJ s hs (hse.trans_le (min_le_left _ _)) u t₀ W
  have hinv := (hV s hs (hse.trans_le (min_le_right _ _)) u hu t₀ W).1
  let J := fun z => (T z, s • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D))
    (ψ z,s*W.problem.solution z))
  let Φ := fun p : (ℂ × ℝ →L[ℝ] Space) × (ℂ × ℝ →L[ℝ] (ℂ × ℝ →L[ℝ] Space)) =>
    (p.1,p.2,p.1.inverse)
  have hΦ : ∀ z ∈ costaGTOuterHalfSquare, ContDiffAt ℝ ∞ Φ (J z) := by
    intro z hz
    have hi : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse :
        (ℂ × ℝ →L[ℝ] Space) → (Space →L[ℝ] ℂ × ℝ)) (T z) :=
      (hinv z hz).1.contDiffAt_map_inverse
    exact contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (hi.comp (J z) contDiffAt_fst))
  obtain ⟨C0,C1,G,hcont,hholder,hGcont,hGholder,hGder,hform⟩ :=
    costaGT_localSmoothComposition_innerHolderJet α A B hα J DJ hJcont hDJcont
      hJholder hDJholder hJder Φ hΦ
  exact ⟨C0,C1,G,hcont,hGcont,hholder,hGholder,hGder⟩

/-- The actual nonlinear source inherits a one-sided inner Hölder first jet
from the physical gradient and acceleration jets. All kernel fields, including
the inverse differential, are constructed on the actual small chart. -/
theorem costaActualGTChart_source_oneSidedJet_of_gradientAccelerationJets
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ δ > 0, ∃ e > 0, ∀ s (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α), ‖u‖ ≤ δ →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K),
    ∀ (G : CostaGTPlane → ℂ →L[ℝ] ℝ)
    (U : CostaGTPlane → ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (hG : ∀ z (hz : z ∈ costaGTOuterHalfSquare),
      G z = costaGTPhysicalGradientFromJet s
        (costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
          W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz)
        (W.problem.solutionGradient z))
    (hU : ∀ z (hz : z ∈ costaGTOuterHalfSquare),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz
      U z = costaGTNormalizedAccelerationHessian ((s*W.rho) • E.symm.toContinuousLinearMap)
        (s⁻¹ • iteratedFDeriv ℝ 2 ψ z)
        (costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient z)))
    (Kq : CostaGTFlatObliqueControls) (Q : CostaGTFlatObliqueProblem Kq)
    (hQ : ∀ z (hz : z ∈ costaGTOuterHalfSquare),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz
      Q.source z = -(s*W.rho^2) * costaGTChartHeightOperator s E (iteratedFDeriv ℝ 2 ψ z)
        (costaArticleSectionKernel D) (ψ z,s*W.problem.solution z) (W.problem.solutionGradient z) 0),
    ∀ (A B : ℝ≥0) (DGU : CostaGTPlane → CostaGTPlane →L[ℝ]
        ((ℂ →L[ℝ] ℝ) × (ℂ →L[ℝ] ℂ →L[ℝ] ℝ))),
      ContinuousOn (fun z => (G z,U z)) costaGTOuterHalfSquare →
      ContinuousOn DGU costaGTOuterHalfSquare →
      HolderOnWith A α (fun z => (G z,U z)) costaGTInnerHalfSquare →
      HolderOnWith B α DGU costaGTInnerHalfSquare →
      (∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt (fun z => (G z,U z)) (DGU z) z) →
      ∃ C : ℝ≥0, ∃ Dsource : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ,
        ContinuousOn Q.source costaGTOuterHalfSquare ∧ ContinuousOn Dsource costaGTOuterHalfSquare ∧
        HolderOnWith C α Dsource costaGTInnerHalfSquare ∧
        ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt Q.source (Dsource z) z := by
  obtain ⟨δ,hδ,e,he,hkernel⟩ := costaActualGTChart_kernelSourceInputs_oneSidedHolderJet_uniform H D ha α hα hα1 K
  refine ⟨δ,hδ,e,he,?_⟩
  intro s hs hse u hu t₀ W G U hG hU Kq Q hQ A B DGU hGUcont hDGUcont hGU hDGU hGUder
  let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
  let T := fun z => fderiv ℝ (costaArticleSectionKernel D) (ψ z,s*W.problem.solution z)
  let F := fun z => (T z, s • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D))
    (ψ z,s*W.problem.solution z), (T z).inverse)
  obtain ⟨AK,BK,DF,hFcont,hDFcont,hF,hDF,hFder⟩ := hkernel s hs hse u hu t₀ W
  obtain ⟨C,DJ,hJcont,hDJcont,hJ,hDJ,hJder⟩ :=
    costaGT_oneSidedInnerHolderJet_pair α AK A BK B F (fun z => (G z,U z)) DF DGU
      hFcont hGUcont hDFcont hDGUcont hF hGU hDF hDGU hFder hGUder
  let P := ((ℂ × ℝ →L[ℝ] Space) × (ℂ × ℝ →L[ℝ] (ℂ × ℝ →L[ℝ] Space)) ×
    (Space →L[ℝ] ℂ × ℝ)) × ((ℂ →L[ℝ] ℝ) × (ℂ →L[ℝ] ℂ →L[ℝ] ℝ))
  let J : CostaGTPlane → P := fun z => (F z,(G z,U z))
  let Φ : P → ℝ := fun p => -costaGTNormalizedHeightFromJets W.rho p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2
  have hΦ : ContDiff ℝ ∞ Φ := by
    let Ψ : P → CostaGTNormalizedHeightInputs := fun p => (W.rho,p.1.1,p.1.2.1,p.1.2.2,p.2.1,p.2.2)
    have hΨ : ContDiff ℝ ∞ Ψ := by
      exact contDiff_const.prodMk (contDiff_fst.fst.prodMk
        (contDiff_fst.snd.fst.prodMk (contDiff_fst.snd.snd.prodMk
          (contDiff_snd.fst.prodMk contDiff_snd.snd))))
    exact (costaGTNormalizedHeightFromJets_contDiff.comp hΨ).neg
  obtain ⟨C0,C1,Dq,hq,hqh,hDq,hDqh,hqder,hform⟩ :=
    costaGT_localSmoothComposition_innerHolderJet α (max AK A) C hα J DJ hJcont hDJcont hJ hDJ hJder Φ
      (by intro z hz; exact hΦ.contDiffAt)
  have heq : Set.EqOn Q.source (Φ ∘ J) costaGTOuterHalfSquare := by
    intro z hz
    have hh := costaGTNormalizedZeroHessianSource_eq_operator s W.rho hs.ne'
      (costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz)
      (W.problem.solutionGradient z) (iteratedFDeriv ℝ 2 ψ z)
      (costaArticleSectionKernel D) (ψ z,s*W.problem.solution z)
    have hg := hG z hz
    have hu := hU z hz
    dsimp only at hg hu hh ⊢
    change Q.source z = -costaGTNormalizedHeightFromJets W.rho (T z) _ (T z).inverse (G z) (U z)
    rw [hg,hu]
    change Q.source z = -costaGTNormalizedZeroHessianSource W.rho _ _ _ _ _ _
    rw [hh,hQ z hz]
    ring
  exact costaGT_oneSidedInnerHolderJet_linearReading α C1 (Φ ∘ J) Dq hq hDq hDqh hqder
    (ContinuousLinearMap.id ℝ ℝ) Q.source (by intro z hz; exact heq hz)

end SteklovLean.Costa
