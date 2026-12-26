module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import SteklovLean.Costa.MeridianChartKernelInverseOneSidedJet
public import SteklovLean.Costa.MeridianChartPhysicalGradientJet
public import SteklovLean.Costa.MeridianPhysicalGradientOuterHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter
open scoped NNReal ENNReal ContDiff Topology RealInnerProductSpace
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8

/-- The acceleration tensor, curried as a bounded bilinear map. -/
def costaGTAccelerationCurryMap :
    (CostaGTPlane [×2]→L[ℝ] ℂ) →L[ℝ] (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℂ) :=
  ((ContinuousLinearMap.compL ℝ CostaGTPlane (CostaGTPlane [×1]→L[ℝ] ℂ)
    (CostaGTPlane →L[ℝ] ℂ))
    (continuousMultilinearCurryFin1 ℝ CostaGTPlane ℂ).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => CostaGTPlane) ℂ).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem costaGTAccelerationCurryMap_apply
    (A : CostaGTPlane [×2]→L[ℝ] ℂ) (x y : CostaGTPlane) :
    costaGTAccelerationCurryMap A x y = A ![x,y] := by
  simp [costaGTAccelerationCurryMap,continuousMultilinearCurryFin1_apply]

/-- The normalized acceleration Hessian depends smoothly on its three
independent tensor inputs. -/
theorem costaGTNormalizedAccelerationHessian_contDiff :
    ContDiff ℝ ∞ (fun p : (ℂ →L[ℝ] CostaGTPlane) ×
        (CostaGTPlane [×2]→L[ℝ] ℂ) × (ℂ →L[ℝ] ℝ) =>
      costaGTNormalizedAccelerationHessian p.1 p.2.1 p.2.2) := by
  apply contDiff_clm_apply_iff.mpr
  intro x
  apply contDiff_clm_apply_iff.mpr
  intro y
  have hR : ContDiff ℝ ∞ (fun p : (ℂ →L[ℝ] CostaGTPlane) ×
      (CostaGTPlane [×2]→L[ℝ] ℂ) × (ℂ →L[ℝ] ℝ) => p.1) := contDiff_fst
  have hA : ContDiff ℝ ∞ (fun p : (ℂ →L[ℝ] CostaGTPlane) ×
      (CostaGTPlane [×2]→L[ℝ] ℂ) × (ℂ →L[ℝ] ℝ) => costaGTAccelerationCurryMap p.2.1) :=
    costaGTAccelerationCurryMap.contDiff.comp contDiff_snd.fst
  have hG : ContDiff ℝ ∞ (fun p : (ℂ →L[ℝ] CostaGTPlane) ×
      (CostaGTPlane [×2]→L[ℝ] ℂ) × (ℂ →L[ℝ] ℝ) => p.2.2) := contDiff_snd.snd
  simpa only [costaGTNormalizedAccelerationHessian_apply,costaGTAccelerationCurryMap_apply] using
    hG.clm_apply ((hA.clm_apply (hR.clm_apply contDiff_const)).clm_apply (hR.clm_apply contDiff_const))

/-- The actual physical gradient and normalized acceleration have a joint
one-sided inner Hölder jet, using the named first-order Schauder estimate. -/
theorem costaActualGTChart_gradientAcceleration_oneSidedHolderJet
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (K : CostaGTFlatObliqueControls) (s : ℝ) (hs : 0 < s)
    (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (Kq : CostaGTFlatObliqueControls) (Q : CostaGTFlatObliqueProblem Kq)
    (hαq : Kq.alpha = α) (hess : Q.solutionHessian = W.problem.solutionHessian)
    (Bβ Hβ : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls Kq Q Bβ Hβ) :
    ∃ G : CostaGTPlane → ℂ →L[ℝ] ℝ,
    ∃ U : CostaGTPlane → ℂ →L[ℝ] ℂ →L[ℝ] ℝ,
    ∃ A B : ℝ≥0, ∃ DGU : CostaGTPlane → CostaGTPlane →L[ℝ]
        ((ℂ →L[ℝ] ℝ) × (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)),
      (∀ z (hz : z ∈ costaGTOuterHalfSquare),
        G z = costaGTPhysicalGradientFromJet s
          (costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz)
          (W.problem.solutionGradient z)) ∧
      (∀ z (hz : z ∈ costaGTOuterHalfSquare),
        let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
        let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
          W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz
        U z = costaGTNormalizedAccelerationHessian ((s*W.rho) • E.symm.toContinuousLinearMap)
          (s⁻¹ • iteratedFDeriv ℝ 2 ψ z)
          (costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient z))) ∧
      ContinuousOn (fun z => (G z,U z)) costaGTOuterHalfSquare ∧
      ContinuousOn DGU costaGTOuterHalfSquare ∧
      HolderOnWith A α (fun z => (G z,U z)) costaGTInnerHalfSquare ∧
      HolderOnWith B α DGU costaGTInnerHalfSquare ∧
      ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt (fun z => (G z,U z)) (DGU z) z := by
  obtain ⟨BG,G,DG,hG,hGcont,hDGcont,hDGH,hGder⟩ :=
    costaActualGTChart_physicalGradient_oneSidedHolderJet_of_schauder H α hα hα1 K s hs u t₀ W
      O Kq Q hαq hess Bβ Hβ hP
  obtain ⟨G',hG'spec,hG'H⟩ := costaActualGTChart_physicalGradient_holder_outer H α hα1 K s hs u t₀ W
  obtain ⟨AR,BR,R,DR,hR,hRH,hDRH,hDR⟩ :=
    costaActualGTChart_normalizedInverse_oneSidedHolderJet H α hα1 K s hs u t₀ W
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
  let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
  let A := fun z => s⁻¹ • iteratedFDeriv ℝ 2 ψ z
  have hA (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) : ContDiffAt ℝ ∞ A z := by
    exact ((costaGTPhysicalArticleMap_contDiffAt_smooth s W.rho W.rho_pos W.rho_le W.gamma t₀ W.chart z hz).iteratedFDeriv_right
      (i := 2) (m := ∞) (by simp)).const_smul _
  have hcA : ContDiffOn ℝ 1 A costaGTOuterHalfSquare := fun z hz =>
    ((hA z hz).of_le (by simp)).contDiffWithinAt
  have hcDA : ContDiffOn ℝ 1 (fderiv ℝ A) costaGTOuterHalfSquare := fun z hz =>
    ((hA z hz).fderiv_right (m := 1) (by simp)).contDiffWithinAt
  have hcompact : IsCompact costaGTOuterHalfSquare := isCompact_Icc.prod isCompact_Icc
  obtain ⟨AA,hAA⟩ := hcA.exists_lipschitzOnWith one_ne_zero costaGTOuterHalfSquare_convex hcompact
  obtain ⟨BA,hBA⟩ := hcDA.exists_lipschitzOnWith one_ne_zero costaGTOuterHalfSquare_convex hcompact
  have hdiam : ∀ x ∈ costaGTOuterHalfSquare, ∀ y ∈ costaGTOuterHalfSquare, edist x y ≤ 1 := by
    intro x hx y hy
    rw [edist_dist,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (costaGTOuterHalfSquare_diameter x hx y hy)
  have hAH : HolderOnWith AA α A costaGTOuterHalfSquare := by
    simpa using hAA.holderOnWith.of_le hdiam hα1
  have hDAH : HolderOnWith BA α (fderiv ℝ A) costaGTOuterHalfSquare := by
    simpa using hBA.holderOnWith.of_le hdiam hα1
  have hAder : ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt A (fderiv ℝ A z) z := by
    intro z hz
    exact ((hA z (interior_subset hz)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨BAG,DAG,hAGcont,hDAGcont,hAGH,hDAGH,hAGder⟩ :=
    costaGT_oneSidedInnerHolderJet_pair α AA AG BA BG A G (fderiv ℝ A) DG
      (hAH.continuousOn hα) hGcont (hDAH.continuousOn hα) hDGcont
      (hAH.mono hsub) hGH (hDAH.mono hsub) hDGH hAder hGder
  have hRder : ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt R (DR z) z := by
    intro z hz
    exact hDR z (interior_subset hz)
  obtain ⟨BJ,DJ,hJcont,hDJcont,hJH,hDJH,hJder⟩ :=
    costaGT_oneSidedInnerHolderJet_pair α AR (max AA AG) BR BAG R (fun z => (A z,G z)) DR DAG
      (hRH.continuousOn hα) hAGcont (hDRH.continuousOn hα) hDAGcont
      (hRH.mono hsub) hAGH (hDRH.mono hsub) hDAGH hRder hAGder
  let J := fun z => (R z,A z,G z)
  let Φ := fun p : (ℂ →L[ℝ] CostaGTPlane) × (CostaGTPlane [×2]→L[ℝ] ℂ) × (ℂ →L[ℝ] ℝ) =>
    (p.2.2,costaGTNormalizedAccelerationHessian p.1 p.2.1 p.2.2)
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_snd.snd.prodMk costaGTNormalizedAccelerationHessian_contDiff
  obtain ⟨C0,C1,DGU,hGUcont,hGUH,hDGUcont,hDGUH,hGUder,hform⟩ :=
    costaGT_localSmoothComposition_innerHolderJet α (max AR (max AA AG)) BJ hα J DJ
      hJcont hDJcont hJH hDJH hJder Φ (by intro z hz; exact hΦ.contDiffAt)
  let U := fun z => costaGTNormalizedAccelerationHessian (R z) (A z) (G z)
  refine ⟨G,U,C0,C1,DGU,hG,?_,hGUcont,hDGUcont,hGUH,hDGUH,hGUder⟩
  intro z hz
  dsimp [U,A,ψ]
  rw [hR z hz,hG z hz]

/-- On sufficiently small actual Costa charts, the exact nonlinear source
has a one-sided Hölder first jet. The first-order Schauder theorem and the
identity of the GT source with the actual height operator remain explicit. -/
theorem costaActualGTChart_nonlinearSource_oneSidedHolderJet
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (K : CostaGTFlatObliqueControls) (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ δ > 0, ∃ e > 0, ∀ s (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α), ‖u‖ ≤ δ →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K)
        (Kq : CostaGTFlatObliqueControls) (Q : CostaGTFlatObliqueProblem Kq)
        (hαq : Kq.alpha = α) (hess : Q.solutionHessian = W.problem.solutionHessian)
        (Bβ Hβ : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls Kq Q Bβ Hβ),
      (∀ z (hz : z ∈ costaGTOuterHalfSquare),
        let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
        let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
          W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz
        Q.source z = -(s*W.rho^2) * costaGTChartHeightOperator s E (iteratedFDeriv ℝ 2 ψ z)
          (costaArticleSectionKernel D) (ψ z,s*W.problem.solution z) (W.problem.solutionGradient z) 0) →
      ∃ C : ℝ≥0, ∃ Dsource : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ,
        ContinuousOn Q.source costaGTOuterHalfSquare ∧ ContinuousOn Dsource costaGTOuterHalfSquare ∧
        HolderOnWith C α Dsource costaGTInnerHalfSquare ∧
        ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt Q.source (Dsource z) z := by
  obtain ⟨δ,hδ,e,he,hsource⟩ :=
    costaActualGTChart_source_oneSidedJet_of_gradientAccelerationJets H D ha α hα hα1 K
  refine ⟨δ,hδ,e,he,?_⟩
  intro s hs hse u hu t₀ W Kq Q hαq hess Bβ Hβ hP hQ
  obtain ⟨G,U,A,B,DGU,hG,hU,hGUcont,hDGUcont,hGU,hDGU,hGUder⟩ :=
    costaActualGTChart_gradientAcceleration_oneSidedHolderJet H α hα hα1 K s hs u t₀ W
      O Kq Q hαq hess Bβ Hβ hP
  exact hsource s hs hse u hu t₀ W G U hG hU Kq Q hQ A B DGU
    hGUcont hDGUcont hGU hDGU hGUder

end SteklovLean.Costa
