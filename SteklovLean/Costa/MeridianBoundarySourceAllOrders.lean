module

public import SteklovLean.Costa.MeridianBoundaryCoefficientInputAllOrders
public import SteklovLean.Costa.MeridianSecondJetInverse
public import SteklovLean.Costa.MeridianSecondSourceKernel

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

/-- The exact source inherits a Cⁿ,α jet from the actual solution and chart,
provided the article kernel is regular and its differential is invertible. -/
theorem costaActualGTChart_quarter_source_CnHolder
    (n : ℕ)
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (s : ℝ) (hs : 0 < s)
    (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (Kq : CostaGTFlatObliqueControls) (Q : CostaGTFlatObliqueProblem Kq)
    (hsol : Q.solution = W.problem.solution)
    (hgrad : Q.solutionGradient = W.problem.solutionGradient)
    (C : ℝ≥0)
    (hf : ContDiffOn ℝ (n+1) (fun q => Q.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hthird : HolderOnWith C Kq.alpha
      (iteratedFDerivWithin ℝ (n+1) (fun q => Q.solution (costaGTSpatialDilation (1/4) q))
        costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hregular : ∀ z ∈ costaGTOuterHalfSquare,
      costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z ∈ costaRegularParameters ∧
      costaEuclideanCover (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z) ≠ 0)
    (hinv : ∀ z ∈ costaGTOuterHalfSquare,
      (fderiv ℝ (costaArticleSectionKernel D)
        (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z,s*W.problem.solution z)).IsInvertible)
    (hsource : ∀ z (hz : z ∈ costaGTOuterHalfSquare),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz
      Q.source z = -(s*W.rho^2) * costaGTChartHeightOperator s E (iteratedFDeriv ℝ 2 ψ z)
        (costaArticleSectionKernel D) (ψ z,s*W.problem.solution z) (W.problem.solutionGradient z) 0) :
    let d := costaGTSpatialDilation (1/4)
    let F := fun q => Q.source (d q)
    ContDiffOn ℝ n F costaGTQuarterHalfSquare ∧
    ∃ M : ℝ≥0, HolderOnWith M Kq.alpha (iteratedFDerivWithin ℝ n F costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  intro d F
  let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hmap : MapsTo d costaGTQuarterHalfSquare costaGTOuterHalfSquare := by
    intro q hq
    exact hsub (costaGTQuarterDilation_outer_to_quarter (hsub hq))
  obtain ⟨R,hR,hRsmooth⟩ := costaActualGTChart_normalizedInverse_smoothRepresentative H α K s hs u t₀ W
  have hRs : ∀ q ∈ costaGTQuarterHalfSquare, ContDiffAt ℝ ∞ (fun q => R (d q)) q := by
    intro q hq
    exact (hRsmooth (d q) (hmap hq)).comp q
      ((contDiffAt_id : ContDiffAt ℝ ∞ (fun z : CostaGTPlane => z) q).const_smul (1/4:ℝ))
  obtain ⟨hRjet,CR,hRH⟩ := costaGTQuarter_smooth_CnHolder n Kq.alpha Kq.alpha_lt_one.le (fun q => R (d q)) hRs
  let A := fun q => s⁻¹ • iteratedFDeriv ℝ 2 ψ (d q)
  have hAs : ∀ q ∈ costaGTQuarterHalfSquare, ContDiffAt ℝ ∞ A q := by
    intro q hq
    have hh := costaGTPhysicalArticleMap_contDiffAt_smooth s W.rho W.rho_pos W.rho_le W.gamma t₀ W.chart (d q) (hmap hq)
    have hh2 := hh.iteratedFDeriv_right (i := 2) (m := ∞) (by simp)
    exact (hh2.comp q ((contDiffAt_id : ContDiffAt ℝ ∞ (fun z : CostaGTPlane => z) q).const_smul (1/4:ℝ))).const_smul _
  obtain ⟨hAjet,CA,hAH⟩ := costaGTQuarter_smooth_CnHolder n Kq.alpha Kq.alpha_lt_one.le A hAs
  obtain ⟨hphysical,CP,hPH⟩ := costaActualGTChart_quarter_physicalSolutionInput_CnHolder n H s hs α K u t₀ W Kq Q C hf hthird
  let P := fun q => (ψ (d q),(Q.solution (d q),Q.solutionGradient (d q)))
  obtain ⟨hAP,CAP,hAPH⟩ := costaGTQuarter_pair_CnHolder n Kq.alpha CA CP A P hAjet hphysical hAH hPH
  let J : CostaGTPlane → CostaGTSecondSourceInputs := fun q => (R (d q),A q,P q)
  obtain ⟨hJ,CJ,hJH⟩ := costaGTQuarter_pair_CnHolder n Kq.alpha CR CAP (fun q => R (d q))
    (fun q => (A q,P q)) hRjet hAP hRH hAPH
  have hΦ : ∀ q ∈ costaGTQuarterHalfSquare, ContDiffAt ℝ ∞ (costaGTSecondSourceReading D s W.rho) (J q) := by
    intro q hq
    apply costaGTSecondSourceReading_contDiffAt D ha s W.rho (J q)
    · exact (hregular (d q) (hmap hq)).1
    · exact (hregular (d q) (hmap hq)).2
    · change (fderiv ℝ (costaArticleSectionKernel D) (ψ (d q),s*Q.solution (d q))).IsInvertible
      rw [hsol]
      exact hinv (d q) (hmap hq)
  obtain ⟨hcomp,CF,hFH⟩ := costaGTQuarter_localSmoothComposition_CnHolder n Kq.alpha CJ Kq.alpha_pos
    Kq.alpha_lt_one.le J hJ hJH (costaGTSecondSourceReading D s W.rho) hΦ
  have heq : Set.EqOn F (costaGTSecondSourceReading D s W.rho ∘ J) costaGTQuarterHalfSquare := by
    intro q hq
    let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
      W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound (d q) (hmap hq)
    have hG : W.rho⁻¹ • (Q.solutionGradient (d q)).comp (R (d q)) =
        costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient (d q)) := by
      apply ContinuousLinearMap.ext
      intro x
      rw [hR (d q) (hmap hq),hgrad]
      change W.rho⁻¹ * W.problem.solutionGradient (d q) (((s*W.rho) • E.symm.toContinuousLinearMap) x) =
        s * W.problem.solutionGradient (d q) (E.symm x)
      simp only [smul_apply,map_smul,smul_eq_mul]
      field_simp [W.rho_pos.ne']
      rfl
    have hh := costaGTNormalizedZeroHessianSource_eq_operator s W.rho hs.ne' E
      (W.problem.solutionGradient (d q)) (iteratedFDeriv ℝ 2 ψ (d q))
      (costaArticleSectionKernel D) (ψ (d q),s*W.problem.solution (d q))
    change Q.source (d q) = -costaGTNormalizedHeightFromJets W.rho
      (fderiv ℝ (costaArticleSectionKernel D) (ψ (d q),s*Q.solution (d q)))
      (s • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D)) (ψ (d q),s*Q.solution (d q)))
      (fderiv ℝ (costaArticleSectionKernel D) (ψ (d q),s*Q.solution (d q))).inverse
      (W.rho⁻¹ • (Q.solutionGradient (d q)).comp (R (d q)))
      (costaGTNormalizedAccelerationHessian (R (d q)) (s⁻¹ • iteratedFDeriv ℝ 2 ψ (d q))
        (W.rho⁻¹ • (Q.solutionGradient (d q)).comp (R (d q))))
    rw [hG,hR (d q) (hmap hq),hsol]
    change Q.source (d q) = -costaGTNormalizedZeroHessianSource W.rho _ _ _ _ _ _
    rw [hh,hsource (d q) (hmap hq)]
    ring
  refine ⟨hcomp.congr heq,CF,?_⟩
  intro x hx y hy
  rw [iteratedFDerivWithin_congr heq hx n,iteratedFDerivWithin_congr heq hy n]
  exact hFH x hx y hy

end SteklovLean.Costa
