module

public import SteklovLean.Costa.MeridianBoundaryCoefficientInputAllOrders
public import SteklovLean.Costa.MeridianSecondJetInverse
public import SteklovLean.Costa.MeridianSecondPrincipalMatrix

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace


/-- The exact nonlinear principal matrix has a Cⁿ,α within-jet on the
quarter chart whenever the actual solution has its established Cⁿ⁺¹,α jet. -/
theorem costaActualGTChart_quarter_principalMatrix_CnHolder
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
    (hmatrix : ∀ z (hz : z ∈ costaGTOuterHalfSquare),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz
      let P := costaGTChartSymbolFrame E (fderiv ℝ (costaArticleSectionKernel D)
        (ψ z,s*W.problem.solution z)) (costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient z))
      Q.a11 z = s^2*W.rho^2*inner ℝ P.1 P.1 ∧
      Q.a12 z = s^2*W.rho^2*inner ℝ P.1 P.2 ∧
      Q.a22 z = s^2*W.rho^2*inner ℝ P.2 P.2) :
    let d := costaGTSpatialDilation (1/4)
    let A := fun q => (Q.a11 (d q),Q.a12 (d q),Q.a22 (d q))
    ContDiffOn ℝ n A costaGTQuarterHalfSquare ∧
    ∃ M : ℝ≥0, HolderOnWith M Kq.alpha (iteratedFDerivWithin ℝ n A costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  intro d A
  let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hmap : MapsTo d costaGTQuarterHalfSquare costaGTOuterHalfSquare := by
    intro q hq
    exact hsub (costaGTQuarterDilation_outer_to_quarter (hsub hq))
  have hR0 := costaActualGTChart_normalizedInverse_smoothRepresentative H α K s hs u t₀ W
  obtain ⟨R,hR,hRsmooth⟩ := hR0
  have hRs : ∀ q ∈ costaGTQuarterHalfSquare, ContDiffAt ℝ ∞ (fun q => R (d q)) q := by
    intro q hq
    exact (hRsmooth (d q) (hmap hq)).comp q
      ((contDiffAt_id : ContDiffAt ℝ ∞ (fun z : CostaGTPlane => z) q).const_smul (1/4:ℝ))
  have hRjet0 := costaGTQuarter_smooth_CnHolder n Kq.alpha Kq.alpha_lt_one.le (fun q => R (d q)) hRs
  obtain ⟨hRjet,CR,hRH⟩ := hRjet0
  have hphysical0 := costaActualGTChart_quarter_physicalSolutionInput_CnHolder n H s hs α K u t₀ W Kq Q C hf hthird
  obtain ⟨hphysical,CP,hPH⟩ := hphysical0
  let J : CostaGTPlane → CostaGTSecondPrincipalInputs := fun q =>
    (R (d q),(ψ (d q),(Q.solution (d q),Q.solutionGradient (d q))))
  have hJ0 := costaGTQuarter_pair_CnHolder n Kq.alpha CR CP (fun q => R (d q))
    (fun q => (ψ (d q),(Q.solution (d q),Q.solutionGradient (d q)))) hRjet hphysical hRH hPH
  obtain ⟨hJ,CJ,hJH⟩ := hJ0
  let Φ : CostaGTSecondPrincipalInputs → ℝ × ℝ × ℝ := fun p =>
    costaNormalizedGTMatrix p.1
      (fderiv ℝ (costaArticleSectionKernel D) (p.2.1,s*p.2.2.1))
      (W.rho⁻¹ • p.2.2.2.comp p.1)
  have hΦ (q : CostaGTPlane) (hq : q ∈ costaGTQuarterHalfSquare) : ContDiffAt ℝ ∞ Φ (J q) := by
    have hk : ContDiffAt ℝ ∞ (fderiv ℝ (costaArticleSectionKernel D))
        (ψ (d q),s*Q.solution (d q)) := by
      rw [hsol]
      exact (costaArticleSectionKernel_smooth D ha (hregular (d q) (hmap hq)).1
        (hregular (d q) (hmap hq)).2 _).fderiv_right (m := ∞) (by simp)
    have hinput : ContDiffAt ℝ ∞ (fun p : CostaGTSecondPrincipalInputs => (p.2.1,s*p.2.2.1)) (J q) :=
      contDiffAt_snd.fst.prodMk (contDiffAt_const.mul contDiffAt_snd.snd.fst)
    have hT : ContDiffAt ℝ ∞ (fun p : CostaGTSecondPrincipalInputs =>
        fderiv ℝ (costaArticleSectionKernel D) (p.2.1,s*p.2.2.1)) (J q) := hk.comp (J q) hinput
    have hG : ContDiffAt ℝ ∞ (fun p : CostaGTSecondPrincipalInputs => W.rho⁻¹ • p.2.2.2.comp p.1) (J q) := by
      exact (contDiffAt_snd.snd.snd.clm_comp contDiffAt_fst).const_smul _
    have hmatrixInput : ContDiffAt ℝ ∞ (fun p : CostaGTSecondPrincipalInputs =>
        (p.1, fderiv ℝ (costaArticleSectionKernel D) (p.2.1,s*p.2.2.1),
          W.rho⁻¹ • p.2.2.2.comp p.1)) (J q) :=
      contDiffAt_fst.prodMk (hT.prodMk hG)
    have hh := costaNormalizedGTMatrix_contDiff.contDiffAt.comp (J q) hmatrixInput
    exact hh
  have hcomp0 := costaGTQuarter_localSmoothComposition_CnHolder n Kq.alpha CJ Kq.alpha_pos Kq.alpha_lt_one.le J hJ hJH Φ hΦ
  obtain ⟨hcomp,CA,hAH⟩ := hcomp0
  have heq : Set.EqOn A (Φ ∘ J) costaGTQuarterHalfSquare := by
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
      simp only [ContinuousLinearMap.smul_apply,map_smul,smul_eq_mul]
      field_simp [W.rho_pos.ne']
      rfl
    have hmatrix' := hmatrix (d q) (hmap hq)
    have hgram := costaNormalizedGTMatrix_eq_chart_gram s W.rho E
      (fderiv ℝ (costaArticleSectionKernel D) (ψ (d q),s*W.problem.solution (d q)))
      (costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient (d q)))
    change (Q.a11 (d q),Q.a12 (d q),Q.a22 (d q)) =
      costaNormalizedGTMatrix (R (d q))
        (fderiv ℝ (costaArticleSectionKernel D) (ψ (d q),s*Q.solution (d q)))
        (W.rho⁻¹ • (Q.solutionGradient (d q)).comp (R (d q)))
    rw [hG,hR (d q) (hmap hq),hsol,hgram]
    exact Prod.ext hmatrix'.1 (Prod.ext hmatrix'.2.1 hmatrix'.2.2)
  refine ⟨hcomp.congr heq,CA,?_⟩
  intro x hx y hy
  rw [iteratedFDerivWithin_congr heq hx n,iteratedFDerivWithin_congr heq hy n]
  exact hAH x hx y hy

end SteklovLean.Costa
