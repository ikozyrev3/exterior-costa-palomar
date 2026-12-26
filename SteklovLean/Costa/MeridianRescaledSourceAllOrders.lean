module

public import SteklovLean.Costa.MeridianRescaledPhysicalInput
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
theorem costaActualGTChart_iterated_source_CnHolder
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
      P₀.source z = -(s*W.rho^2) * costaGTChartHeightOperator s E (iteratedFDeriv ℝ 2 ψ z)
        (costaArticleSectionKernel D) (ψ z,s*W.problem.solution z) (W.problem.solutionGradient z) 0) :
    let d := costaGTSpatialDilation (1/4)
    let F := fun q => P₀.source (d^[j] (d q))
    ContDiffOn ℝ n F costaGTQuarterHalfSquare ∧
    ∃ M : ℝ≥0, HolderOnWith M K.alpha (iteratedFDerivWithin ℝ n F costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  intro d F
  let m := fun q => d^[j] (d q)
  let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hmap : MapsTo m costaGTQuarterHalfSquare costaGTOuterHalfSquare := by
    intro q hq
    have hd : MapsTo d costaGTQuarterHalfSquare costaGTQuarterHalfSquare :=
      fun _ hx => costaGTQuarterDilation_outer_to_quarter (hsub hx)
    exact hsub (hd.iterate j (hd hq))
  have hm (q : CostaGTPlane) : ContDiffAt ℝ ∞ m q := by
    have hd : ContDiff ℝ ∞ d := contDiff_id.const_smul (1/4:ℝ)
    have hi : ∀ i : ℕ, ContDiff ℝ ∞ (d^[i]) := by
      intro i
      induction i with
      | zero => exact contDiff_id
      | succ i ih => exact ih.comp hd
    exact ((hi j).comp hd).contDiffAt
  obtain ⟨R,hR,hRsmooth⟩ := costaActualGTChart_normalizedInverse_smoothRepresentative H α K s hs u t₀ W
  have hRs : ∀ q ∈ costaGTQuarterHalfSquare, ContDiffAt ℝ ∞ (fun q => R (m q)) q := by
    intro q hq
    exact (hRsmooth (m q) (hmap hq)).comp q
      (hm q)
  obtain ⟨hRjet,CR,hRH⟩ := costaGTQuarter_smooth_CnHolder n K.alpha K.alpha_lt_one.le (fun q => R (m q)) hRs
  let A := fun q => s⁻¹ • iteratedFDeriv ℝ 2 ψ (m q)
  have hAs : ∀ q ∈ costaGTQuarterHalfSquare, ContDiffAt ℝ ∞ A q := by
    intro q hq
    have hh := costaGTPhysicalArticleMap_contDiffAt_smooth s W.rho W.rho_pos W.rho_le W.gamma t₀ W.chart (m q) (hmap hq)
    have hh2 := hh.iteratedFDeriv_right (i := 2) (m := ∞) (by simp)
    exact (hh2.comp q (hm q)).const_smul _
  obtain ⟨hAjet,CA,hAH⟩ := costaGTQuarter_smooth_CnHolder n K.alpha K.alpha_lt_one.le A hAs
  obtain ⟨hphysical,CP,hPH⟩ := costaActualGTChart_iterated_physicalSolutionInput_CnHolder j r hr n H s hs α K u t₀ W Kq Q hαq hsolQ hgradQ C hf hthird
  let P := fun q => (ψ (m q),(W.problem.solution (m q),W.problem.solutionGradient (m q)))
  obtain ⟨hAP,CAP,hAPH⟩ := costaGTQuarter_pair_CnHolder n K.alpha CA CP A P hAjet hphysical hAH hPH
  let J : CostaGTPlane → CostaGTSecondSourceInputs := fun q => (R (m q),A q,P q)
  obtain ⟨hJ,CJ,hJH⟩ := costaGTQuarter_pair_CnHolder n K.alpha CR CAP (fun q => R (m q))
    (fun q => (A q,P q)) hRjet hAP hRH hAPH
  have hΦ : ∀ q ∈ costaGTQuarterHalfSquare, ContDiffAt ℝ ∞ (costaGTSecondSourceReading D s W.rho) (J q) := by
    intro q hq
    apply costaGTSecondSourceReading_contDiffAt D ha s W.rho (J q)
    · exact (hregular (m q) (hmap hq)).1
    · exact (hregular (m q) (hmap hq)).2
    · change (fderiv ℝ (costaArticleSectionKernel D) (ψ (m q),s*W.problem.solution (m q))).IsInvertible
      exact hinv (m q) (hmap hq)
  obtain ⟨hcomp,CF,hFH⟩ := costaGTQuarter_localSmoothComposition_CnHolder n K.alpha CJ K.alpha_pos
    K.alpha_lt_one.le J hJ hJH (costaGTSecondSourceReading D s W.rho) hΦ
  have heq : Set.EqOn F (costaGTSecondSourceReading D s W.rho ∘ J) costaGTQuarterHalfSquare := by
    intro q hq
    let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
      W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound (m q) (hmap hq)
    have hG : W.rho⁻¹ • (W.problem.solutionGradient (m q)).comp (R (m q)) =
        costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient (m q)) := by
      apply ContinuousLinearMap.ext
      intro x
      rw [hR (m q) (hmap hq)]
      change W.rho⁻¹ * W.problem.solutionGradient (m q) (((s*W.rho) • E.symm.toContinuousLinearMap) x) =
        s * W.problem.solutionGradient (m q) (E.symm x)
      simp only [smul_apply,map_smul,smul_eq_mul]
      field_simp [W.rho_pos.ne']
      rfl
    have hh := costaGTNormalizedZeroHessianSource_eq_operator s W.rho hs.ne' E
      (W.problem.solutionGradient (m q)) (iteratedFDeriv ℝ 2 ψ (m q))
      (costaArticleSectionKernel D) (ψ (m q),s*W.problem.solution (m q))
    change P₀.source (m q) = -costaGTNormalizedHeightFromJets W.rho
      (fderiv ℝ (costaArticleSectionKernel D) (ψ (m q),s*W.problem.solution (m q)))
      (s • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D)) (ψ (m q),s*W.problem.solution (m q)))
      (fderiv ℝ (costaArticleSectionKernel D) (ψ (m q),s*W.problem.solution (m q))).inverse
      (W.rho⁻¹ • (W.problem.solutionGradient (m q)).comp (R (m q)))
      (costaGTNormalizedAccelerationHessian (R (m q)) (s⁻¹ • iteratedFDeriv ℝ 2 ψ (m q))
        (W.rho⁻¹ • (W.problem.solutionGradient (m q)).comp (R (m q))))
    rw [hG,hR (m q) (hmap hq)]
    change P₀.source (m q) = -costaGTNormalizedZeroHessianSource W.rho _ _ _ _ _ _
    rw [hh,hsource (m q) (hmap hq)]
    ring
  refine ⟨hcomp.congr heq,CF,?_⟩
  intro x hx y hy
  rw [iteratedFDerivWithin_congr heq hx n,iteratedFDerivWithin_congr heq hy n]
  exact hFH x hx y hy

/-- The exact source of the actual rescaled problem inherits the same finite jet. -/
theorem costaActualGTChart_rescaledSource_CnHolder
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
    (hscaled : let d := costaGTSpatialDilation (1/4);
      Q.source = fun z => r^2 * P₀.source (d^[j] z))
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
      P₀.source z = -(s*W.rho^2) * costaGTChartHeightOperator s E (iteratedFDeriv ℝ 2 ψ z)
        (costaArticleSectionKernel D) (ψ z,s*W.problem.solution z) (W.problem.solutionGradient z) 0) :
    let d := costaGTSpatialDilation (1/4)
    let F := fun q => Q.source (d q)
    ContDiffOn ℝ n F costaGTQuarterHalfSquare ∧
    ∃ M : ℝ≥0, HolderOnWith M Kq.alpha (iteratedFDerivWithin ℝ n F costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  let d := costaGTSpatialDilation (1/4)
  let f := fun q => P₀.source (d^[j] (d q))
  obtain ⟨hreg,Cf,hholder⟩ := costaActualGTChart_iterated_source_CnHolder j r hr n H D ha s hs α K u t₀ W
    Kp P₀ Kq Q hαq hsolQ hgradQ C hf hthird hregular hinv hsource
  have hΦ : ∀ z ∈ costaGTQuarterHalfSquare, ContDiffAt ℝ ∞ (fun x : ℝ => r^2*x) (f z) := by
    intro z hz
    fun_prop
  have hjet := costaGTQuarter_localSmoothComposition_CnHolder n K.alpha Cf K.alpha_pos K.alpha_lt_one.le
    f hreg hholder (fun x : ℝ => r^2*x) hΦ
  simpa [d,f,hscaled,Function.comp_def,hαq] using hjet

end SteklovLean.Costa
