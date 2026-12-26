module

public import SteklovLean.Costa.ActualGTSourceLipschitz
public import SteklovLean.Costa.BoundaryHessianActualChart
public import SteklovLean.Costa.BoundaryOneSidedJetComposition
public import SteklovLean.Costa.MeridianChartCarrierBall
public import SteklovLean.Costa.MeridianChartSourceGradientOuter
public import SteklovLean.Costa.SaddleCarrierLiftRegular

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter
open scoped NNReal ENNReal ContDiff Topology RealInnerProductSpace
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8

/-- The physical chart and the actual scaled solution possess a continuous
one-sided first jet whose value and derivative are Hölder on the inner square. -/
theorem costaActualGTChart_sectionInput_oneSidedHolderJet
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (K : CostaGTFlatObliqueControls) (s : ℝ) (hs : 0 < s)
    (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K) :
    let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
    let F := fun z : CostaGTPlane => (ψ z,s*W.problem.solution z)
    ∃ A B : ℝ≥0, ∃ DF : CostaGTPlane → CostaGTPlane →L[ℝ] (ℂ × ℝ),
      ContinuousOn F costaGTOuterHalfSquare ∧ ContinuousOn DF costaGTOuterHalfSquare ∧
      HolderOnWith A α F costaGTInnerHalfSquare ∧
      HolderOnWith B α DF costaGTInnerHalfSquare ∧
      ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt F (DF z) z := by
  intro ψ F
  have hsub : costaGTInnerHalfSquare ⊆ costaGTOuterHalfSquare := by
    intro z hz
    exact (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1
  have hψ (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) : ContDiffAt ℝ ∞ ψ z :=
    costaGTPhysicalArticleMap_contDiffAt_smooth s W.rho W.rho_pos W.rho_le W.gamma t₀ W.chart z hz
  have hψc : ContinuousOn ψ costaGTOuterHalfSquare := fun z hz => (hψ z hz).continuousAt.continuousWithinAt
  have hDψc : ContinuousOn (fderiv ℝ ψ) costaGTOuterHalfSquare := fun z hz =>
    ((hψ z hz).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hcompact : IsCompact costaGTOuterHalfSquare := isCompact_Icc.prod isCompact_Icc
  have hψon : ContDiffOn ℝ 1 ψ costaGTOuterHalfSquare := fun z hz => ((hψ z hz).of_le (by simp)).contDiffWithinAt
  have hDψon : ContDiffOn ℝ 1 (fderiv ℝ ψ) costaGTOuterHalfSquare := fun z hz =>
    ((hψ z hz).fderiv_right (m := 1) (by simp)).contDiffWithinAt
  obtain ⟨Aψ,hAψ⟩ := hψon.exists_lipschitzOnWith one_ne_zero costaGTOuterHalfSquare_convex hcompact
  obtain ⟨Bψ,hBψ⟩ := hDψon.exists_lipschitzOnWith one_ne_zero costaGTOuterHalfSquare_convex hcompact
  have hdiam : ∀ x ∈ costaGTOuterHalfSquare, ∀ y ∈ costaGTOuterHalfSquare, edist x y ≤ 1 := by
    intro x hx y hy
    rw [edist_dist,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (costaGTOuterHalfSquare_diameter x hx y hy)
  have hψH : HolderOnWith Aψ α ψ costaGTOuterHalfSquare := by
    simpa using hAψ.holderOnWith.of_le hdiam hα1
  have hDψH : HolderOnWith Bψ α (fderiv ℝ ψ) costaGTOuterHalfSquare := by
    simpa using hBψ.holderOnWith.of_le hdiam hα1
  have hgraph := W.chart.graph_deriv_norm_le_one W.gamma W.gamma_smooth W.acceleration_bound t₀ W.speed_lower
  have hval := costaActualGTWeightedSourceLocalSolution_holderOnWith H s hs α hα1 u W.gamma t₀ W.rho W.delta W.chart
    W.rho_pos W.delta_pos W.rho_eq W.delta_small W.speed_upper hgraph W.level_closed W.level_interior
  let CV : ℝ≥0 := Real.toNNReal ((12 * W.rho / Real.pi) * ‖u‖)
  let CG : ℝ≥0 := Real.toNNReal (((144 / Real.pi^2) + (128 / Real.pi)) * W.rho^2 * ‖u‖)
  have hvalH : HolderOnWith CV α W.problem.solution costaGTOuterHalfSquare := by
    rw [W.problem_solution_eq]
    exact hval
  have hgradH := costaActualGTChart_source_gradient_holder_outer H α hα1 K s hs u t₀ W
  let Ls : ℝ →L[ℝ] ℝ := s • ContinuousLinearMap.id ℝ ℝ
  let Lg : (CostaGTPlane →L[ℝ] ℝ) →L[ℝ] (CostaGTPlane →L[ℝ] ℝ) :=
    s • ContinuousLinearMap.id ℝ (CostaGTPlane →L[ℝ] ℝ)
  have hsV : HolderOnWith (‖Ls‖₊ * CV) α (fun z => s*W.problem.solution z) costaGTOuterHalfSquare := by
    have hL : LipschitzOnWith ‖Ls‖₊ Ls Set.univ := Ls.lipschitz.lipschitzOnWith
    simpa [Ls,Function.comp_def,smul_eq_mul] using hL.holderOnWith.comp hvalH (by intro x hx; trivial)
  have hsG : HolderOnWith (‖Lg‖₊ * CG) α (fun z => s • W.problem.solutionGradient z) costaGTOuterHalfSquare := by
    have hL : LipschitzOnWith ‖Lg‖₊ Lg Set.univ := Lg.lipschitz.lipschitzOnWith
    simpa [Lg,CG,Function.comp_def] using hL.holderOnWith.comp hgradH (by intro x hx; trivial)
  let DF := fun z => (fderiv ℝ ψ z).prod (s • W.problem.solutionGradient z)
  have hFcont : ContinuousOn F costaGTOuterHalfSquare :=
    hψc.prodMk (continuousOn_const.mul W.problem.solution_continuous)
  let P : ((CostaGTPlane →L[ℝ] ℂ) × (CostaGTPlane →L[ℝ] ℝ)) →L[ℝ]
      (CostaGTPlane →L[ℝ] (ℂ × ℝ)) := (ContinuousLinearMap.prodL ℝ).toContinuousLinearMap
  have hDFcont : ContinuousOn DF costaGTOuterHalfSquare := by
    simpa [DF,P,Function.comp_def] using P.continuous.comp_continuousOn
      (hDψc.prodMk (continuousOn_const.smul W.problem.solution_gradient_continuous))
  have hF : HolderOnWith (max Aψ (‖Ls‖₊ * CV)) α F costaGTInnerHalfSquare :=
    costaHolderOnWith_prod _ α Aψ _ ψ _ (hψH.mono hsub) (hsV.mono hsub)
  have hDF : HolderOnWith (‖P‖₊ * max Bψ (‖Lg‖₊ * CG)) α DF costaGTInnerHalfSquare := by
    have hp := costaHolderOnWith_prod costaGTInnerHalfSquare α Bψ _ (fderiv ℝ ψ) _
      (hDψH.mono hsub) (hsG.mono hsub)
    have hL : LipschitzOnWith ‖P‖₊ P Set.univ := P.lipschitz.lipschitzOnWith
    simpa [DF,P,Function.comp_def] using hL.holderOnWith.comp hp (by intro x hx; trivial)
  refine ⟨_,_,DF,hFcont,hDFcont,hF,hDF,?_⟩
  intro z hz
  have hψder : HasFDerivAt ψ (fderiv ℝ ψ z) z :=
    ((hψ z (interior_subset hz)).differentiableAt (by simp)).hasFDerivAt
  have hsol : HasFDerivAt W.problem.solution (W.problem.solutionGradient z) z := by
    rw [W.problem.solution_gradient_eq_fderiv z hz]
    exact (W.problem.solution_regular_interior.contDiffAt (isOpen_interior.mem_nhds hz)).differentiableAt
      (by norm_num) |>.hasFDerivAt
  exact hψder.prodMk (hsol.const_mul s)


/-- On a regular actual chart, the differential and scaled second differential of the article flow kernel
have a joint one-sided Hölder first jet along the actual scaled solution. -/
theorem costaActualGTChart_kernelDifferentials_oneSidedHolderJet
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (K : CostaGTFlatObliqueControls) (s : ℝ) (hs : 0 < s)
    (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (hregular : ∀ z ∈ costaGTOuterHalfSquare,
      costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z ∈ costaRegularParameters ∧
      costaEuclideanCover (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z) ≠ 0) :
    let T := fun z => (fderiv ℝ (costaArticleSectionKernel D)
      (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z,s*W.problem.solution z),
      s • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D))
      (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z,s*W.problem.solution z))
    ∃ A B : ℝ≥0, ∃ DT : CostaGTPlane → CostaGTPlane →L[ℝ] ((ℂ × ℝ →L[ℝ] Space) × (ℂ × ℝ →L[ℝ] (ℂ × ℝ →L[ℝ] Space))),
      ContinuousOn T costaGTOuterHalfSquare ∧ ContinuousOn DT costaGTOuterHalfSquare ∧
      HolderOnWith A α T costaGTInnerHalfSquare ∧ HolderOnWith B α DT costaGTInnerHalfSquare ∧
      ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt T (DT z) z := by
  intro T
  obtain ⟨A,B,DF,hFcont,hDFcont,hF,hDF,hder⟩ :=
    costaActualGTChart_sectionInput_oneSidedHolderJet H α hα hα1 K s hs u t₀ W
  let F := fun z : CostaGTPlane =>
    (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z,s*W.problem.solution z)
  let Φ := fun p => (fderiv ℝ (costaArticleSectionKernel D) p,
    s • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D)) p)
  have hΦ : ∀ z ∈ costaGTOuterHalfSquare, ContDiffAt ℝ ∞ Φ (F z) := by
    intro z hz
    have h := (costaArticleSectionKernel_smooth D ha (hregular z hz).1 (hregular z hz).2 (s * W.problem.solution z)).fderiv_right
      (m := ∞) (by simp)
    exact h.prodMk ((h.fderiv_right (m := ∞) (by simp)).const_smul s)
  obtain ⟨C0,C,DT,hTcont,hTH,hDTcont,hDTH,hTder,hform⟩ :=
    costaGT_localSmoothComposition_innerHolderJet α A B hα F DF hFcont hDFcont hF hDF hder Φ hΦ
  exact ⟨C0,C,DT,hTcont,hDTcont,hTH,hDTH,hTder⟩

/-- Every sufficiently small actual Costa chart satisfies the regularity
needed for the joint one-sided Hölder jet of the kernel differential and scaled second differential. -/
theorem costaActualGTChart_kernelDifferentials_oneSidedHolderJet_uniform
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ e > 0, ∀ s (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H s hs α u t₀ K),
      let T := fun z => (fderiv ℝ (costaArticleSectionKernel D)
        (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z,s*W.problem.solution z),
        s • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D))
        (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z,s*W.problem.solution z))
      ∃ A B : ℝ≥0, ∃ DT : CostaGTPlane → CostaGTPlane →L[ℝ] ((ℂ × ℝ →L[ℝ] Space) × (ℂ × ℝ →L[ℝ] (ℂ × ℝ →L[ℝ] Space))),
        ContinuousOn T costaGTOuterHalfSquare ∧ ContinuousOn DT costaGTOuterHalfSquare ∧
        HolderOnWith A α T costaGTInnerHalfSquare ∧ HolderOnWith B α DT costaGTInnerHalfSquare ∧
        ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt T (DT z) z := by
  obtain ⟨e,he,hregular⟩ := costaSaddleCarrier_all_lifts_regular_nonzero H D
  refine ⟨e,he,?_⟩
  intro s hs hse u t₀ W T
  let P := costaGTPhysicalArticleCarrierMap s W.rho W.delta W.rho_pos W.delta_pos
    W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed
  have hcenter := costaGTPhysicalArticleCarrierMap_center_weight_eq H s W.rho W.delta hs W.scale_lt
    W.rho_pos W.delta_pos W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed
  change costaPhysicalHoleWeight H s (P 0) = s at hcenter
  have hreg (z) (hz : z ∈ costaGTOuterHalfSquare) :
      costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z ∈ costaRegularParameters ∧
      costaEuclideanCover (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z) ≠ 0 := by
    have hball := costaActualGTChartAssembly_carrier_in_center_ball H α K s hs u t₀ W z hz
    change P z ∈ ball (P 0) (costaPhysicalHoleWeight H s (P 0)/(8*Real.pi)) at hball
    have hproj : costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z) = (P z).val := by
      simp [P,costaGTPhysicalArticleCarrierMap,hz]
    exact hregular s hs (P 0) (P z) (by simpa [hcenter] using hse) hball _ hproj
  exact costaActualGTChart_kernelDifferentials_oneSidedHolderJet H D ha α hα hα1 K s hs u t₀ W hreg


/-- Every sufficiently small actual Costa chart satisfies the regularity
needed for the kernel differential's one-sided Hölder jet. -/
theorem costaActualGTChart_kernelDifferential_oneSidedHolderJet_uniform
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ e > 0, ∀ s (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H s hs α u t₀ K),
      let T := fun z => fderiv ℝ (costaArticleSectionKernel D)
        (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z,s*W.problem.solution z)
      ∃ A B : ℝ≥0, ∃ DT : CostaGTPlane → CostaGTPlane →L[ℝ] (ℂ × ℝ →L[ℝ] Space),
        ContinuousOn T costaGTOuterHalfSquare ∧ ContinuousOn DT costaGTOuterHalfSquare ∧
        HolderOnWith A α T costaGTInnerHalfSquare ∧ HolderOnWith B α DT costaGTInnerHalfSquare ∧
        ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt T (DT z) z := by
  obtain ⟨e,he,h⟩ := costaActualGTChart_kernelDifferentials_oneSidedHolderJet_uniform H D ha α hα hα1 K
  refine ⟨e,he,?_⟩
  intro s hs hse u t₀ W T
  obtain ⟨A,B,DT,hTcont,hDTcont,hT,hDT,hder⟩ := h s hs hse u t₀ W
  let F := fun z => (fderiv ℝ (costaArticleSectionKernel D)
    (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z,s*W.problem.solution z),
    s • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D))
    (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z,s*W.problem.solution z))
  obtain ⟨C0,C,G,hcont,hholder,hGcont,hGholder,hGder,hform⟩ :=
    costaGT_localSmoothComposition_innerHolderJet α A B hα F DT hTcont hDTcont hT hDT hder
      Prod.fst (by intro z hz; exact contDiffAt_fst)
  exact ⟨C0,C,G,hcont,hGcont,hholder,hGholder,hGder⟩

end SteklovLean.Costa
