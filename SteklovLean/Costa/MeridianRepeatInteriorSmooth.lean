module

public import SteklovLean.Costa.MeridianTangentialBulkRescale

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

/-- The actual physical height pullback retains the established interior
smoothness, at every finite order. -/
theorem costaMeridian_height_pullback_smooth_corrected
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1) :
    ∃ s > 0, ∀ ε (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ (g : CostaGTPlane → ℂ) (v : CostaGTPlane → ℝ) (y : CostaGTPlane),
        ContDiffAt ℝ ∞ g y → g y ∈ costaPhysicalHoleInteriorLift ε → g y ∈ costaRegularParameters →
        v =ᶠ[𝓝 y] (costaTimeReading H ε hε α u ∘ g) → ContDiffAt ℝ ∞ v y := by
  obtain ⟨s,hs,hsmooth⟩ := costaMeridian_height_smooth_interior_corrected D ha H O α hα hα1
  refine ⟨s,hs,?_⟩
  intro ε hε u hu he g v y hg hp hr hv
  have htime := hsmooth ε hε u hu he ⟨g y,hp⟩ hr
  have hcomp : ContDiffAt ℝ ∞ (costaTimeReading H ε hε α u ∘ g) y := htime.comp y hg
  exact hcomp.congr_of_eventuallyEq hv

/-- Interior smoothness of the original height passes to its actual twice
scaled tangential solution, using its exact one-sided-gradient reading. -/
theorem costaGTQuarter_rescaledTangential_smoothAt
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (v : CostaGTPlane → ℝ)
    (hread : ∀ z ∈ costaGTQuarterHalfSquare,
      v z = (1/4:ℝ) * P.solutionGradient (costaGTSpatialDilation (1/4) z) (1,0))
    (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquareInterior)
    (hsmooth : ContDiffAt ℝ ∞ P.solution
      (costaGTSpatialDilation (1/4) (costaGTSpatialDilation (1/4) z))) :
    ContDiffAt ℝ ∞ (fun q => v (costaGTSpatialDilation (1/4) q)) z := by
  let d := costaGTSpatialDilation (1/4)
  let y := d (d z)
  have hdz : d z ∈ interior costaGTQuarterHalfSquare := costaGTQuarterDilation_outerInterior_to_quarterInterior hz
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun w hw =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hw).1)
  have hy : y ∈ costaGTOuterHalfSquareInterior := by
    have hz0 : d z ∈ costaGTOuterHalfSquareInterior := interior_mono hsub hdz
    have hy0 := costaGTQuarterDilation_outerInterior_to_innerInterior hz0
    exact (costaGTInnerHalfSquareInterior_tangential_overlap 0 (by norm_num) hy0).1
  have hd : Continuous d := (show Continuous (fun z : CostaGTPlane => (1/4:ℝ) • z) by fun_prop)
  have hnhds : ∀ᶠ q in 𝓝 z, d q ∈ interior costaGTQuarterHalfSquare :=
    hd.continuousAt.eventually (isOpen_interior.mem_nhds hdz)
  have hnhds' : ∀ᶠ q in 𝓝 z, d (d q) ∈ costaGTOuterHalfSquareInterior :=
    (hd.comp hd).continuousAt.eventually (isOpen_interior.mem_nhds hy)
  have heq : (fun q => v (d q)) =ᶠ[𝓝 z]
      (fun q => (1/4:ℝ) * fderiv ℝ P.solution (d (d q)) (1,0)) := by
    filter_upwards [hnhds,hnhds'] with q hq hq'
    rw [hread (d q) (interior_subset hq),P.solution_gradient_eq_fderiv (d (d q)) hq']
  have hgrad : ContDiffAt ℝ ∞ (fderiv ℝ P.solution) y := hsmooth.fderiv_right (m := ∞) (by simp)
  have hcoord : ContDiffAt ℝ ∞ (fun q => d (d q)) z := by
    exact ((contDiffAt_id : ContDiffAt ℝ ∞ (fun q : CostaGTPlane => q) z).const_smul (1/4:ℝ)).const_smul (1/4:ℝ)
  have heval := (hgrad.comp z hcoord).clm_apply (contDiffAt_const (c := ((1,0):CostaGTPlane)))
  have hh : ContDiffAt ℝ ∞ (fun q => (1/4:ℝ) * fderiv ℝ P.solution (d (d q)) (1,0)) z := by
    simpa only [smul_eq_mul,Function.comp_def] using heval.const_smul (1/4:ℝ)
  exact hh.congr_of_eventuallyEq heq

/-- Smoothness of the genuine height in the interior supplies the exact
Hessian differentiability required by the second tangential Schauder step. -/
theorem costaGTQuarter_rescaledTangential_hessian_differentiable
    (K K' : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (R : CostaGTFlatObliqueProblem K') (v : CostaGTPlane → ℝ)
    (hread : ∀ z ∈ costaGTQuarterHalfSquare,
      v z = (1/4:ℝ) * P.solutionGradient (costaGTSpatialDilation (1/4) z) (1,0))
    (hR : R.solution = fun z => v (costaGTSpatialDilation (1/4) z))
    (hsmooth : ∀ q ∈ interior costaGTQuarterHalfSquare,
      ContDiffAt ℝ ∞ P.solution (costaGTSpatialDilation (1/4) q)) :
    ∀ z ∈ interior costaGTQuarterHalfSquare,
      DifferentiableAt ℝ R.solutionHessian (costaGTSpatialDilation (1/4) z) := by
  apply costaGTQuarter_hessian_differentiable_of_C3 K' R
  intro z hz
  let d := costaGTSpatialDilation (1/4)
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun w hw =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hw).1)
  have hz0 : z ∈ costaGTOuterHalfSquareInterior := interior_mono hsub hz
  have hx0 := costaGTQuarterDilation_outerInterior_to_innerInterior hz0
  have hx : d z ∈ costaGTOuterHalfSquareInterior :=
    (costaGTInnerHalfSquareInterior_tangential_overlap 0 (by norm_num) hx0).1
  have hq : d (d z) ∈ interior costaGTQuarterHalfSquare :=
    costaGTQuarterDilation_outerInterior_to_quarterInterior hx
  have hW := hsmooth (d (d z)) hq
  have hRsm := costaGTQuarter_rescaledTangential_smoothAt K P v hread (d z) hx hW
  rw [hR]
  exact hRsm.of_le (by simp)

/-- The actual geometric chart is smooth in its interior for small solutions,
and hence the differentiated problem has an interior differentiable Hessian. -/
theorem costaMeridian_actual_rescaledTangential_hessian_differentiable
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) :
    ∃ s > 0, ∃ e > 0, ∀ ε (hε : 0 < ε), ε < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε K.alpha), ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε K.alpha u x.val +
          costaRegularCarrierResidual D H ε hε K.alpha u x = 0) →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H ε hε K.alpha u t₀ K)
      (v : CostaGTPlane → ℝ)
      (hread : ∀ z ∈ costaGTQuarterHalfSquare,
        v z = (1/4:ℝ) * W.problem.solutionGradient (costaGTSpatialDilation (1/4) z) (1,0))
      (K' : CostaGTFlatObliqueControls) (R : CostaGTFlatObliqueProblem K')
      (hR : R.solution = fun z => v (costaGTSpatialDilation (1/4) z)),
      ∀ z ∈ interior costaGTQuarterHalfSquare,
        DifferentiableAt ℝ R.solutionHessian (costaGTSpatialDilation (1/4) z) := by
  obtain ⟨s,hs,hbridge⟩ := costaMeridian_height_pullback_smooth_corrected D ha H O K.alpha K.alpha_pos K.alpha_lt_one
  obtain ⟨e,he,hregular⟩ := costaActualGTChartAssembly_regular_uniform H K.alpha K
  refine ⟨s,hs,e,he,?_⟩
  intro ε hε he' u hu heq t₀ W v hread K' R hR
  have hreg : ∀ p ∈ costaGTOuterHalfSquareInterior,
      costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart p ∈ costaRegularParameters := by
    intro p hp
    exact hregular ε hε he' u t₀ W p (interior_subset hp)
  have hchart := costaGTPhysicalTimeLocal_chart_conditions H ε hε K.alpha u W.gamma t₀ W.rho W.delta W.chart
    W.rho_pos W.delta_pos W.rho_eq W.delta_small W.level_interior hreg
    (costaGTPhysicalTimeLocal H ε hε K.alpha u W.gamma t₀ W.rho W.chart) (fun _ _ => Filter.EventuallyEq.rfl)
  have hW : ∀ z ∈ interior costaGTQuarterHalfSquare,
      ContDiffAt ℝ ∞ W.problem.solution (costaGTSpatialDilation (1/4) z) := by
    intro z hz
    let y := costaGTSpatialDilation (1/4) z
    have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
      costaGTQuarterHalfSquare_subset_inner.trans (fun q hq =>
        (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hq).1)
    have hz' : z ∈ costaGTOuterHalfSquareInterior := interior_mono hsub hz
    have hy0 := costaGTQuarterDilation_outerInterior_to_innerInterior hz'
    have hy : y ∈ costaGTOuterHalfSquareInterior :=
      (costaGTInnerHalfSquareInterior_tangential_overlap 0 (by norm_num) hy0).1
    obtain ⟨hg,hp,hr,he⟩ := hchart z hz
    have htime : ContDiffAt ℝ ∞ (costaGTPhysicalTimeLocal H ε hε K.alpha u W.gamma t₀ W.rho W.chart) y :=
      hbridge ε hε u hu heq _ _ y hg hp hr he
    have hscaled : ContDiffAt ℝ ∞ (fun q => ε⁻¹ * costaGTPhysicalTimeLocal H ε hε K.alpha u W.gamma t₀ W.rho W.chart q) y := by
      simpa [smul_eq_mul] using htime.const_smul ε⁻¹
    have heq' : W.problem.solution =ᶠ[𝓝 y]
        (fun q => ε⁻¹ * costaGTPhysicalTimeLocal H ε hε K.alpha u W.gamma t₀ W.rho W.chart q) := by
      filter_upwards [costaActualGTChartAssembly_scaled_solution_eq_time_local H ε hε K.alpha u t₀ K W y hy] with q hq
      rw [← hq]
      simp [ne_of_gt hε]
    exact hscaled.congr_of_eventuallyEq heq'
  exact costaGTQuarter_rescaledTangential_hessian_differentiable K K' W.problem R v hread hR hW


/-- The scaled tangential solution is smooth at its interior points. -/
theorem costaGTQuarter_rescaledTangential_smoothInterior
    (K K' : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (R : CostaGTFlatObliqueProblem K') (v : CostaGTPlane → ℝ)
    (hread : ∀ z ∈ costaGTQuarterHalfSquare,
      v z = (1/4:ℝ) * P.solutionGradient (costaGTSpatialDilation (1/4) z) (1,0))
    (hR : R.solution = fun z => v (costaGTSpatialDilation (1/4) z))
    (hsmooth : ∀ q ∈ interior costaGTQuarterHalfSquare,
      ContDiffAt ℝ ∞ P.solution (costaGTSpatialDilation (1/4) q)) :
    ∀ z ∈ interior costaGTQuarterHalfSquare,
      ContDiffAt ℝ ∞ R.solution (costaGTSpatialDilation (1/4) z) := by
  intro z hz
  let d := costaGTSpatialDilation (1/4)
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun w hw =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hw).1)
  have hz0 : z ∈ costaGTOuterHalfSquareInterior := interior_mono hsub hz
  have hx0 := costaGTQuarterDilation_outerInterior_to_innerInterior hz0
  have hx : d z ∈ costaGTOuterHalfSquareInterior :=
    (costaGTInnerHalfSquareInterior_tangential_overlap 0 (by norm_num) hx0).1
  have hq : d (d z) ∈ interior costaGTQuarterHalfSquare :=
    costaGTQuarterDilation_outerInterior_to_quarterInterior hx
  have hW := hsmooth (d (d z)) hq
  have hRsm := costaGTQuarter_rescaledTangential_smoothAt K P v hread (d z) hx hW
  rw [hR]
  exact hRsm


/-- The true Costa chart supplies this interior smoothness. -/
theorem costaMeridian_actual_rescaledTangential_smoothInterior
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) :
    ∃ s > 0, ∃ e > 0, ∀ ε (hε : 0 < ε), ε < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε K.alpha), ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε K.alpha u x.val +
          costaRegularCarrierResidual D H ε hε K.alpha u x = 0) →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H ε hε K.alpha u t₀ K)
      (v : CostaGTPlane → ℝ)
      (hread : ∀ z ∈ costaGTQuarterHalfSquare,
        v z = (1/4:ℝ) * W.problem.solutionGradient (costaGTSpatialDilation (1/4) z) (1,0))
      (K' : CostaGTFlatObliqueControls) (R : CostaGTFlatObliqueProblem K')
      (hR : R.solution = fun z => v (costaGTSpatialDilation (1/4) z)),
      ∀ z ∈ interior costaGTQuarterHalfSquare,
        ContDiffAt ℝ ∞ R.solution (costaGTSpatialDilation (1/4) z) := by
  obtain ⟨s,hs,hbridge⟩ := costaMeridian_height_pullback_smooth_corrected D ha H O K.alpha K.alpha_pos K.alpha_lt_one
  obtain ⟨e,he,hregular⟩ := costaActualGTChartAssembly_regular_uniform H K.alpha K
  refine ⟨s,hs,e,he,?_⟩
  intro ε hε he' u hu heq t₀ W v hread K' R hR
  have hreg : ∀ p ∈ costaGTOuterHalfSquareInterior,
      costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart p ∈ costaRegularParameters := by
    intro p hp
    exact hregular ε hε he' u t₀ W p (interior_subset hp)
  have hchart := costaGTPhysicalTimeLocal_chart_conditions H ε hε K.alpha u W.gamma t₀ W.rho W.delta W.chart
    W.rho_pos W.delta_pos W.rho_eq W.delta_small W.level_interior hreg
    (costaGTPhysicalTimeLocal H ε hε K.alpha u W.gamma t₀ W.rho W.chart) (fun _ _ => Filter.EventuallyEq.rfl)
  have hW : ∀ z ∈ interior costaGTQuarterHalfSquare,
      ContDiffAt ℝ ∞ W.problem.solution (costaGTSpatialDilation (1/4) z) := by
    intro z hz
    let y := costaGTSpatialDilation (1/4) z
    have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
      costaGTQuarterHalfSquare_subset_inner.trans (fun q hq =>
        (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hq).1)
    have hz' : z ∈ costaGTOuterHalfSquareInterior := interior_mono hsub hz
    have hy0 := costaGTQuarterDilation_outerInterior_to_innerInterior hz'
    have hy : y ∈ costaGTOuterHalfSquareInterior :=
      (costaGTInnerHalfSquareInterior_tangential_overlap 0 (by norm_num) hy0).1
    obtain ⟨hg,hp,hr,he⟩ := hchart z hz
    have htime : ContDiffAt ℝ ∞ (costaGTPhysicalTimeLocal H ε hε K.alpha u W.gamma t₀ W.rho W.chart) y :=
      hbridge ε hε u hu heq _ _ y hg hp hr he
    have hscaled : ContDiffAt ℝ ∞ (fun q => ε⁻¹ * costaGTPhysicalTimeLocal H ε hε K.alpha u W.gamma t₀ W.rho W.chart q) y := by
      simpa [smul_eq_mul] using htime.const_smul ε⁻¹
    have heq' : W.problem.solution =ᶠ[𝓝 y]
        (fun q => ε⁻¹ * costaGTPhysicalTimeLocal H ε hε K.alpha u W.gamma t₀ W.rho W.chart q) := by
      filter_upwards [costaActualGTChartAssembly_scaled_solution_eq_time_local H ε hε K.alpha u t₀ K W y hy] with q hq
      rw [← hq]
      simp [ne_of_gt hε]
    exact hscaled.congr_of_eventuallyEq heq'
  exact costaGTQuarter_rescaledTangential_smoothInterior K K' W.problem R v hread hR hW


end SteklovLean.Costa
