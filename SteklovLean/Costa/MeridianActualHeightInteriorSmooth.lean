module

public import SteklovLean.Costa.MeridianRepeatInteriorSmooth

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

/-- The actual article height is smooth at the interior points needed by the bootstrap. -/
theorem costaMeridian_actual_height_smoothInterior
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) :
    ∃ s > 0, ∃ e > 0, ∀ ε (hε : 0 < ε), ε < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε K.alpha), ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε K.alpha u x.val +
          costaRegularCarrierResidual D H ε hε K.alpha u x = 0) →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H ε hε K.alpha u t₀ K),
      ∀ z ∈ interior costaGTQuarterHalfSquare,
        ContDiffAt ℝ ∞ W.problem.solution (costaGTSpatialDilation (1/4) z) := by
  obtain ⟨s,hs,hbridge⟩ := costaMeridian_height_pullback_smooth_corrected D ha H O K.alpha K.alpha_pos K.alpha_lt_one
  obtain ⟨e,he,hregular⟩ := costaActualGTChartAssembly_regular_uniform H K.alpha K
  refine ⟨s,hs,e,he,?_⟩
  intro ε hε he' u hu heq t₀ W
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
  exact hW

end SteklovLean.Costa
