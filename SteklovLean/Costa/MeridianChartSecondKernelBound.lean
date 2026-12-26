module

public import SteklovLean.Costa.FlowSaddleSecondDifferentialUpper
public import SteklovLean.Costa.MeridianChartSecondKernelHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric
open scoped NNReal
set_option maxHeartbeats 6000000
local instance localInstance_84dbd3cb_1 : NormedAddCommGroup ((ℂ × ℝ) →L[ℝ] (ℂ × ℝ) →L[ℝ] CostaAmbient) := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_84dbd3cb_2 : NormedSpace ℝ ((ℂ × ℝ) →L[ℝ] (ℂ × ℝ) →L[ℝ] CostaAmbient) := ContinuousLinearMap.toNormedSpace

/-- The hole scale times the article kernel's spatial-time second
 differential is uniformly bounded on the actual closed GT chart. -/
theorem costaActualGTChart_scaledKernelSecondDifferential_norm_bound
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (harticle : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ M > 0, ∃ δ > 0, ∃ e > 0, ∀ (s : ℝ) (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α), ‖u‖ ≤ δ →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K)
        (a : CostaGTPlane) (_ha : a ∈ costaGTOuterHalfSquare),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      ‖s • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D))
        (ψ a,s * W.problem.solution a)‖ ≤ M := by
  obtain ⟨C,δC,hδC,eC,heC,hC⟩ := costaActualGTChart_scaledKernelSecondDifferential_holder H D harticle α hα K
  obtain ⟨B,hB,δB,hδB,hBbound⟩ := costaArticleSectionKernel_scaledSecondDifferential_near_saddle_uniform_upper H D harticle α
  let δ := min δC δB
  let e := min eC δB
  refine ⟨B + (C : ℝ) + 1,by positivity,δ,by dsimp [δ]; positivity,e,by dsimp [e]; positivity,?_⟩
  intro s hs hse u hu t₀ W a ha ψ
  have hsC : s < eC := hse.trans_le (min_le_left _ _)
  have hsB : s < δB := hse.trans_le (min_le_right _ _)
  have huC : ‖u‖ ≤ δC := hu.trans (min_le_left _ _)
  have huB : ‖u‖ ≤ δB := hu.trans (min_le_right _ _)
  let P := costaGTPhysicalArticleCarrierMap s W.rho W.delta W.rho_pos W.delta_pos
    W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed
  have hzero : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
    change (0:ℝ) ∈ Icc (-(1/32:ℝ)) (1/32) ∧ (0:ℝ) ∈ Icc (-(1/32:ℝ)) 0
    norm_num
  have hcenter := costaGTPhysicalArticleCarrierMap_center_weight_eq H s W.rho W.delta hs W.scale_lt
    W.rho_pos W.delta_pos W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed
  change costaPhysicalHoleWeight H s (P 0) = s at hcenter
  have hp : (P 0).val = costaTorusProjection (ψ 0) := by
    simp [P,ψ,costaGTPhysicalArticleCarrierMap,hzero]
  have hread : (costaCarrierTimeJet H s hs α u (P 0)).1 = s * W.problem.solution 0 := by
    have hh := costaActualGTChartAssembly_scaled_solution_eq_closed_source H s hs α u t₀ K W 0 hzero
    have heq : costaPhysicalHoleClosedReading s
        ⟨ψ 0,costaGTPhysicalArticleMap_mem_closedLift s W.rho W.delta W.rho_pos W.delta_pos
          W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed 0 hzero⟩ = P 0 := by
      apply Subtype.ext
      exact hp.symm
    change s * W.problem.solution 0 = costaPhysicalHoleWeightedSourceValue H s hs α u _ at hh
    rw [heq] at hh
    change costaPhysicalHoleWeightedSourceValue H s hs α u (P 0) = _
    exact hh.symm
  have h0 := hBbound s hs u huB (P 0) (by simpa [hcenter] using hsB) (ψ 0) hp.symm
  rw [hcenter,hread] at h0
  let T := fun a => s • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D))
    (ψ a,s * W.problem.solution a)
  have hT : HolderOnWith C α T costaGTOuterHalfSquare := hC s hs hsC u huC t₀ W
  have hdist := costaGTOuterHalfSquare_diameter a ha 0 hzero
  have hpw : dist a 0 ^ (α : ℝ) ≤ 1 := Real.rpow_le_one dist_nonneg hdist (NNReal.coe_nonneg α)
  have hh := hT.dist_le ha hzero
  have hdiff : ‖T a - T 0‖ ≤ (C : ℝ) := by
    have hh' : dist (T a) (T 0) ≤ (C : ℝ) * 1 :=
      hh.trans (mul_le_mul_of_nonneg_left hpw (NNReal.coe_nonneg _))
    simpa [dist_eq_norm] using hh'
  calc
    ‖T a‖ ≤ ‖T a - T 0‖ + ‖T 0‖ := by
      have := norm_add_le (T a - T 0) (T 0)
      simpa only [sub_add_cancel] using this
    _ ≤ (C : ℝ) + B := add_le_add hdiff h0
    _ ≤ B + (C : ℝ) + 1 := by linarith

end SteklovLean.Costa
