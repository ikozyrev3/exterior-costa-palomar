module

public import SteklovLean.Costa.MeridianChartSymbolNearSaddle

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric
open scoped NNReal
set_option maxHeartbeats 4000000

/-- The physical saddle weight throughout an assembled boundary chart is
bounded by the hole scale times a fixed constant. -/
theorem costaActualGTChartAssembly_weight_le_scale
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (s : ℝ) (hs : 0 < s) (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare) :
    let hz := costaGTPhysicalArticleMap_mem_closedLift s W.rho W.delta W.rho_pos W.delta_pos
      W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed a ha
    let p := costaPhysicalHoleClosedReading s
      ⟨costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart a,hz⟩
    costaPhysicalHoleWeight H s p ≤
      s * (1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap H) : ℝ)) := by
  intro hz p
  let P := costaGTPhysicalArticleCarrierMap s W.rho W.delta W.rho_pos W.delta_pos
    W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed
  have hp : p = P a := by
    apply Subtype.ext
    simp [p,P,costaGTPhysicalArticleCarrierMap,ha,costaPhysicalHoleClosedReading]
  have hcenter := costaGTPhysicalArticleCarrierMap_center_weight_eq H s W.rho W.delta
    hs W.scale_lt W.rho_pos W.delta_pos W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed
  change costaPhysicalHoleWeight H s (P 0) = s at hcenter
  have hzero : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
    change (0:ℝ) ∈ Icc (-(1/32:ℝ)) (1/32) ∧ (0:ℝ) ∈ Icc (-(1/32:ℝ)) 0
    norm_num
  have hnorm : ‖a‖ ≤ 1 := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    apply max_le <;> apply abs_le.mpr <;> constructor <;> linarith [ha.1.1,ha.1.2,ha.2.1,ha.2.2]
  have hgraph := W.chart.graph_deriv_norm_le_one W.gamma W.gamma_smooth W.acceleration_bound t₀ W.speed_lower
  have hmap := (costaGTPhysicalArticleMap_lipschitzOn_scaled s W.rho hs W.rho_pos W.rho_le
    W.gamma t₀ W.chart W.speed_upper hgraph).dist_le_mul a ha 0 hzero
  have hρ := W.rho_pos
  have hcoeff : (Real.toNNReal (12 * s * W.rho / Real.pi) : ℝ) ≤ s := by
    rw [Real.coe_toNNReal _ (by positivity)]
    apply (div_le_iff₀ Real.pi_pos).2
    have hπ := Real.pi_gt_three
    have hh := mul_le_mul_of_nonneg_left W.rho_le hs.le
    nlinarith
  have hraw : dist (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart a)
      (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart 0) ≤ s := by
    apply hmap.trans
    have hd : dist a 0 ≤ 1 := by simpa [dist_zero_right] using hnorm
    nlinarith [mul_le_mul hcoeff hd (dist_nonneg : 0 ≤ dist a 0) hs.le]
  have hdist : dist (P a) (P 0) ≤ s := by
    have hP (x : CostaGTPlane) (hx : x ∈ costaGTOuterHalfSquare) :
        (P x).val = costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart x) := by
      simp [P,costaGTPhysicalArticleCarrierMap,hx]
    rw [Subtype.dist_eq,hP a ha,hP 0 hzero]
    exact ((costaTorusProjection_lipschitz.dist_le_mul _ _).trans (by simpa using hraw))
  have hweight := (costaPhysicalHoleWeight_lipschitzWith H s).dist_le_mul (P a) (P 0)
  rw [Real.dist_eq,hcenter] at hweight
  have hL : 0 ≤ (nnHolderNorm 1 (costaArticleSaddleWeightCMap H) : ℝ) := NNReal.coe_nonneg _
  rw [hp]
  nlinarith [le_abs_self (costaPhysicalHoleWeight H s (P a) - s),
    mul_le_mul_of_nonneg_left hdist hL]

/-- All points of all assembled boundary charts have a common positive
normalized lower principal-symbol bound when the hole and source are small. -/
theorem costaActualGTChart_normalized_symbol_lower_uniform
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (harticle : costaChallengeIsArticleBackground D) (α : ℝ≥0)
    (K : CostaGTFlatObliqueControls) :
    ∃ c > 0, ∃ δ > 0, ∃ e > 0, ∀ (s : ℝ) (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α), ‖u‖ ≤ δ →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K)
      (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare)
      (ξ : CostaGTPlane →L[ℝ] ℝ),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
      let Q := costaGTChartHeightOperator s E (iteratedFDeriv ℝ 2 ψ a)
        (costaArticleSectionKernel D) (ψ a,s * W.problem.solution a) (W.problem.solutionGradient a)
      c * ‖ξ‖^2 ≤ (s * W.rho^2) *
        (Q (W.problem.solutionHessian a + costaGTChartRankOne ξ) - Q (W.problem.solutionHessian a)) := by
  obtain ⟨c,hc,δ,hδ,hnear⟩ := costaActualGTChart_normalized_symbol_lower_near_saddle H D harticle α K
  let L : ℝ := 1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap H) : ℝ)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨c,hc,δ,hδ,δ/L,by positivity,?_⟩
  intro s hs hslt u hu t₀ W a ha ξ ψ E Q
  have hw := costaActualGTChartAssembly_weight_le_scale H α K s hs u t₀ W a ha
  have hw' : _ < δ := lt_of_le_of_lt hw ((lt_div_iff₀ hL).mp hslt)
  exact hnear s hs u hu t₀ W a ha hw' ξ

end SteklovLean.Costa
