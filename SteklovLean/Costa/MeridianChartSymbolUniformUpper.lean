module

public import SteklovLean.Costa.FlowSaddleUpper
public import SteklovLean.Costa.MeridianChartSymbolUniform
public import SteklovLean.Costa.MeridianChartSymbolUpper

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge
open scoped NNReal
set_option maxHeartbeats 4000000

/-- All assembled boundary charts have one normalized upper symbol bound for
small holes and small weighted sources. -/
theorem costaActualGTChart_normalized_symbol_upper_uniform
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (harticle : costaChallengeIsArticleBackground D) (α : ℝ≥0)
    (K : CostaGTFlatObliqueControls) :
    ∃ C > 0, ∃ δ > 0, ∃ e > 0, ∀ (s : ℝ) (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α), ‖u‖ ≤ δ →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K)
      (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare)
      (ξ : CostaGTPlane →L[ℝ] ℝ),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
      let Q := costaGTChartHeightOperator s E (iteratedFDeriv ℝ 2 ψ a)
        (costaArticleSectionKernel D) (ψ a,s * W.problem.solution a) (W.problem.solutionGradient a)
      (s * W.rho^2) * (Q (W.problem.solutionHessian a + costaGTChartRankOne ξ) -
        Q (W.problem.solutionHessian a)) ≤ C * ‖ξ‖^2 := by
  obtain ⟨M,hM,δ,hδ,hkernel⟩ := costaArticleSectionKernel_near_saddle_uniform_upper H D harticle α
  let L : ℝ := 1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap H) : ℝ)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨32 * Real.pi^2 * M^2,by positivity,min δ 1,by positivity,δ/L,by positivity,?_⟩
  intro s hs hslt u hu t₀ W a ha ξ ψ E Q
  have huδ : ‖u‖ ≤ δ := (le_min_iff.mp hu).1
  have hu1 : ‖u‖ ≤ 1 := (le_min_iff.mp hu).2
  let hz := costaGTPhysicalArticleMap_mem_closedLift s W.rho W.delta W.rho_pos W.delta_pos
    W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed a ha
  let p := costaPhysicalHoleClosedReading s ⟨ψ a,hz⟩
  have hw := costaActualGTChartAssembly_weight_le_scale H α K s hs u t₀ W a ha
  have hw' : costaPhysicalHoleWeight H s p < δ :=
    lt_of_le_of_lt hw ((lt_div_iff₀ hL).mp hslt)
  have hprojection : costaTorusProjection (ψ a) = p.val := rfl
  have hread := costaActualGTChartAssembly_scaled_solution_eq_closed_source H s hs α u t₀ K W a ha
  change s * W.problem.solution a = costaPhysicalHoleWeightedSourceValue H s hs α u p at hread
  have hjet : (costaCarrierTimeJet H s hs α u p).1 = s * W.problem.solution a := by
    change costaPhysicalHoleWeightedSourceValue H s hs α u p = _
    exact hread.symm
  have hbound := hkernel s hs u huδ p hw' (ψ a) hprojection
  rw [hjet] at hbound
  have hupper := costaActualGTChart_normalized_symbol_upper_of_kernel H D α K s hs u t₀ W a ha M hM.le hbound ξ
  rw [max_eq_left hu1] at hupper
  simpa using hupper

/-- The normalized principal symbol is uniformly elliptic on every assembled
Costa boundary chart, including the closed flat boundary. -/
theorem costaActualGTChart_normalized_uniform_ellipticity
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (harticle : costaChallengeIsArticleBackground D) (α : ℝ≥0)
    (K : CostaGTFlatObliqueControls) :
    ∃ c > 0, ∃ C > 0, ∃ δ > 0, ∃ e > 0, ∀ (s : ℝ) (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α), ‖u‖ ≤ δ →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K)
      (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare)
      (ξ : CostaGTPlane →L[ℝ] ℝ),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
      let Q := costaGTChartHeightOperator s E (iteratedFDeriv ℝ 2 ψ a)
        (costaArticleSectionKernel D) (ψ a,s * W.problem.solution a) (W.problem.solutionGradient a)
      let Δ := (s * W.rho^2) * (Q (W.problem.solutionHessian a + costaGTChartRankOne ξ) -
        Q (W.problem.solutionHessian a))
      c * ‖ξ‖^2 ≤ Δ ∧ Δ ≤ C * ‖ξ‖^2 := by
  obtain ⟨c,hc,δ₁,hδ₁,e₁,he₁,hlow⟩ :=
    costaActualGTChart_normalized_symbol_lower_uniform H D harticle α K
  obtain ⟨C,hC,δ₂,hδ₂,e₂,he₂,hupper⟩ :=
    costaActualGTChart_normalized_symbol_upper_uniform H D harticle α K
  refine ⟨c,hc,C,hC,min δ₁ δ₂,lt_min hδ₁ hδ₂,min e₁ e₂,lt_min he₁ he₂,?_⟩
  intro s hs he u hu t₀ W a ha ξ ψ E Q Δ
  exact ⟨hlow s hs ((lt_min_iff.mp he).1) u ((le_min_iff.mp hu).1) t₀ W a ha ξ,
    hupper s hs ((lt_min_iff.mp he).2) u ((le_min_iff.mp hu).2) t₀ W a ha ξ⟩

end SteklovLean.Costa
