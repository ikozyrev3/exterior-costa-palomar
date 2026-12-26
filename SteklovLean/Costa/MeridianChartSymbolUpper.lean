module

public import SteklovLean.Costa.FlowHeightBounds
public import SteklovLean.Costa.MeridianActualChartSymbol
public import SteklovLean.Costa.MeridianChartGradientBound

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex
open scoped RealInnerProductSpace ContDiff NNReal
set_option maxHeartbeats 4000000

/-- Quantitative upper symbol bound in terms of the chart inverse, the full
kernel differential and the reconstructed physical gradient. -/
theorem costaGTChartHeightOperator_symbol_upper_of_kernel
    (s M L C : ℝ) (hs : 0 < s) (hM : 0 ≤ M) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (E : CostaGTPlane ≃L[ℝ] ℂ) (hE : ‖E.symm.toContinuousLinearMap‖ ≤ C)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℂ)
    (F : ℂ × ℝ → Space) (p : ℂ × ℝ) (hF : ‖fderiv ℝ F p‖ ≤ M)
    (J : CostaGTPlane →L[ℝ] ℝ) (hJ : ‖costaGTPhysicalGradientFromJet s E J‖ ≤ L)
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ)
    (ξ : CostaGTPlane →L[ℝ] ℝ) :
    costaGTChartHeightOperator s E A F p J (H + costaGTChartRankOne ξ) -
      costaGTChartHeightOperator s E A F p J H ≤
        (2*s*M^2*L^2*C^2) * ‖ξ‖^2 := by
  let ζ : ℂ →L[ℝ] ℝ := ξ.comp E.symm.toContinuousLinearMap
  let l := costaGTPhysicalGradientFromJet s E J
  let w : ℂ × ℝ := ζ 1 • flowJetTangent l I - ζ I • flowJetTangent l 1
  let T := fderiv ℝ F p
  have hζ : ‖ζ‖ ≤ ‖ξ‖ * C :=
    (ContinuousLinearMap.opNorm_comp_le ξ E.symm.toContinuousLinearMap).trans
      (mul_le_mul_of_nonneg_left hE (norm_nonneg ξ))
  have h1 : |ζ 1| ≤ ‖ζ‖ := by simpa using ζ.le_opNorm (1 : ℂ)
  have hI : |ζ I| ≤ ‖ζ‖ := by simpa using ζ.le_opNorm I
  have hbasis : (ζ 1)^2 + (ζ I)^2 ≤ 2 * ‖ζ‖^2 := by
    have h1sq : (ζ 1)^2 ≤ ‖ζ‖^2 := by
      simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg (ζ 1)) (norm_nonneg ζ)).2 h1
    have hIsq : (ζ I)^2 ≤ ‖ζ‖^2 := by
      simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg (ζ I)) (norm_nonneg ζ)).2 hI
    linarith
  have hw := costaHeight_rotated_norm l ζ
  have hmax : max 1 ‖l‖ ≤ L := max_le hL hJ
  have hwupper : ‖w‖ ≤ L * ‖w.1‖ := hw.2.trans
    (mul_le_mul_of_nonneg_right hmax (norm_nonneg _))
  have hTw : ‖T w‖ ≤ (M * L) * ‖w.1‖ := by
    calc
      ‖T w‖ ≤ ‖T‖ * ‖w‖ := T.le_opNorm w
      _ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_right hF (norm_nonneg _)
      _ ≤ M * (L * ‖w.1‖) := mul_le_mul_of_nonneg_left hwupper hM
      _ = _ := by ring
  have hTw2 : ‖T w‖^2 ≤ (M*L)^2 * ‖w.1‖^2 := by
    have hh := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (M*L)*‖w.1‖)).2 hTw
    nlinarith
  have hw1 : ‖w.1‖^2 = (ζ 1)^2+(ζ I)^2 := hw.1
  have hz2 : ‖ζ‖^2 ≤ (‖ξ‖*C)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hC)).2 hζ
  have hTwbound : ‖T w‖^2 ≤ 2*M^2*L^2*C^2*‖ξ‖^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hbasis (sq_nonneg (M*L))
    have h₂ := mul_le_mul_of_nonneg_left hz2 (show 0 ≤ 2*(M*L)^2 by positivity)
    nlinarith [hw1]
  have hformula := costaGTChartHeightOperator_symbol_formula s E A F p J H ξ
  change _ = s * ‖ζ 1 • T (flowJetTangent l I) - ζ I • T (flowJetTangent l 1)‖^2 at hformula
  have hmap : T w = ζ 1 • T (flowJetTangent l I) - ζ I • T (flowJetTangent l 1) := by simp [w]
  rw [← hmap] at hformula
  rw [hformula]
  nlinarith [mul_le_mul_of_nonneg_left hTwbound hs.le]

/-- Actual chart scaling cancels in the upper symbol estimate. The sole
remaining analytic input is an upper bound for the article kernel differential. -/
theorem costaActualGTChart_normalized_symbol_upper_of_kernel
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (s : ℝ) (hs : 0 < s) (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare)
    (M : ℝ) (hM : 0 ≤ M)
    (hkernel : ‖fderiv ℝ (costaArticleSectionKernel D)
      (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart a,s * W.problem.solution a)‖ ≤ M)
    (ξ : CostaGTPlane →L[ℝ] ℝ) :
    let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
    let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
      W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
    let Q := costaGTChartHeightOperator s E (iteratedFDeriv ℝ 2 ψ a)
      (costaArticleSectionKernel D) (ψ a,s * W.problem.solution a) (W.problem.solutionGradient a)
    (s * W.rho^2) * (Q (W.problem.solutionHessian a + costaGTChartRankOne ξ) -
      Q (W.problem.solutionHessian a)) ≤
        (32 * Real.pi^2 * M^2 * (max 1 ‖u‖)^2) * ‖ξ‖^2 := by
  intro ψ E Q
  let C := 4 * Real.pi / (s * W.rho)
  have hρ := W.rho_pos
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hE : ‖E.symm.toContinuousLinearMap‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro z
    obtain ⟨v,hv,hvbound⟩ := costaGTPhysicalArticleMap_fderiv_preimage_bound
      s hs W.rho W.rho_pos W.rho_le W.gamma W.gamma_smooth t₀ W.chart
      W.speed_lower W.acceleration_bound a ha z
    have he : E.symm z = v := by
      apply E.injective
      rw [E.apply_symm_apply]
      exact hv.symm
    change ‖E.symm z‖ ≤ C * ‖z‖
    rw [he]
    exact hvbound
  have hgrad := costaActualGTChart_physicalGradient_norm_le H α K s hs u t₀ W a ha
  have hL : ‖costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient a)‖ ≤ max 1 ‖u‖ :=
    hgrad.trans (le_max_right _ _)
  have hbase := costaGTChartHeightOperator_symbol_upper_of_kernel s M (max 1 ‖u‖) C hs hM
    (le_max_left _ _) hC E hE (iteratedFDeriv ℝ 2 ψ a) (costaArticleSectionKernel D)
    (ψ a,s * W.problem.solution a) hkernel (W.problem.solutionGradient a) hL
    (W.problem.solutionHessian a) ξ
  have hmul := mul_le_mul_of_nonneg_left hbase (show 0 ≤ s * W.rho^2 by positivity)
  have hcoeff : (s * W.rho^2) * (2*s*M^2*(max 1 ‖u‖)^2*C^2) =
      32 * Real.pi^2 * M^2 * (max 1 ‖u‖)^2 := by
    dsimp [C]
    field_simp [ne_of_gt hs,ne_of_gt hρ]
    <;> ring
  calc
    _ ≤ (s * W.rho^2) * ((2*s*M^2*(max 1 ‖u‖)^2*C^2) * ‖ξ‖^2) := hmul
    _ = _ := by rw [← mul_assoc,hcoeff]

end SteklovLean.Costa
