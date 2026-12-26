module

public import SteklovLean.Costa.FlowHeightBounds
public import SteklovLean.Costa.FlowHeightHessianNorm
public import SteklovLean.Costa.MeridianActualChartSymbol

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex
open scoped RealInnerProductSpace ContDiff NNReal
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000

/-- The norm of a real covector on ℂ is bounded by twice the Euclidean norm
of its values on 1 and i. -/
theorem costaComplexCovector_norm_sq_le_basis (ζ : ℂ →L[ℝ] ℝ) :
    ‖ζ‖^2 ≤ 4 * ((ζ 1)^2 + (ζ I)^2) := by
  let R := Real.sqrt ((ζ 1)^2 + (ζ I)^2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R^2 = (ζ 1)^2 + (ζ I)^2 := Real.sq_sqrt (by positivity)
  have h1 : ‖ζ 1‖ ≤ R := by
    apply (sq_le_sq₀ (norm_nonneg _) hR).mp
    rw [hR2,Real.norm_eq_abs,sq_abs]
    nlinarith [sq_nonneg (ζ I)]
  have hI : ‖ζ I‖ ≤ R := by
    apply (sq_le_sq₀ (norm_nonneg _) hR).mp
    rw [hR2,Real.norm_eq_abs,sq_abs]
    nlinarith [sq_nonneg (ζ 1)]
  have hbound := costaComplexLinear_norm_of_basis ζ R hR h1 hI
  have hsquare := (sq_le_sq₀ (norm_nonneg ζ) (by positivity : 0 ≤ 2*R)).2 hbound
  nlinarith

/-- A quantitative lower symbol bound in terms of the inverse conditioning
of the physical height kernel and an upper bound for the actual chart
differential. No uniform kernel-conditioning assumption is hidden. -/
theorem costaGTChartHeightOperator_symbol_lower_of_kernel
    (s m C : ℝ) (hs : 0 < s) (hm : 0 < m) (hC : 0 < C)
    (E : CostaGTPlane ≃L[ℝ] ℂ)
    (hE : ‖E.toContinuousLinearMap‖ ≤ C)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℂ)
    (F : ℂ × ℝ → Space) (p : ℂ × ℝ)
    (hF : ∀ w : ℂ × ℝ, m * ‖w‖ ≤ ‖fderiv ℝ F p w‖)
    (J : CostaGTPlane →L[ℝ] ℝ)
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ)
    (ξ : CostaGTPlane →L[ℝ] ℝ) :
    (s * m^2 / (4*C^2)) * ‖ξ‖^2 ≤
      costaGTChartHeightOperator s E A F p J (H + costaGTChartRankOne ξ) -
        costaGTChartHeightOperator s E A F p J H := by
  let ζ : ℂ →L[ℝ] ℝ := ξ.comp E.symm.toContinuousLinearMap
  let l := costaGTPhysicalGradientFromJet s E J
  let w : ℂ × ℝ := ζ 1 • flowJetTangent l I - ζ I • flowJetTangent l 1
  let T := fderiv ℝ F p
  have hcomp : ξ = ζ.comp E.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro z
    simp [ζ]
  have hnorm : ‖ξ‖ ≤ ‖ζ‖ * C := by
    rw [hcomp]
    exact (ContinuousLinearMap.opNorm_comp_le ζ E.toContinuousLinearMap).trans
      (mul_le_mul_of_nonneg_left hE (norm_nonneg ζ))
  have hsquare : ‖ξ‖^2 ≤ C^2 * ‖ζ‖^2 := by
    have h := (sq_le_sq₀ (norm_nonneg ξ) (mul_nonneg (norm_nonneg ζ) hC.le)).2 hnorm
    nlinarith
  have hbasis := costaComplexCovector_norm_sq_le_basis ζ
  have hx : ‖ξ‖^2 ≤ 4*C^2*((ζ 1)^2+(ζ I)^2) := by
    have h := mul_le_mul_of_nonneg_left hbasis (sq_nonneg C)
    nlinarith
  have hw := costaHeight_rotated_norm l ζ
  have hlow : m * ‖w.1‖ ≤ ‖T w‖ :=
    (mul_le_mul_of_nonneg_left (norm_fst_le w) hm.le).trans (hF w)
  have hlow2 : m^2 * ((ζ 1)^2+(ζ I)^2) ≤ ‖T w‖^2 := by
    have h := (sq_le_sq₀ (mul_nonneg hm.le (norm_nonneg _)) (norm_nonneg _)).2 hlow
    have hw1 : ‖w.1‖^2 = (ζ 1)^2+(ζ I)^2 := hw.1
    nlinarith [hw1]
  have hproduct : m^2 * ‖ξ‖^2 ≤ 4*C^2 * ‖T w‖^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hx (sq_nonneg m)
    have h₂ := mul_le_mul_of_nonneg_left hlow2 (show 0 ≤ 4*C^2 by positivity)
    nlinarith
  have hformula := costaGTChartHeightOperator_symbol_formula s E A F p J H ξ
  change _ = s * ‖ζ 1 • T (flowJetTangent l I) - ζ I • T (flowJetTangent l 1)‖^2 at hformula
  have hTw : T w = ζ 1 • T (flowJetTangent l I) - ζ I • T (flowJetTangent l 1) := by
    simp [w]
  rw [← hTw] at hformula
  rw [hformula]
  have hden : 0 < 4*C^2 := by positivity
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hden).2
  nlinarith [mul_le_mul_of_nonneg_left hproduct hs.le]

/-- The normalization `s ρ²` cancels the actual chart scale in the lower
symbol bound. The remaining hypothesis is an explicit lower bound for the
physical height-kernel differential. -/
theorem costaActualGTChart_normalized_symbol_lower_of_kernel
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (s : ℝ) (hs : 0 < s) (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare)
    (m : ℝ) (hm : 0 < m)
    (hkernel : ∀ w : ℂ × ℝ, m * ‖w‖ ≤
      ‖fderiv ℝ (costaArticleSectionKernel D)
        (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart a,s * W.problem.solution a) w‖)
    (ξ : CostaGTPlane →L[ℝ] ℝ) :
    let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
    let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
      W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
    let Q := costaGTChartHeightOperator s E (iteratedFDeriv ℝ 2 ψ a)
      (costaArticleSectionKernel D) (ψ a,s * W.problem.solution a) (W.problem.solutionGradient a)
    (m^2 * Real.pi^2 / 576) * ‖ξ‖^2 ≤
      (s * W.rho^2) * (Q (W.problem.solutionHessian a + costaGTChartRankOne ξ) -
        Q (W.problem.solutionHessian a)) := by
  intro ψ E Q
  have hρ := W.rho_pos
  let C := 12 * s * W.rho / Real.pi
  have hC : 0 < C := by dsimp [C]; positivity
  have hE : ‖E.toContinuousLinearMap‖ ≤ C := by
    change ‖fderiv ℝ ψ a‖ ≤ C
    exact costaGTPhysicalArticleMap_fderiv_norm_le s hs W.rho W.rho_pos W.rho_le
      W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.speed_upper W.acceleration_bound a ha
  have hbase := costaGTChartHeightOperator_symbol_lower_of_kernel s m C hs hm hC E hE
    (iteratedFDeriv ℝ 2 ψ a) (costaArticleSectionKernel D)
    (ψ a,s * W.problem.solution a) hkernel (W.problem.solutionGradient a)
    (W.problem.solutionHessian a) ξ
  have hmul := mul_le_mul_of_nonneg_left hbase (show 0 ≤ s * W.rho^2 by positivity)
  have hcoeff : (s * W.rho^2) * (s * m^2 / (4*C^2)) = m^2 * Real.pi^2 / 576 := by
    dsimp [C]
    field_simp [ne_of_gt hs,ne_of_gt hρ,Real.pi_ne_zero] <;> ring
  calc
    (m^2 * Real.pi^2 / 576) * ‖ξ‖^2 =
        (s * W.rho^2) * ((s*m^2/(4*C^2)) * ‖ξ‖^2) := by rw [← hcoeff]; ring
    _ ≤ _ := hmul

end SteklovLean.Costa
