module

public import SteklovLean.Costa.MeridianChartForwardJets
public import SteklovLean.Costa.MeridianChartNormalizedHessian
public import SteklovLean.Costa.MeridianChartNormalizedInverse
public import SteklovLean.Costa.MeridianChartPhysicalReading

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric
open scoped NNReal
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000

/-- On the true chart, normalized physical acceleration is bounded by the
flat gradient, retaining the small chart radius rather than the full source
norm. -/
theorem costaActualGTChart_normalizedAccelerationHessian_le_flatGradient
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ e > 0, ∀ s (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α),
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K)
        (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
      ‖costaGTNormalizedAccelerationHessian ((s*W.rho) • E.symm.toContinuousLinearMap)
        (s⁻¹ • iteratedFDeriv ℝ 2 ψ a)
        (costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient a))‖ ≤
        (8192*Real.pi^2) * ‖W.problem.solutionGradient a‖ := by
  obtain ⟨C,e,he,hA⟩ := costaActualGTChart_forwardAcceleration_normalized_bounds H α hα K
  refine ⟨e,he,?_⟩
  intro s hs hse u t₀ W a ha ψ E
  obtain ⟨R,hRspec,hRbound,hRlip⟩ := costaActualGTChart_normalizedInverse_lipschitz H α K s hs u t₀ W
  let J := W.problem.solutionGradient a
  let G := costaGTPhysicalGradientFromJet s E J
  let Q := s⁻¹ • iteratedFDeriv ℝ 2 ψ a
  let MR : ℝ := 4*Real.pi
  let MA : ℝ := (128/Real.pi)*W.rho^2
  have hMR : 0 ≤ MR := by dsimp [MR]; positivity
  have hMA : 0 ≤ MA := by dsimp [MA]; positivity
  have hR : ‖(s*W.rho) • E.symm.toContinuousLinearMap‖ ≤ MR := by
    rw [← hRspec a ha]
    exact hRbound a ha
  have hQ : ‖Q‖ ≤ MA := (hA s hs hse u t₀ W).1 a ha
  have hscale : 0 < s*W.rho := mul_pos hs W.rho_pos
  have hB : ‖E.symm.toContinuousLinearMap‖ ≤ (s*W.rho)⁻¹ * MR := by
    have h := ContinuousLinearMap.opNorm_smul_le (s*W.rho)⁻¹
      ((s*W.rho) • E.symm.toContinuousLinearMap)
    simp only [← smul_assoc, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt hscale), one_smul,
      norm_inv, Real.norm_eq_abs, abs_of_pos hscale] at h
    exact h.trans (mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr hscale.le))
  have hG : ‖G‖ ≤ (4*Real.pi/W.rho)*‖J‖ := by
    have hg := ContinuousLinearMap.opNorm_smul_le s (J.comp E.symm.toContinuousLinearMap)
    have hc := J.opNorm_comp_le E.symm.toContinuousLinearMap
    have hm := mul_le_mul_of_nonneg_left hc hs.le
    have hj := mul_le_mul_of_nonneg_left hB (norm_nonneg J)
    have hs' := mul_le_mul_of_nonneg_left hj hs.le
    rw [Real.norm_eq_abs,abs_of_pos hs] at hg
    calc
      ‖G‖ ≤ s * ‖J.comp E.symm.toContinuousLinearMap‖ := hg
      _ ≤ s * (‖J‖ * ‖E.symm.toContinuousLinearMap‖) := hm
      _ ≤ s * (‖J‖ * ((s*W.rho)⁻¹*MR)) := hs'
      _ = (4*Real.pi/W.rho)*‖J‖ := by dsimp [MR]; field_simp
  let CML := Q.compContinuousLinearMap (fun _ => (s*W.rho) • E.symm.toContinuousLinearMap)
  have hCML : ‖CML‖ ≤ MA*MR^2 := by
    have hh := Q.norm_compContinuousLinearMap_le (fun _ => (s*W.rho) • E.symm.toContinuousLinearMap)
    simp only [Fin.prod_univ_two] at hh
    have hr2 : ‖(s*W.rho) • E.symm.toContinuousLinearMap‖ *
        ‖(s*W.rho) • E.symm.toContinuousLinearMap‖ ≤ MR*MR :=
      mul_le_mul hR hR (norm_nonneg _) hMR
    have hm := mul_le_mul hQ hr2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hMA
    exact hh.trans (by nlinarith only [hm])
  have hU : ‖costaGTNormalizedAccelerationHessian ((s*W.rho) • E.symm.toContinuousLinearMap)
      Q G‖ ≤ ((4*Real.pi/W.rho)*‖J‖)*(MA*MR^2) := by
    have hh := G.norm_compContinuousMultilinearMap_le CML
    have hG0 : 0 ≤ (4*Real.pi/W.rho)*‖J‖ :=
      mul_nonneg (div_nonneg (by positivity) W.rho_pos.le) (norm_nonneg J)
    have hm := mul_le_mul hG hCML (norm_nonneg _) hG0
    change ‖costaGTFin2HessianCurry (G.compContinuousMultilinearMap CML)‖ ≤ _
    rw [show ‖costaGTFin2HessianCurry (G.compContinuousMultilinearMap CML)‖ =
        ‖G.compContinuousMultilinearMap CML‖ by
      simp only [costaGTFin2HessianCurry, ContinuousMultilinearMap.curryRight_norm,
        ContinuousMultilinearMap.curry0_norm]]
    exact hh.trans hm
  have hρ1 : W.rho ≤ 1 := W.rho_le.trans (by norm_num)
  have hconstant : ((4*Real.pi/W.rho)*‖J‖)*(MA*MR^2) =
      (8192*Real.pi^2)*W.rho*‖J‖ := by
    dsimp [MA,MR]
    field_simp
    <;> ring
  rw [hconstant] at hU
  have hfinish : (8192*Real.pi^2)*W.rho*‖J‖ ≤ (8192*Real.pi^2)*‖J‖ := by
    have hh := mul_le_mul_of_nonneg_right hρ1 (norm_nonneg J)
    simpa only [mul_one, one_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left hh (show 0 ≤ (8192:ℝ)*Real.pi^2 by positivity)
  exact hU.trans hfinish

/-- The true physical Hessian is bounded, after normalization, by the flat
Hessian and the flat gradient; no global source norm appears. -/
theorem costaActualGTChart_physicalHessian_le_flatJets
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ e > 0, ∀ s (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α),
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K)
        (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare),
      (s*W.rho^2)*‖costaActualGTPhysicalHessianReading H s hs α u
        (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart a)‖ ≤
        (4*Real.pi)^2*‖W.problem.solutionHessian a‖ +
          (8192*Real.pi^2)*‖W.problem.solutionGradient a‖ := by
  obtain ⟨e,he,hacc⟩ := costaActualGTChart_normalizedAccelerationHessian_le_flatGradient H α hα K
  refine ⟨e,he,?_⟩
  intro s hs hse u t₀ W a ha
  obtain ⟨R,hRspec,hRbound,hRlip⟩ := costaActualGTChart_normalizedInverse_lipschitz H α K s hs u t₀ W
  let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
  let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
    W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
  have hR : ‖(s*W.rho) • E.symm.toContinuousLinearMap‖ ≤ 4*Real.pi := by
    rw [← hRspec a ha]
    exact hRbound a ha
  have hu := hacc s hs hse u t₀ W a ha
  have hh := costaGTPhysicalHessianFromJet_normalized_norm_le s W.rho (ne_of_gt hs) E
    (W.problem.solutionGradient a) (W.problem.solutionHessian a) (iteratedFDeriv ℝ 2 ψ a)
  rw [← costaActualGTChart_physicalHessian_eq_jet H α K s hs u t₀ W a ha] at hh
  have ht : 0 < s*W.rho^2 := mul_pos hs (sq_pos_of_pos W.rho_pos)
  have hscale := ContinuousLinearMap.opNorm_smul_le (s*W.rho^2)⁻¹
    ((s*W.rho^2) • costaActualGTPhysicalHessianReading H s hs α u (ψ a))
  simp only [← smul_assoc, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt ht), one_smul,
    norm_inv, Real.norm_eq_abs, abs_of_pos ht] at hscale
  have hscale' : (s*W.rho^2) * ‖costaActualGTPhysicalHessianReading H s hs α u (ψ a)‖ ≤
      ‖(s*W.rho^2) • costaActualGTPhysicalHessianReading H s hs α u (ψ a)‖ := by
    have q := mul_le_mul_of_nonneg_left hscale ht.le
    have ht' : (s*W.rho^2) * ((s*W.rho^2)⁻¹ *
        ‖(s*W.rho^2) • costaActualGTPhysicalHessianReading H s hs α u (ψ a)‖) =
        ‖(s*W.rho^2) • costaActualGTPhysicalHessianReading H s hs α u (ψ a)‖ := by
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht), one_mul]
    linarith
  have hr2 : ‖(s*W.rho) • E.symm.toContinuousLinearMap‖^2 ≤ (4*Real.pi)^2 := by
    nlinarith [hR, norm_nonneg ((s*W.rho) • E.symm.toContinuousLinearMap), Real.pi_pos]
  calc
    _ ≤ ‖(s*W.rho^2) • costaActualGTPhysicalHessianReading H s hs α u (ψ a)‖ := hscale'
    _ ≤ ‖W.problem.solutionHessian a‖ * ‖(s*W.rho) • E.symm.toContinuousLinearMap‖^2 +
        ‖costaGTNormalizedAccelerationHessian ((s*W.rho) • E.symm.toContinuousLinearMap)
          (s⁻¹ • iteratedFDeriv ℝ 2 ψ a)
          (costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient a))‖ := hh
    _ ≤ ‖W.problem.solutionHessian a‖ * (4*Real.pi)^2 +
        (8192*Real.pi^2)*‖W.problem.solutionGradient a‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hr2 (norm_nonneg _)) hu
    _ = _ := by ring

end SteklovLean.Costa
