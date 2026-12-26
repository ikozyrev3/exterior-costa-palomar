module

public import SteklovLean.Costa.FlowHeightFlatHolder
public import SteklovLean.Costa.MeridianActualChartJets

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric
open scoped NNReal ENNReal
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000

/-- Transfer flat gradient and Hessian bounds to the actual physical gradient
with explicit chart radius and no source-norm loss. -/
theorem costaActualGTChart_physicalGradient_holder_of_flatJets
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1)
    (K : CostaGTFlatObliqueControls) (s : ℝ) (hs : 0 < s)
    (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K) (T : ℝ≥0)
    (hgradient : ∀ p ∈ costaGTInnerHalfSquare, ‖W.problem.solutionGradient p‖ ≤ (T : ℝ))
    (hhessian : ∀ p ∈ costaGTInnerHalfSquare, ‖W.problem.solutionHessian p‖ ≤ (T : ℝ)) :
    ∃ G : CostaGTPlane → ℂ →L[ℝ] ℝ,
      (∀ p (hp : p ∈ costaGTOuterHalfSquare),
        G p = costaGTPhysicalGradientFromJet s
          (costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound p hp)
          (W.problem.solutionGradient p)) ∧
      (∀ p ∈ costaGTInnerHalfSquare, ‖G p‖ ≤ (4*Real.pi/W.rho)*(T : ℝ)) ∧
      HolderOnWith (Real.toNNReal ((4*Real.pi/W.rho + 2048*Real.pi)*(T : ℝ)))
        α G costaGTInnerHalfSquare := by
  have hρ := W.rho_pos
  let KA : ℝ≥0 := T
  let MA : ℝ≥0 := T
  let MB : ℝ≥0 := Real.toNNReal (4 * Real.pi / (s * W.rho))
  let KB : ℝ≥0 := Real.toNNReal (2048 * Real.pi / s)
  have hMB : (MB : ℝ) = 4 * Real.pi / (s * W.rho) := by exact Real.coe_toNNReal _ (by positivity)
  have hKB : (KB : ℝ) = 2048 * Real.pi / s := by exact Real.coe_toNNReal _ (by positivity)
  have hsub : costaGTInnerHalfSquare ⊆ costaGTOuterHalfSquare := by
    intro p hp
    rcases hp with ⟨hx,hy⟩
    constructor <;> constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have hdiam : ∀ p ∈ costaGTInnerHalfSquare, ∀ q ∈ costaGTInnerHalfSquare, edist p q ≤ 1 := by
    intro p hp q hq
    have h := costaGTOuterHalfSquare_diameter p (hsub hp) q (hsub hq)
    rw [edist_dist,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h
  obtain ⟨B,hBspec,hBlip⟩ := costaGTPhysicalArticleMap_fderivInverse_lipschitzOnWith
    s hs W.rho W.rho_pos W.rho_le W.gamma W.gamma_smooth t₀ W.chart
    W.speed_lower W.speed_upper W.acceleration_bound
  have hA : HolderOnWith KA α W.problem.solutionGradient costaGTInnerHalfSquare := by
    have hh := costaActualGTWeightedSourceLocalSolution_gradient_holderOnWith H s hs α hα u
      W.gamma t₀ W.rho W.delta W.chart W.rho_pos W.delta_pos W.rho_eq W.delta_small
      W.level_closed W.level_interior T (by
        intro p hp
        have h := hhessian p hp
        rw [W.problem_hessian_eq,W.problem_solution_eq] at h
        exact h)
    simpa only [KA, W.problem_gradient_eq] using hh
  have hAbound : ∀ p ∈ costaGTInnerHalfSquare, ‖W.problem.solutionGradient p‖ ≤ (MA : ℝ) := hgradient
  have hBbound : ∀ p ∈ costaGTInnerHalfSquare, ‖B p‖ ≤ (MB : ℝ) := by
    intro p hp
    rw [hBspec p (hsub hp),hMB]
    let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
      W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound p (hsub hp)
    change ‖E.symm.toContinuousLinearMap‖ ≤ _
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    obtain ⟨v,hv,hvbound⟩ := costaGTPhysicalArticleMap_fderiv_preimage_bound
      s hs W.rho W.rho_pos W.rho_le W.gamma W.gamma_smooth t₀ W.chart
      W.speed_lower W.acceleration_bound p (hsub hp) z
    have he : E.symm z = v := by
      apply E.injective
      rw [E.apply_symm_apply]
      exact hv.symm
    change ‖E.symm z‖ ≤ _
    rw [he]
    exact hvbound
  have hcomp := costa_holderOnWith_clm_compContinuousLinearMap costaGTInnerHalfSquare
    α KA KB MA MB W.problem.solutionGradient B hA (hBlip.mono hsub) hAbound hBbound hdiam hα
  let G := fun p => s • ((W.problem.solutionGradient p).comp (B p))
  refine ⟨G,?_,?_,?_⟩
  · intro p hp
    change s • ((W.problem.solutionGradient p).comp (B p)) = _
    rw [hBspec p hp]
    rfl
  · intro p hp
    have hG := ContinuousLinearMap.opNorm_smul_le s ((W.problem.solutionGradient p).comp (B p))
    have hcomp := (W.problem.solutionGradient p).opNorm_comp_le (B p)
    have hm := mul_le_mul (hAbound p hp) (hBbound p hp) (norm_nonneg _) (NNReal.coe_nonneg MA)
    rw [Real.norm_eq_abs,abs_of_pos hs] at hG
    change ‖s • ((W.problem.solutionGradient p).comp (B p))‖ ≤ _
    calc
      _ ≤ s*‖(W.problem.solutionGradient p).comp (B p)‖ := hG
      _ ≤ s*(‖W.problem.solutionGradient p‖*‖B p‖) := mul_le_mul_of_nonneg_left hcomp hs.le
      _ ≤ s*((MA : ℝ)*(MB : ℝ)) := mul_le_mul_of_nonneg_left hm hs.le
      _ = (4*Real.pi/W.rho)*(T : ℝ) := by
        rw [hMB]
        dsimp [MA]
        field_simp
        <;> ring
  · apply costaHolderOnWith_of_dist_bound
    intro p hp q hq
    have hd := hcomp.dist_le hp hq
    have hnonneg : 0 ≤ (KA : ℝ) * (MB : ℝ) + (MA : ℝ) * (KB : ℝ) := by positivity
    rw [Real.coe_toNNReal _ hnonneg] at hd
    have hscale : dist (G p) (G q) = s *
        dist ((W.problem.solutionGradient p).comp (B p)) ((W.problem.solutionGradient q).comp (B q)) := by
      change dist (s • ((W.problem.solutionGradient p).comp (B p)))
        (s • ((W.problem.solutionGradient q).comp (B q))) = _
      exact (dist_smul₀ s ((W.problem.solutionGradient p).comp (B p))
        ((W.problem.solutionGradient q).comp (B q))).trans (by rw [Real.norm_eq_abs,abs_of_pos hs])
    rw [hscale]
    calc
      _ ≤ s * (((KA : ℝ) * (MB : ℝ) + (MA : ℝ) * (KB : ℝ)) * dist p q ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left hd hs.le
      _ = ((4*Real.pi/W.rho + 2048*Real.pi)*(T : ℝ)) * dist p q ^ (α : ℝ) := by
        rw [hMB,hKB]
        dsimp [KA,MA]
        field_simp [ne_of_gt hs,ne_of_gt hρ,Real.pi_ne_zero]
        <;> ring

end SteklovLean.Costa
