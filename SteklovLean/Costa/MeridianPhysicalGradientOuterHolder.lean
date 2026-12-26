module

public import SteklovLean.Costa.MeridianActualChartJets
public import SteklovLean.Costa.MeridianChartSourceGradientOuter

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric
open scoped NNReal ENNReal
set_option maxHeartbeats 6000000

/-- The true physical source gradient, read through the actual inverse GT
chart, has a scale-uniform Hölder bound on the inner closed half-square. -/
theorem costaActualGTChart_physicalGradient_holder_outer
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1)
    (K : CostaGTFlatObliqueControls) (s : ℝ) (hs : 0 < s)
    (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K) :
    ∃ G : CostaGTPlane → ℂ →L[ℝ] ℝ,
      (∀ p (hp : p ∈ costaGTOuterHalfSquare),
        G p = costaGTPhysicalGradientFromJet s
          (costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound p hp)
          (W.problem.solutionGradient p)) ∧
      HolderOnWith (Real.toNNReal
        ((4 * Real.pi * (144 / Real.pi^2 + 128 / Real.pi) + 24576) * W.rho * ‖u‖))
        α G costaGTOuterHalfSquare := by
  let C : ℝ := 144 / Real.pi^2 + 128 / Real.pi
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hρ := W.rho_pos
  let KA : ℝ≥0 := Real.toNNReal (C * W.rho^2 * ‖u‖)
  let MA : ℝ≥0 := Real.toNNReal ((12 / Real.pi) * W.rho * ‖u‖)
  let MB : ℝ≥0 := Real.toNNReal (4 * Real.pi / (s * W.rho))
  let KB : ℝ≥0 := Real.toNNReal (2048 * Real.pi / s)
  have hKA : (KA : ℝ) = C * W.rho^2 * ‖u‖ := by exact Real.coe_toNNReal _ (by positivity)
  have hMA : (MA : ℝ) = (12 / Real.pi) * W.rho * ‖u‖ := by exact Real.coe_toNNReal _ (by positivity)
  have hMB : (MB : ℝ) = 4 * Real.pi / (s * W.rho) := by exact Real.coe_toNNReal _ (by positivity)
  have hKB : (KB : ℝ) = 2048 * Real.pi / s := by exact Real.coe_toNNReal _ (by positivity)
  have hsub : costaGTOuterHalfSquare ⊆ costaGTOuterHalfSquare := Set.Subset.rfl
  have hdiam : ∀ p ∈ costaGTOuterHalfSquare, ∀ q ∈ costaGTOuterHalfSquare, edist p q ≤ 1 := by
    intro p hp q hq
    have h := costaGTOuterHalfSquare_diameter p (hsub hp) q (hsub hq)
    rw [edist_dist,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h
  obtain ⟨B,hBspec,hBlip⟩ := costaGTPhysicalArticleMap_fderivInverse_lipschitzOnWith
    s hs W.rho W.rho_pos W.rho_le W.gamma W.gamma_smooth t₀ W.chart
    W.speed_lower W.speed_upper W.acceleration_bound
  have hA : HolderOnWith KA α W.problem.solutionGradient costaGTOuterHalfSquare := by
    simpa [KA,C] using costaActualGTChart_source_gradient_holder_outer H α hα K s hs u t₀ W
  have hAbound : ∀ p ∈ costaGTOuterHalfSquare, ‖W.problem.solutionGradient p‖ ≤ (MA : ℝ) := by
    intro p hp
    rw [hMA]
    exact costaActualGTChart_source_gradient_norm_le H α K s hs u t₀ W p (hsub hp)
  have hBbound : ∀ p ∈ costaGTOuterHalfSquare, ‖B p‖ ≤ (MB : ℝ) := by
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
  have hcomp := costa_holderOnWith_clm_compContinuousLinearMap costaGTOuterHalfSquare
    α KA KB MA MB W.problem.solutionGradient B hA (hBlip.mono hsub) hAbound hBbound hdiam hα
  let G := fun p => s • ((W.problem.solutionGradient p).comp (B p))
  refine ⟨G,?_,?_⟩
  · intro p hp
    change s • ((W.problem.solutionGradient p).comp (B p)) = _
    rw [hBspec p hp]
    rfl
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
      _ = ((4 * Real.pi * C + 24576) * W.rho * ‖u‖) * dist p q ^ (α : ℝ) := by
        rw [hKA,hMA,hMB,hKB]
        field_simp [ne_of_gt hs,ne_of_gt hρ,Real.pi_ne_zero]
        <;> ring

end SteklovLean.Costa
