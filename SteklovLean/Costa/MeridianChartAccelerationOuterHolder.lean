module

public import SteklovLean.Costa.MeridianChartForwardJets
public import SteklovLean.Costa.MeridianChartGradientBound
public import SteklovLean.Costa.MeridianChartNormalizedInverse
public import SteklovLean.Costa.MeridianChartNormalizedLower
public import SteklovLean.Costa.MeridianPhysicalGradientOuterHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric
open scoped NNReal ENNReal
set_option maxHeartbeats 8000000

/-- On actual small assembled charts, the normalized chart-acceleration
correction to the physical Hessian has a common norm and Hölder bound.
The correction is constructed from the actual chart and source gradient. -/
theorem costaActualGTChart_normalizedAccelerationHessian_holder_outer
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ M : ℝ≥0, ∃ C : ℝ≥0, ∃ e > 0, ∀ s (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α), ‖u‖ ≤ 1 →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K),
      ∃ U : CostaGTPlane → ℂ →L[ℝ] ℂ →L[ℝ] ℝ,
        (∀ a (ha : a ∈ costaGTOuterHalfSquare),
          let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
          let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
          U a = costaGTNormalizedAccelerationHessian ((s*W.rho) • E.symm.toContinuousLinearMap)
            (s⁻¹ • iteratedFDeriv ℝ 2 ψ a)
            (costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient a))) ∧
        (∀ a ∈ costaGTOuterHalfSquare, ‖U a‖ ≤ (M : ℝ)) ∧
        HolderOnWith C α U costaGTOuterHalfSquare := by
  obtain ⟨KA,e,he,hA⟩ := costaActualGTChart_forwardAcceleration_normalized_bounds H α hα K
  let B : ℝ := 128 / Real.pi
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let Gc : ℝ := 4*Real.pi*(144/Real.pi^2+128/Real.pi)+24576
  have hGc : 0 ≤ Gc := by dsimp [Gc]; positivity
  let MA : ℝ≥0 := Real.toNNReal B
  let MR : ℝ≥0 := Real.toNNReal (4*Real.pi)
  let KR : ℝ≥0 := Real.toNNReal (256*Real.pi)
  let KG : ℝ≥0 := Real.toNNReal Gc
  let MD : ℝ≥0 := Real.toNNReal ((MA : ℝ) * (MR : ℝ)^2)
  let KD : ℝ≥0 := Real.toNNReal ((KA : ℝ) * (MR : ℝ)^2 + (MA : ℝ)*2*(KR : ℝ)*(MR : ℝ))
  let KU : ℝ≥0 := Real.toNNReal ((KG : ℝ)*(MD : ℝ) + (KD : ℝ))
  refine ⟨MD,KU,e,he,?_⟩
  intro s hs hse u hu t₀ W
  let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
  let A := fun a => s⁻¹ • iteratedFDeriv ℝ 2 ψ a
  have hρ := W.rho_pos
  have hρ1 : W.rho ≤ 1 := by linarith only [W.rho_le]
  have hρsq : W.rho^2 ≤ 1 := by nlinarith only [hρ1,hρ.le,sq_nonneg (W.rho-1)]
  have hsub : costaGTOuterHalfSquare ⊆ costaGTOuterHalfSquare := Set.Subset.rfl
  have hdiam : ∀ p ∈ costaGTOuterHalfSquare, ∀ q ∈ costaGTOuterHalfSquare, edist p q ≤ 1 := by
    intro p hp q hq
    rw [edist_dist,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (costaGTOuterHalfSquare_diameter p (hsub hp) q (hsub hq))
  obtain ⟨R,hRspec,hRbound,hRlip⟩ := costaActualGTChart_normalizedInverse_lipschitz H α K s hs u t₀ W
  have hRbound' (a) (ha : a ∈ costaGTOuterHalfSquare) : ‖R a‖ ≤ (MR : ℝ) := by
    simpa [MR,Real.coe_toNNReal _ (by positivity : 0 ≤ 4*Real.pi)] using hRbound a (hsub ha)
  have hRlip' : LipschitzOnWith KR R costaGTOuterHalfSquare := hRlip.mono hsub
  obtain ⟨G,hGspec,hGholder⟩ := costaActualGTChart_physicalGradient_holder_outer H α hα K s hs u t₀ W
  have hG : HolderOnWith KG α G costaGTOuterHalfSquare := by
    apply costaHolderOnWith_of_dist_bound
    intro a ha b hb
    have hh := hGholder.dist_le ha hb
    have hc : 0 ≤ Gc*W.rho*‖u‖ := by positivity
    rw [Real.coe_toNNReal _ hc] at hh
    have hscale : Gc*W.rho*‖u‖ ≤ Gc := by
      have hr : W.rho * ‖u‖ ≤ 1 := by
        nlinarith only [hu,hρ1,hρ.le,norm_nonneg u,mul_nonneg (sub_nonneg.mpr hρ1) (norm_nonneg u)]
      nlinarith only [mul_le_mul_of_nonneg_left hr hGc]
    exact hh.trans (mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg dist_nonneg _))
  have hGbound (a) (ha : a ∈ costaGTOuterHalfSquare) : ‖G a‖ ≤ (1 : ℝ) := by
    rw [hGspec a (hsub ha)]
    exact (costaActualGTChart_physicalGradient_norm_le H α K s hs u t₀ W a (hsub ha)).trans hu
  have hAraw := hA s hs hse u t₀ W
  have hAholder : HolderOnWith KA α A costaGTOuterHalfSquare := by
    apply (hAraw.2.mono hsub).mono_const
    have hr : Real.toNNReal W.rho ≤ 1 := by
      apply NNReal.coe_le_coe.mp
      simpa [Real.coe_toNNReal _ hρ.le] using hρ1
    calc
      KA * (Real.toNNReal W.rho)^2 ≤ KA * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hr) (by positivity)
      _ = KA := mul_one KA
  have hAbound (a) (ha : a ∈ costaGTOuterHalfSquare) : ‖A a‖ ≤ (MA : ℝ) := by
    have hh := hAraw.1 a (hsub ha)
    rw [Real.coe_toNNReal _ hB]
    exact hh.trans (by nlinarith only [hρsq,hB])
  let D := fun a => (A a).compContinuousLinearMap (fun _ => R a)
  have hDholder : HolderOnWith KD α D costaGTOuterHalfSquare := by
    exact costa_holderOnWith_cmlm_fin2_compContinuousLinearMap costaGTOuterHalfSquare α KA KR MA MR
      A R hAholder hRlip' hAbound hRbound' hdiam hα
  have hDbound (a) (ha : a ∈ costaGTOuterHalfSquare) : ‖D a‖ ≤ (MD : ℝ) := by
    have hh := (A a).norm_compContinuousLinearMap_le (fun _ => R a)
    simp only [Fin.prod_univ_two] at hh
    have hm : ‖R a‖ * ‖R a‖ ≤ (MR : ℝ) * (MR : ℝ) :=
      mul_le_mul (hRbound' a ha) (hRbound' a ha) (norm_nonneg _) (by positivity)
    have ht := mul_le_mul (hAbound a ha) hm (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity : 0 ≤ (MA : ℝ))
    rw [show (MD : ℝ) = (MA : ℝ) * (MR : ℝ)^2 from Real.coe_toNNReal _ (by positivity)]
    exact hh.trans (by nlinarith only [ht])
  let Q := fun a => (G a).compContinuousMultilinearMap (D a)
  have hQholder : HolderOnWith KU α Q costaGTOuterHalfSquare := by
    simpa [KU] using costa_holderOnWith_clm_compContinuousMultilinearMap_fin2
      costaGTOuterHalfSquare α KG KD 1 MD G D hG hDholder
      (by simpa using hGbound) hDbound
  let U := fun a => costaGTFin2HessianCurry (Q a)
  have hUholder : HolderOnWith KU α U costaGTOuterHalfSquare := by
    have hh := costaGTFin2HessianCurry_lipschitz.holderWith.comp_holderOnWith hQholder
    simpa [U,Function.comp_def] using hh
  refine ⟨U,?_,?_,hUholder⟩
  · intro a ha ψ' E
    change costaGTFin2HessianCurry ((G a).compContinuousMultilinearMap
      ((A a).compContinuousLinearMap (fun _ => R a))) = _
    rw [hRspec a ha,hGspec a ha]
    rfl
  · intro a ha
    have hh := ContinuousLinearMap.norm_compContinuousMultilinearMap_le (G a) (D a)
    have hbound := mul_le_mul (hGbound a ha) (hDbound a ha) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    change ‖costaGTFin2HessianCurry (Q a)‖ ≤ _
    rw [show ‖costaGTFin2HessianCurry (Q a)‖ = ‖Q a‖ by
      simp only [costaGTFin2HessianCurry,ContinuousMultilinearMap.curryRight_norm,
        ContinuousMultilinearMap.curry0_norm]]
    exact hh.trans (by simpa using hbound)

end SteklovLean.Costa
