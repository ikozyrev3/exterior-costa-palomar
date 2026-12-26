module

public import SteklovLean.Costa.MeridianChartForwardJets
public import SteklovLean.Costa.MeridianChartNormalizedInverse
public import SteklovLean.Costa.MeridianChartNormalizedLower
public import SteklovLean.Costa.MeridianPhysicalGradientSharpHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric
open scoped NNReal ENNReal
set_option maxHeartbeats 8000000

/-- On actual small assembled charts, the normalized chart-acceleration
correction to the physical Hessian has norm and Hölder bounds proportional to a common bound on the actual flat gradient and Hessian, with a positive chart-radius lower bound.
The correction is constructed from the actual chart and source gradient. -/
theorem costaActualGTChart_normalizedAccelerationHessian_norm_holder_flatJets
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1)
    (K : CostaGTFlatObliqueControls) (r : ℝ) (hr : 0 < r) :
    ∃ M : ℝ≥0, ∃ C : ℝ≥0, ∃ e > 0, ∀ s (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α),
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K), r ≤ W.rho →
      ∀ T : ℝ≥0, (∀ p ∈ costaGTInnerHalfSquare, ‖W.problem.solutionGradient p‖ ≤ (T : ℝ)) →
      (∀ p ∈ costaGTInnerHalfSquare, ‖W.problem.solutionHessian p‖ ≤ (T : ℝ)) →
      ∃ U : CostaGTPlane → ℂ →L[ℝ] ℂ →L[ℝ] ℝ,
        (∀ a (ha : a ∈ costaGTOuterHalfSquare),
          let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
          let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
          U a = costaGTNormalizedAccelerationHessian ((s*W.rho) • E.symm.toContinuousLinearMap)
            (s⁻¹ • iteratedFDeriv ℝ 2 ψ a)
            (costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient a))) ∧
        (∀ a ∈ costaGTInnerHalfSquare, ‖U a‖ ≤ (M : ℝ) * (T : ℝ)) ∧
        HolderOnWith (C * T) α U costaGTInnerHalfSquare := by
  obtain ⟨KA,e,he,hA⟩ := costaActualGTChart_forwardAcceleration_normalized_bounds H α hα K
  let B : ℝ := 128 / Real.pi
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let Gc : ℝ := 4*Real.pi/r+2048*Real.pi
  let Gb : ℝ := 4*Real.pi/r
  have hGc : 0 ≤ Gc := by dsimp [Gc]; positivity
  let MA : ℝ≥0 := Real.toNNReal B
  let MR : ℝ≥0 := Real.toNNReal (4*Real.pi)
  let KR : ℝ≥0 := Real.toNNReal (256*Real.pi)
  let KG : ℝ≥0 := Real.toNNReal Gc
  let MG : ℝ≥0 := Real.toNNReal Gb
  let MD : ℝ≥0 := Real.toNNReal ((MA : ℝ) * (MR : ℝ)^2)
  let KD : ℝ≥0 := Real.toNNReal ((KA : ℝ) * (MR : ℝ)^2 + (MA : ℝ)*2*(KR : ℝ)*(MR : ℝ))
  let KU : ℝ≥0 := Real.toNNReal ((KG : ℝ)*(MD : ℝ) + (MG : ℝ)*(KD : ℝ))
  let MU : ℝ≥0 := Real.toNNReal ((MG : ℝ)*(MD : ℝ))
  refine ⟨MU,KU,e,he,?_⟩
  intro s hs hse u t₀ W hrl T hgradient hhessian
  let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
  let A := fun a => s⁻¹ • iteratedFDeriv ℝ 2 ψ a
  have hρ := W.rho_pos
  have hρ1 : W.rho ≤ 1 := by linarith only [W.rho_le]
  have hρsq : W.rho^2 ≤ 1 := by nlinarith only [hρ1,hρ.le,sq_nonneg (W.rho-1)]
  have hsub : costaGTInnerHalfSquare ⊆ costaGTOuterHalfSquare := by
    intro p hp
    rcases hp with ⟨hx,hy⟩
    constructor <;> constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have hdiam : ∀ p ∈ costaGTInnerHalfSquare, ∀ q ∈ costaGTInnerHalfSquare, edist p q ≤ 1 := by
    intro p hp q hq
    rw [edist_dist,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (costaGTOuterHalfSquare_diameter p (hsub hp) q (hsub hq))
  obtain ⟨R,hRspec,hRbound,hRlip⟩ := costaActualGTChart_normalizedInverse_lipschitz H α K s hs u t₀ W
  have hRbound' (a) (ha : a ∈ costaGTInnerHalfSquare) : ‖R a‖ ≤ (MR : ℝ) := by
    simpa [MR,Real.coe_toNNReal _ (by positivity : 0 ≤ 4*Real.pi)] using hRbound a (hsub ha)
  have hRlip' : LipschitzOnWith KR R costaGTInnerHalfSquare := hRlip.mono hsub
  obtain ⟨G,hGspec,hGholder,hGholder'⟩ :=
    costaActualGTChart_physicalGradient_holder_of_flatJets H α hα K s hs u t₀ W T hgradient hhessian
  have hdiv : 4*Real.pi/W.rho ≤ 4*Real.pi/r := by
    exact div_le_div_of_nonneg_left (by positivity) hr hrl
  have hG : HolderOnWith (KG * T) α G costaGTInnerHalfSquare := by
    apply hGholder'.mono_const
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_mul, KG, Real.coe_toNNReal _ hGc,
      Real.coe_toNNReal _ (by positivity : 0 ≤ (4*Real.pi/W.rho + 2048*Real.pi)*(T : ℝ))]
    exact mul_le_mul_of_nonneg_right (by dsimp [Gc]; linarith) (NNReal.coe_nonneg T)
  have hGbound (a) (ha : a ∈ costaGTInnerHalfSquare) : ‖G a‖ ≤ (MG : ℝ) * (T : ℝ) := by
    rw [show (MG : ℝ) = Gb from Real.coe_toNNReal _ (by dsimp [Gb]; positivity)]
    exact (hGholder a ha).trans (mul_le_mul_of_nonneg_right (by dsimp [Gb]; exact hdiv) (NNReal.coe_nonneg T))
  have hAraw := hA s hs hse u t₀ W
  have hAholder : HolderOnWith KA α A costaGTInnerHalfSquare := by
    apply (hAraw.2.mono hsub).mono_const
    have hr : Real.toNNReal W.rho ≤ 1 := by
      apply NNReal.coe_le_coe.mp
      simpa [Real.coe_toNNReal _ hρ.le] using hρ1
    calc
      KA * (Real.toNNReal W.rho)^2 ≤ KA * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hr) (by positivity)
      _ = KA := mul_one KA
  have hAbound (a) (ha : a ∈ costaGTInnerHalfSquare) : ‖A a‖ ≤ (MA : ℝ) := by
    have hh := hAraw.1 a (hsub ha)
    rw [Real.coe_toNNReal _ hB]
    exact hh.trans (by nlinarith only [hρsq,hB])
  let D := fun a => (A a).compContinuousLinearMap (fun _ => R a)
  have hDholder : HolderOnWith KD α D costaGTInnerHalfSquare := by
    exact costa_holderOnWith_cmlm_fin2_compContinuousLinearMap costaGTInnerHalfSquare α KA KR MA MR
      A R hAholder hRlip' hAbound hRbound' hdiam hα
  have hDbound (a) (ha : a ∈ costaGTInnerHalfSquare) : ‖D a‖ ≤ (MD : ℝ) := by
    have hh := (A a).norm_compContinuousLinearMap_le (fun _ => R a)
    simp only [Fin.prod_univ_two] at hh
    have hm : ‖R a‖ * ‖R a‖ ≤ (MR : ℝ) * (MR : ℝ) :=
      mul_le_mul (hRbound' a ha) (hRbound' a ha) (norm_nonneg _) (by positivity)
    have ht := mul_le_mul (hAbound a ha) hm (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity : 0 ≤ (MA : ℝ))
    rw [show (MD : ℝ) = (MA : ℝ) * (MR : ℝ)^2 from Real.coe_toNNReal _ (by positivity)]
    exact hh.trans (by nlinarith only [ht])
  let Q := fun a => (G a).compContinuousMultilinearMap (D a)
  have hQholder : HolderOnWith (KU * T) α Q costaGTInnerHalfSquare := by
    have hh := costa_holderOnWith_clm_compContinuousMultilinearMap_fin2
      costaGTInnerHalfSquare α (KG * T) KD (MG * T) MD G D hG hDholder
      (by simpa only [NNReal.coe_mul] using hGbound) hDbound
    convert hh using 1
    apply NNReal.coe_injective
    dsimp only [KU]
    simp only [NNReal.coe_mul]
    repeat' rw [Real.coe_toNNReal _ (by positivity)]
    ring
  let U := fun a => costaGTFin2HessianCurry (Q a)
  have hUholder : HolderOnWith (KU * T) α U costaGTInnerHalfSquare := by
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
    have hbound := mul_le_mul (hGbound a ha) (hDbound a ha) (norm_nonneg _) (by positivity : 0 ≤ (MG : ℝ) * (T : ℝ))
    change ‖costaGTFin2HessianCurry (Q a)‖ ≤ _
    rw [show ‖costaGTFin2HessianCurry (Q a)‖ = ‖Q a‖ by
      simp only [costaGTFin2HessianCurry,ContinuousMultilinearMap.curryRight_norm,
        ContinuousMultilinearMap.curry0_norm]]
    rw [show (MU : ℝ) = (MG : ℝ)*(MD : ℝ) from Real.coe_toNNReal _ (by positivity)]
    exact hh.trans (by nlinarith only [hbound])

end SteklovLean.Costa
