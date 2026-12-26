module

public import SteklovLean.Costa.MeridianChartAccelerationSharpHolder
public import SteklovLean.Costa.MeridianChartNormalizedHessian
public import SteklovLean.Costa.MeridianChartPhysicalReading

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric
open scoped NNReal ENNReal
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000

/-- Transfer a flat Hessian Hölder estimate to the actual physical Hessian,
with the physical scale and the genuine chart acceleration retained. -/
theorem costaActualGTChart_normalized_physicalHessian_holder_flatJets
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1)
    (K : CostaGTFlatObliqueControls) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ≥0, ∃ e > 0, ∀ s (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α),
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K),
      r ≤ W.rho → ∀ T : ℝ≥0,
      HolderOnWith T α W.problem.solutionHessian costaGTInnerHalfSquare →
      (∀ a ∈ costaGTInnerHalfSquare, ‖W.problem.solutionGradient a‖ ≤ (T : ℝ)) →
      (∀ a ∈ costaGTInnerHalfSquare, ‖W.problem.solutionHessian a‖ ≤ (T : ℝ)) →
      HolderOnWith
        (Real.toNNReal (‖(1 : ℝ)‖ *
          ((Real.toNNReal ((T : ℝ)*(4*Real.pi)^2 +
            (T : ℝ)*2*(256*Real.pi)*(4*Real.pi)) : ℝ) +
            ((C * T : ℝ≥0) : ℝ)))) α
        (fun a => (s*W.rho^2) • costaActualGTPhysicalHessianReading H s hs α u
          (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart a))
        costaGTInnerHalfSquare := by
  obtain ⟨M,C,e,he,hacc⟩ := costaActualGTChart_normalizedAccelerationHessian_norm_holder_flatJets H α hα K r hr
  refine ⟨C,e,he,?_⟩
  intro s hs hse u t₀ W hrl T hH hGbound hHbound
  obtain ⟨U,hUspec,hUbound,hUholder⟩ := hacc s hs hse u t₀ W hrl T hGbound hHbound
  obtain ⟨R,hRspec,hRbound,hRlip⟩ := costaActualGTChart_normalizedInverse_lipschitz H α K s hs u t₀ W
  have hsub : costaGTInnerHalfSquare ⊆ costaGTOuterHalfSquare := by
    intro p hp
    rcases hp with ⟨hx, hy⟩
    constructor
    · constructor <;> linarith [hx.1, hx.2]
    · constructor <;> linarith [hy.1, hy.2]
  have hdiam : ∀ p ∈ costaGTInnerHalfSquare, ∀ q ∈ costaGTInnerHalfSquare, edist p q ≤ 1 := by
    intro p hp q hq
    rw [edist_dist, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (costaGTOuterHalfSquare_diameter p (hsub hp) q (hsub hq))
  let MR : ℝ≥0 := Real.toNNReal (4*Real.pi)
  let KR : ℝ≥0 := Real.toNNReal (256*Real.pi)
  have hRbound' (a) (ha : a ∈ costaGTInnerHalfSquare) : ‖R a‖ ≤ (MR : ℝ) := by
    simpa [MR, Real.coe_toNNReal _ (by positivity : 0 ≤ 4*Real.pi)] using hRbound a (hsub ha)
  have hRlip' : LipschitzOnWith KR R costaGTInnerHalfSquare := hRlip.mono hsub
  let P := fun a => (W.problem.solutionHessian a).compContinuousLinearMap (fun _ => R a)
  let KP : ℝ≥0 := Real.toNNReal ((T : ℝ)*(4*Real.pi)^2 +
    (T : ℝ)*2*(256*Real.pi)*(4*Real.pi))
  have hP : HolderOnWith KP α P costaGTInnerHalfSquare := by
    have h := costa_holderOnWith_cmlm_fin2_compContinuousLinearMap
      costaGTInnerHalfSquare α T KR T MR W.problem.solutionHessian R hH hRlip'
      hHbound hRbound' hdiam hα
    simpa [P,KP,MR,KR,Real.coe_toNNReal _ (by positivity : 0 ≤ 4*Real.pi),
      Real.coe_toNNReal _ (by positivity : 0 ≤ 256*Real.pi)] using h
  let Q := fun a => costaGTFin2HessianCurry (P a)
  have hQ : HolderOnWith KP α Q costaGTInnerHalfSquare := by
    have h := costaGTFin2HessianCurry_lipschitz.holderWith.comp_holderOnWith hP
    simpa [Q,Function.comp_def] using h
  have hsum := costa_holderOnWith_smul_sub costaGTInnerHalfSquare α KP
    (C * T) 1 Q U hQ hUholder
  have heq (a) (ha : a ∈ costaGTInnerHalfSquare) :
      (s*W.rho^2) • costaActualGTPhysicalHessianReading H s hs α u
        (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart a) = Q a - U a := by
    have hao := hsub ha
    let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
    let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
      W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a hao
    rw [costaActualGTChart_physicalHessian_eq_jet H α K s hs u t₀ W a hao,
      costaGTPhysicalHessianFromJet_normalized s W.rho (ne_of_gt hs)]
    change _ = costaGTFin2HessianCurry ((W.problem.solutionHessian a).compContinuousLinearMap
      (fun _ => R a)) - U a
    rw [hRspec a hao, hUspec a hao]
  intro a ha b hb
  dsimp only
  rw [heq a ha, heq b hb]
  simpa [KP] using hsum a ha b hb

end SteklovLean.Costa
