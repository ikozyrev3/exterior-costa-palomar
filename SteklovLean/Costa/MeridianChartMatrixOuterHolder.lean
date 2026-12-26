module

public import SteklovLean.Costa.FlowSaddleUpper
public import SteklovLean.Costa.MeridianChartGradientBound
public import SteklovLean.Costa.MeridianChartKernelHolder
public import SteklovLean.Costa.MeridianChartMatrixAlgebra
public import SteklovLean.Costa.MeridianChartNormalizedInverse
public import SteklovLean.Costa.MeridianChartSymbolUniform
public import SteklovLean.Costa.MeridianPhysicalGradientOuterHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric
open scoped NNReal ENNReal RealInnerProductSpace
set_option maxHeartbeats 8000000

/-- The actual normalized principal matrix has a single Hölder constant on
all sufficiently small assembled GT boundary charts. -/
theorem costaActualGTChart_normalized_matrix_holder_outer
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (harticle : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ C : ℝ≥0, ∃ δ > 0, ∃ e > 0, ∀ (s : ℝ) (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α), ‖u‖ ≤ δ →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K),
      ∃ Q : CostaGTPlane → ℝ × ℝ × ℝ,
        (∀ a (ha : a ∈ costaGTOuterHalfSquare),
          let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
          let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
          let P := costaGTChartSymbolFrame E (fderiv ℝ (costaArticleSectionKernel D)
            (ψ a,s * W.problem.solution a))
            (costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient a))
          Q a = (s^2*W.rho^2*inner ℝ P.1 P.1,
            s^2*W.rho^2*inner ℝ P.1 P.2,s^2*W.rho^2*inner ℝ P.2 P.2)) ∧
        HolderOnWith C α Q costaGTOuterHalfSquare := by
  obtain ⟨KT,δT,hδT,eT,heT,hT⟩ := costaActualGTChart_kernelDifferential_holder H D harticle α hα K
  obtain ⟨MT,hMT,δM,hδM,hTbound⟩ := costaArticleSectionKernel_near_saddle_uniform_upper H D harticle α
  let A : ℝ := 4*Real.pi*(144/Real.pi^2+128/Real.pi)+24576
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let KG : ℝ≥0 := Real.toNNReal A
  let KR : ℝ≥0 := Real.toNNReal (256*Real.pi)
  let M : ℝ := max (4*Real.pi) (max MT 1)
  have hM : 0 ≤ M := (by positivity : 0 ≤ 4*Real.pi) |>.trans (le_max_left _ _)
  obtain ⟨L,hL⟩ := costaNormalizedGTMatrix_lipschitz_on_ball M hM
  let N : ℝ := 1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap H) : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  let δ := min δT (min δM 1)
  let e := min eT (δM/N)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨L * max KR (max KT KG),δ,hδ,e,he,?_⟩
  intro s hs hse u hu t₀ W
  have hsT : s < eT := hse.trans_le (min_le_left _ _)
  have hsM : s*N < δM := (lt_div_iff₀ hN).mp (hse.trans_le (min_le_right _ _))
  have huT : ‖u‖ ≤ δT := hu.trans (min_le_left _ _)
  have huM : ‖u‖ ≤ δM := hu.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu1 : ‖u‖ ≤ 1 := hu.trans ((min_le_right _ _).trans (min_le_right _ _))
  let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
  let T := fun a => fderiv ℝ (costaArticleSectionKernel D) (ψ a,s * W.problem.solution a)
  have hTouter : HolderOnWith KT α T costaGTOuterHalfSquare := hT s hs hsT u huT t₀ W
  have hsub : costaGTOuterHalfSquare ⊆ costaGTOuterHalfSquare := Set.Subset.rfl
  have hdiam : ∀ p ∈ costaGTOuterHalfSquare, ∀ q ∈ costaGTOuterHalfSquare, edist p q ≤ 1 := by
    intro p hp q hq
    have hh := costaGTOuterHalfSquare_diameter p (hsub hp) q (hsub hq)
    rw [edist_dist,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hh
  obtain ⟨R,hRspec,hRbound,hRlip⟩ := costaActualGTChart_normalizedInverse_lipschitz H α K s hs u t₀ W
  have hR : HolderOnWith KR α R costaGTOuterHalfSquare := by
    simpa [KR] using ((hRlip.mono hsub).holderOnWith.of_le hdiam hα)
  obtain ⟨G,hGspec,hGholder⟩ := costaActualGTChart_physicalGradient_holder_outer H α hα K s hs u t₀ W
  have hG : HolderOnWith KG α G costaGTOuterHalfSquare := by
    apply costaHolderOnWith_of_dist_bound
    intro a ha b hb
    have hh := hGholder.dist_le ha hb
    have hρ := W.rho_pos
    have hc : 0 ≤ A*W.rho*‖u‖ := by positivity
    rw [Real.coe_toNNReal _ hc] at hh
    have hscale : A*W.rho*‖u‖ ≤ A := by
      have hρu : W.rho * ‖u‖ ≤ 1 := by
        have hh' := mul_le_mul W.rho_le hu1 (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1/8)
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hρu hA]
    exact hh.trans (mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg dist_nonneg _))
  have hGbound (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare) : ‖G a‖ ≤ 1 := by
    rw [hGspec a (hsub ha)]
    exact (costaActualGTChart_physicalGradient_norm_le H α K s hs u t₀ W a (hsub ha)).trans hu1
  have hTb (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare) : ‖T a‖ ≤ MT := by
    let hz := costaGTPhysicalArticleMap_mem_closedLift s W.rho W.delta W.rho_pos W.delta_pos
      W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed a (hsub ha)
    let p := costaPhysicalHoleClosedReading s ⟨ψ a,hz⟩
    have hweight := costaActualGTChartAssembly_weight_le_scale H α K s hs u t₀ W a (hsub ha)
    have hw : costaPhysicalHoleWeight H s p < δM := lt_of_le_of_lt hweight hsM
    have hp : costaTorusProjection (ψ a) = p.val := rfl
    have hread := costaActualGTChartAssembly_scaled_solution_eq_closed_source H s hs α u t₀ K W a (hsub ha)
    change s * W.problem.solution a = costaPhysicalHoleWeightedSourceValue H s hs α u p at hread
    have hj : (costaCarrierTimeJet H s hs α u p).1 = s * W.problem.solution a := by
      change costaPhysicalHoleWeightedSourceValue H s hs α u p = _
      exact hread.symm
    have hh := hTbound s hs u huM p hw (ψ a) hp
    rw [hj] at hh
    exact hh
  let F := fun a => (R a,T a,G a)
  have hF : HolderOnWith (max KR (max KT KG)) α F costaGTOuterHalfSquare :=
    costaHolderOnWith_prod _ α KR (max KT KG) R (fun a => (T a,G a)) hR
      (costaHolderOnWith_prod _ α KT KG T G (hTouter.mono hsub) hG)
  have hmaps : MapsTo F costaGTOuterHalfSquare (closedBall 0 M) := by
    intro a ha
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def]
    exact max_le ((hRbound a (hsub ha)).trans (le_max_left _ _))
      (max_le ((hTb a ha).trans ((le_max_left _ _).trans (le_max_right _ _)))
        ((hGbound a ha).trans ((le_max_right _ _).trans (le_max_right _ _))))
  let Q := fun a => costaNormalizedGTMatrix (R a) (T a) (G a)
  refine ⟨Q,?_,?_⟩
  · intro a ha ψ' E P
    change costaNormalizedGTMatrix (R a) (T a) (G a) = _
    rw [hRspec a ha,hGspec a ha]
    exact costaNormalizedGTMatrix_eq_chart_gram s W.rho E (T a) _
  · have hh := hL.holderOnWith.comp hF hmaps
    simpa [Q,F,Function.comp_def] using hh

end SteklovLean.Costa
