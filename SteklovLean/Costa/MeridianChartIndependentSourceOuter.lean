module

public import SteklovLean.Costa.BoundedInverseHolder
public import SteklovLean.Costa.FlowSaddleUpper
public import SteklovLean.Costa.MeridianChartAccelerationOuterHolder
public import SteklovLean.Costa.MeridianChartSecondKernelBound

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric
open scoped NNReal ENNReal
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000

/-- The normalized zero-Hessian height source has a uniform Hölder extension
on the inner GT half-square, constructed directly from the actual kernel and
chart jets. No residual or minimal-surface equation is assumed. -/
theorem costaMeridian_assembled_chart_independent_source_holder_outer
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (harticle : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ B > 0, ∃ C : ℝ≥0, ∃ δ > 0, ∃ e > 0, ∀ (s : ℝ) (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α), ‖u‖ ≤ δ →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K),
      ∃ F : CostaGTPlane → ℝ,
        (∀ a ∈ costaGTOuterHalfSquare, ‖F a‖ ≤ B) ∧
        HolderOnWith C α F costaGTOuterHalfSquare ∧
        ∀ (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare),
          let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
          let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
          let Q := costaGTChartHeightOperator s E (iteratedFDeriv ℝ 2 ψ a)
            (costaArticleSectionKernel D) (ψ a,s * W.problem.solution a) (W.problem.solutionGradient a)
          F a = (s * W.rho^2) * Q 0 := by
  obtain ⟨KT,δT,hδT,eT,heT,hT⟩ := costaActualGTChart_kernelDifferential_holder H D harticle α hα K
  obtain ⟨MT,hMT,δMT,hδMT,hTbound⟩ := costaArticleSectionKernel_near_saddle_uniform_upper H D harticle α
  obtain ⟨KH,δH,hδH,eH,heH,hH⟩ := costaActualGTChart_scaledKernelSecondDifferential_holder H D harticle α hα K
  obtain ⟨MH,hMH,δMH,hδMH,eMH,heMH,hHbound⟩ := costaActualGTChart_scaledKernelSecondDifferential_norm_bound H D harticle α hα K
  obtain ⟨MV,hMV,KV,δV,hδV,eV,heV,hV⟩ := costaActualGTChart_kernelDifferential_inverse_holder H D harticle α hα K
  obtain ⟨MU,KU,eU,heU,hU⟩ := costaActualGTChart_normalizedAccelerationHessian_holder_outer H α hα K
  let A : ℝ := 4*Real.pi*(144/Real.pi^2+128/Real.pi)+24576
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let KG : ℝ≥0 := Real.toNNReal A
  let M : ℝ := max 1 (max MT (max MH (max MV (MU : ℝ))))
  obtain ⟨C,hC⟩ := costaGTNormalizedHeightFromJets_holder_of_inputs costaGTOuterHalfSquare
    α 0 KT KH KV KG KU M
  obtain ⟨L,hL⟩ := costaGTNormalizedHeightFromJets_lipschitz_on_ball M
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hzero : costaGTNormalizedHeightFromJets 0 0 0 0 0 0 = 0 := by
    simp [costaGTNormalizedHeightFromJets,costaHeightPrincipal,flowCurvatureJet,flowJetHessian]
  let N : ℝ := 1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap H) : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  let δ := min δT (min δMT (min δH (min δMH (min δV 1))))
  let e := min eT (min (δMT/N) (min eH (min eMH (min eV eU))))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨(L : ℝ)*M + 1,by positivity,C,δ,hδ,e,he,?_⟩
  intro s hs hse u hu t₀ W
  have hsall : s < eT ∧ s < δMT/N ∧ s < eH ∧ s < eMH ∧ s < eV ∧ s < eU := by
    simpa [e,lt_min_iff] using hse
  have huall : ‖u‖ ≤ δT ∧ ‖u‖ ≤ δMT ∧ ‖u‖ ≤ δH ∧ ‖u‖ ≤ δMH ∧ ‖u‖ ≤ δV ∧ ‖u‖ ≤ 1 := by
    simpa [δ,le_min_iff] using hu
  have hsMT : s*N < δMT := (lt_div_iff₀ hN).mp hsall.2.1
  have hsub : costaGTOuterHalfSquare ⊆ costaGTOuterHalfSquare := Set.Subset.rfl
  let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
  let T := fun a => fderiv ℝ (costaArticleSectionKernel D) (ψ a,s * W.problem.solution a)
  let J := fun a => s • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D)) (ψ a,s * W.problem.solution a)
  let V := fun a => (T a).inverse
  have hTholder : HolderOnWith KT α T costaGTOuterHalfSquare := (hT s hs hsall.1 u huall.1 t₀ W).mono hsub
  have hJholder : HolderOnWith KH α J costaGTOuterHalfSquare := (hH s hs hsall.2.2.1 u huall.2.2.1 t₀ W).mono hsub
  have hJbound (a) (ha : a ∈ costaGTOuterHalfSquare) : ‖J a‖ ≤ MH :=
    hHbound s hs hsall.2.2.2.1 u huall.2.2.2.1 t₀ W a (hsub ha)
  have hVraw := hV s hs hsall.2.2.2.2.1 u huall.2.2.2.2.1 t₀ W
  have hVholder : HolderOnWith KV α V costaGTOuterHalfSquare := hVraw.2.mono hsub
  have hVbound (a) (ha : a ∈ costaGTOuterHalfSquare) : ‖V a‖ ≤ MV := (hVraw.1 a (hsub ha)).2
  obtain ⟨U,hUspec,hUbound,hUholder⟩ := hU s hs hsall.2.2.2.2.2 u huall.2.2.2.2.2 t₀ W
  obtain ⟨G,hGspec,hGholder⟩ := costaActualGTChart_physicalGradient_holder_outer H α hα K s hs u t₀ W
  have hρ := W.rho_pos
  have hρ1 : W.rho ≤ 1 := by linarith only [W.rho_le]
  have hG : HolderOnWith KG α G costaGTOuterHalfSquare := by
    apply costaHolderOnWith_of_dist_bound
    intro a ha b hb
    have hh := hGholder.dist_le ha hb
    have hc : 0 ≤ A*W.rho*‖u‖ := by positivity
    rw [Real.coe_toNNReal _ hc] at hh
    have hscale : A*W.rho*‖u‖ ≤ A := by
      have hr : W.rho * ‖u‖ ≤ 1 := by
        nlinarith only [huall.2.2.2.2.2,hρ1,hρ.le,norm_nonneg u,
          mul_nonneg (sub_nonneg.mpr hρ1) (norm_nonneg u)]
      nlinarith only [mul_le_mul_of_nonneg_left hr hA]
    exact hh.trans (mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg dist_nonneg _))
  have hGbound (a) (ha : a ∈ costaGTOuterHalfSquare) : ‖G a‖ ≤ 1 := by
    rw [hGspec a (hsub ha)]
    exact (costaActualGTChart_physicalGradient_norm_le H α K s hs u t₀ W a (hsub ha)).trans huall.2.2.2.2.2
  have hTbound' (a) (ha : a ∈ costaGTOuterHalfSquare) : ‖T a‖ ≤ MT := by
    let hz := costaGTPhysicalArticleMap_mem_closedLift s W.rho W.delta W.rho_pos W.delta_pos
      W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed a (hsub ha)
    let p := costaPhysicalHoleClosedReading s ⟨ψ a,hz⟩
    have hweight := costaActualGTChartAssembly_weight_le_scale H α K s hs u t₀ W a (hsub ha)
    have hw : costaPhysicalHoleWeight H s p < δMT := lt_of_le_of_lt hweight hsMT
    have hp : costaTorusProjection (ψ a) = p.val := rfl
    have hread := costaActualGTChartAssembly_scaled_solution_eq_closed_source H s hs α u t₀ K W a (hsub ha)
    change s * W.problem.solution a = costaPhysicalHoleWeightedSourceValue H s hs α u p at hread
    have hj : (costaCarrierTimeJet H s hs α u p).1 = s * W.problem.solution a := by
      change costaPhysicalHoleWeightedSourceValue H s hs α u p = _
      exact hread.symm
    have hh := hTbound s hs u huall.2.1 p hw (ψ a) hp
    rw [hj] at hh
    exact hh
  have hρholder : HolderOnWith 0 α (fun _ : CostaGTPlane => W.rho) costaGTOuterHalfSquare := by
    intro a ha b hb
    simp
  have hM1 : (1 : ℝ) ≤ M := le_max_left _ _
  have hMT' : MT ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMH' : MH ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMV' : MV ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hMU' : (MU : ℝ) ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hinput (a) (ha : a ∈ costaGTOuterHalfSquare) :
      ‖W.rho‖ ≤ M ∧ ‖T a‖ ≤ M ∧ ‖J a‖ ≤ M ∧ ‖V a‖ ≤ M ∧ ‖G a‖ ≤ M ∧ ‖U a‖ ≤ M := by
    refine ⟨?_,(hTbound' a ha).trans hMT',(hJbound a ha).trans hMH',
      (hVbound a ha).trans hMV',(hGbound a ha).trans hM1,(hUbound a ha).trans hMU'⟩
    rw [Real.norm_eq_abs,abs_of_pos hρ]
    exact hρ1.trans hM1
  let F := fun a => costaGTNormalizedHeightFromJets W.rho (T a) (J a) (V a) (G a) (U a)
  refine ⟨F,?_,?_,?_⟩
  · intro a ha
    let p : CostaGTNormalizedHeightInputs := (W.rho,T a,J a,V a,G a,U a)
    have hp : p ∈ closedBall 0 M := by
      rw [mem_closedBall]
      dsimp [p]
      simp only [Prod.dist_eq,Prod.fst_zero,Prod.snd_zero]
      rw [dist_zero_right W.rho,dist_zero_right (T a),dist_zero_right (J a),
        dist_zero_right (V a),dist_zero_right (G a),dist_zero_right (U a)]
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hinput a ha
      exact max_le h1 (max_le h2 (max_le h3 (max_le h4 (max_le h5 h6))))
    have hz : (0 : CostaGTNormalizedHeightInputs) ∈ closedBall 0 M := by
      simp [hMpos.le]
    have hd : dist p 0 ≤ M := mem_closedBall.mp hp
    have hh := (hL.dist_le_mul p hp 0 hz).trans
      (mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg L))
    have hf : ‖F a‖ ≤ (L : ℝ)*M := by
      simpa [p,F,dist_zero_right,hzero] using hh
    linarith only [hf]
  · exact hC (fun _ => W.rho) T J V G U hρholder hTholder hJholder hVholder hG hUholder hinput
  · intro a ha ψ' E Q
    change costaGTNormalizedHeightFromJets W.rho (T a) (J a) (V a) (G a) (U a) = _
    rw [hUspec a ha,hGspec a ha]
    exact costaGTNormalizedZeroHessianSource_eq_operator s W.rho (ne_of_gt hs) E
      (W.problem.solutionGradient a) (iteratedFDeriv ℝ 2 ψ a) (costaArticleSectionKernel D)
      (ψ a,s * W.problem.solution a)

end SteklovLean.Costa
