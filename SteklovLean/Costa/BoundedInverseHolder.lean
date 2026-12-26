module

public import SteklovLean.Costa.MeridianChartKernelHolder
public import SteklovLean.Costa.MeridianChartSymbolUniform

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric
open scoped NNReal
set_option maxHeartbeats 2000000

/-- A quantitative lower bound for an isomorphism gives the reciprocal
operator-norm bound for its inverse. -/
theorem costaContinuousLinearEquiv_inverse_norm_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (m : ℝ) (hm : 0 < m)
    (h : ∀ x, m * ‖x‖ ≤ ‖e x‖) :
    ‖(e.symm : F →L[ℝ] E)‖ ≤ m⁻¹ := by
  apply (e.symm : F →L[ℝ] E).opNorm_le_bound (inv_nonneg.mpr hm.le)
  intro y
  have hh := h (e.symm y)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hh
  exact ((le_div_iff₀ hm).2 (by simpa [mul_comm] using hh)).trans_eq (div_eq_inv_mul _ _)

/-- Difference of inverse equivalences, expressed using their true forward
maps; the estimate holds without finite-dimensional assumptions. -/
theorem costaContinuousLinearEquiv_inverse_sub_norm_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e f : E ≃L[ℝ] F) :
    ‖(e.symm : F →L[ℝ] E) - (f.symm : F →L[ℝ] E)‖ ≤
      ‖(e.symm : F →L[ℝ] E)‖ * ‖(f : E →L[ℝ] F) - (e : E →L[ℝ] F)‖ *
        ‖(f.symm : F →L[ℝ] E)‖ := by
  have hid : (e.symm : F →L[ℝ] E) - (f.symm : F →L[ℝ] E) =
      (e.symm : F →L[ℝ] E).comp
        (((f : E →L[ℝ] F) - (e : E →L[ℝ] F)).comp (f.symm : F →L[ℝ] E)) := by
    ext y
    simp only [sub_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply,map_sub,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [hid]
  calc
    _ ≤ ‖(e.symm : F →L[ℝ] E)‖ *
        ‖((f : E →L[ℝ] F) - (e : E →L[ℝ] F)).comp (f.symm : F →L[ℝ] E)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(e.symm : F →L[ℝ] E)‖ *
        (‖(f : E →L[ℝ] F) - (e : E →L[ℝ] F)‖ * ‖(f.symm : F →L[ℝ] E)‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = _ := by ring

/-- The true inverse of the article-kernel differential is uniformly bounded
and Hölder continuous on every sufficiently small actual closed GT chart. -/
theorem costaActualGTChart_kernelDifferential_inverse_holder
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (harticle : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ M > 0, ∃ C : ℝ≥0, ∃ δ > 0, ∃ e > 0,
      ∀ (s : ℝ) (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α), ‖u‖ ≤ δ →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      let T := fun a => fderiv ℝ (costaArticleSectionKernel D) (ψ a,s * W.problem.solution a)
      (∀ a ∈ costaGTOuterHalfSquare, (T a).IsInvertible ∧ ‖(T a).inverse‖ ≤ M) ∧
      HolderOnWith C α (fun a => (T a).inverse) costaGTOuterHalfSquare := by
  obtain ⟨m,hm,δM,hδM,hM⟩ := costaArticleSectionKernel_near_saddle_uniform_lower H D harticle α
  obtain ⟨C,δC,hδC,eC,heC,hC⟩ := costaActualGTChart_kernelDifferential_holder H D harticle α hα K
  let N : ℝ := 1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap H) : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  let δ := min δM δC
  let e := min eC (δM/N)
  refine ⟨m⁻¹,inv_pos.mpr hm,Real.toNNReal (m⁻¹*m⁻¹*(C : ℝ)),δ,by dsimp [δ]; positivity,
    e,by dsimp [e]; positivity,?_⟩
  intro s hs hse u hu t₀ W ψ T
  have hsC : s < eC := hse.trans_le (min_le_left _ _)
  have hsM : s*N < δM := (lt_div_iff₀ hN).mp (hse.trans_le (min_le_right _ _))
  have huM : ‖u‖ ≤ δM := hu.trans (min_le_left _ _)
  have huC : ‖u‖ ≤ δC := hu.trans (min_le_right _ _)
  have hT : HolderOnWith C α T costaGTOuterHalfSquare := hC s hs hsC u huC t₀ W
  let P := costaGTPhysicalArticleCarrierMap s W.rho W.delta W.rho_pos W.delta_pos
    W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed
  have hread (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare) :
      (costaCarrierTimeJet H s hs α u (P a)).1 = s * W.problem.solution a := by
    have hh := costaActualGTChartAssembly_scaled_solution_eq_closed_source H s hs α u t₀ K W a ha
    have hp : (P a).val = costaTorusProjection (ψ a) := by
      simp [P,ψ,costaGTPhysicalArticleCarrierMap,ha]
    have heq : costaPhysicalHoleClosedReading s
        ⟨ψ a,costaGTPhysicalArticleMap_mem_closedLift s W.rho W.delta W.rho_pos W.delta_pos
          W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed a ha⟩ = P a := by
      apply Subtype.ext
      exact hp.symm
    change s * W.problem.solution a = costaPhysicalHoleWeightedSourceValue H s hs α u _ at hh
    rw [heq] at hh
    change costaPhysicalHoleWeightedSourceValue H s hs α u (P a) = _
    exact hh.symm
  have hlower (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare) (v : ℂ × ℝ) :
      m * ‖v‖ ≤ ‖T a v‖ := by
    have hw := costaActualGTChartAssembly_weight_le_scale H α K s hs u t₀ W a ha
    let hz := costaGTPhysicalArticleMap_mem_closedLift s W.rho W.delta W.rho_pos W.delta_pos
      W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed a ha
    let p := costaPhysicalHoleClosedReading s ⟨ψ a,hz⟩
    have hp' : p = P a := by
      apply Subtype.ext
      simp [p,P,ψ,costaGTPhysicalArticleCarrierMap,ha,costaPhysicalHoleClosedReading]
    change costaPhysicalHoleWeight H s p ≤ s*N at hw
    rw [hp'] at hw
    have hw' : costaPhysicalHoleWeight H s (P a) < δM := lt_of_le_of_lt hw hsM
    have hp : costaTorusProjection (ψ a) = (P a).val := by
      simp [P,ψ,costaGTPhysicalArticleCarrierMap,ha]
    have hh := hM s hs u huM (P a) hw' (ψ a) hp v
    rw [hread a ha] at hh
    exact hh
  have hinv (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare) : (T a).IsInvertible := by
    have hinj : Function.Injective (T a) := by
      intro x y hxy
      have hz : T a (x-y) = 0 := by simp [map_sub,hxy]
      have hh := hlower a ha (x-y)
      rw [hz,norm_zero] at hh
      have hz' : ‖x-y‖ = 0 := by nlinarith only [hm,hh,norm_nonneg (x-y)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hz')
    have hsurj : Function.Surjective (T a) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (T a).toLinearMap)
        (by simp [Module.finrank_prod])).mp hinj
    let E := ContinuousLinearEquiv.ofBijective (T a) (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsurj)
    exact ⟨E,rfl⟩
  have hinvbound (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare) : ‖(T a).inverse‖ ≤ m⁻¹ := by
    obtain ⟨E,hE⟩ := hinv a ha
    rw [← hE,ContinuousLinearMap.inverse_equiv]
    apply costaContinuousLinearEquiv_inverse_norm_le E m hm
    intro v
    change m * ‖v‖ ≤ ‖(E : (ℂ × ℝ) →L[ℝ] CostaAmbient) v‖
    rw [hE]
    exact hlower a ha v
  constructor
  · intro a ha
    exact ⟨hinv a ha,hinvbound a ha⟩
  · apply costaHolderOnWith_of_dist_bound
    intro a ha b hb
    obtain ⟨E,hE⟩ := hinv a ha
    obtain ⟨F,hF⟩ := hinv b hb
    have hh := costaContinuousLinearEquiv_inverse_sub_norm_le E F
    rw [← ContinuousLinearMap.inverse_equiv E,← ContinuousLinearMap.inverse_equiv F,hE,hF] at hh
    have hraw := hT.dist_le ha hb
    have hdist : ‖T b - T a‖ ≤ (C : ℝ) * dist a b ^ (α : ℝ) := by
      rw [norm_sub_rev]
      simpa [dist_eq_norm] using hraw
    rw [dist_eq_norm]
    calc
      _ ≤ ‖(T a).inverse‖ * ‖T b - T a‖ * ‖(T b).inverse‖ := hh
      _ ≤ m⁻¹ * ((C : ℝ) * dist a b ^ (α : ℝ)) * m⁻¹ := by
        apply mul_le_mul _ (hinvbound b hb) (norm_nonneg _) (by positivity)
        exact mul_le_mul (hinvbound a ha) hdist (norm_nonneg _) (by positivity)
      _ = (m⁻¹*m⁻¹*(C : ℝ)) * dist a b ^ (α : ℝ) := by ring

end SteklovLean.Costa
