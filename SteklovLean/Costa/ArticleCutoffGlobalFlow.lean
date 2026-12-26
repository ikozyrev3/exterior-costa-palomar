module

public import SteklovLean.Costa.ArticleCutoffBoundedness
public import SteklovLean.Costa.ArticleCutoffFlow
public import SteklovLean.Costa.ArticleEndSpeedFlow

@[expose] public section

/-! A smooth regularization of the article cutoff field removes only the
meridian singularity inside the invariant inner sphere. -/
noncomputable section
namespace SteklovLean.Costa

open Filter Manifold Metric Set
open scoped ContDiff Topology

/-- Replace the singular meridian field near the saddle by a constant vertical
field, while keeping the exact article formula outside the inner sphere. -/
def costaArticleCutoffFieldRegularization (ρ R : ℝ)
    (normalExtension : CostaAmbient → CostaAmbient) (x : CostaAmbient) : CostaAmbient :=
  (1 - costaArticleInnerCutoff (2 * ρ / 3) x) •
      costaArticleCutoffField ρ R normalExtension costaArticleEndLabel x +
    costaArticleInnerCutoff (2 * ρ / 3) x • costaVerticalUnitDirection

theorem costaArticleCutoffFieldRegularization_contDiff
    (ρ R : ℝ) (hρ : 0 < ρ) (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) :
    ContDiff ℝ ∞ (costaArticleCutoffFieldRegularization ρ R normalExtension) := by
  let c := costaArticleInnerCutoff (2 * ρ / 3)
  let B : Set CostaAmbient := Metric.ball 0 (4 * ρ / 3)
  let P : Set CostaAmbient := {x : CostaAmbient | x ≠ 0}
  have hρ' : 0 < 2 * ρ / 3 := by positivity
  have hB : IsOpen B := by dsimp [B]; exact Metric.isOpen_ball
  have hP : IsOpen P := by dsimp [P]; exact isOpen_compl_singleton
  have hc : ContDiff ℝ ∞ c := by dsimp [c]; exact costaArticleInnerCutoff_contDiff _
  have hW : ContDiffOn ℝ ∞
      (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel) P :=
    costaArticleCutoffField_contDiffOn ρ R normalExtension costaArticleEndLabel
      hF.contDiffOn costaArticleEndLabel_contDiff
  have hregP : ContDiffOn ℝ ∞
      (costaArticleCutoffFieldRegularization ρ R normalExtension) P := by
    change ContDiffOn ℝ ∞
      (fun x ↦ (1 - c x) • costaArticleCutoffField ρ R normalExtension
        costaArticleEndLabel x + c x • costaVerticalUnitDirection) P
    exact ((contDiffOn_const.sub hc.contDiffOn).smul hW).add
      (hc.contDiffOn.smul contDiff_const.contDiffOn)
  have hregB : ContDiffOn ℝ ∞
      (costaArticleCutoffFieldRegularization ρ R normalExtension) B := by
    have hconst : ContDiffOn ℝ ∞ (fun _ : CostaAmbient ↦ costaVerticalUnitDirection) B :=
      contDiff_const.contDiffOn
    apply hconst.congr
    intro x hx
    have hxnorm : ‖x‖ ≤ 4 * ρ / 3 := by
      have hx' := Metric.mem_ball.mp hx
      simpa [dist_zero_right] using hx'.le
    have hcone : costaArticleInnerCutoff (2 * ρ / 3) x = 1 :=
      costaArticleInnerCutoff_eq_one_of_norm_le _ hρ' x (by nlinarith)
    simp [costaArticleCutoffFieldRegularization, hcone]
  have hcover : B ∪ P = Set.univ := by
    ext x
    by_cases hx : x = 0
    · subst x
      simp [B, hρ]
    · simp [P, hx]
  exact contDiff_of_contDiffOn_union_of_isOpen hregB hregP hcover hB hP

/-- The regularized formula agrees with the actual article cutoff field from
the inner sphere outward. -/
theorem costaArticleCutoffFieldRegularization_eq_cutoffField
    (ρ R : ℝ) (hρ : 0 < ρ) (normalExtension : CostaAmbient → CostaAmbient)
    (x : CostaAmbient) (hx : 2 * ρ ≤ ‖x‖) :
    costaArticleCutoffFieldRegularization ρ R normalExtension x =
      costaArticleCutoffField ρ R normalExtension costaArticleEndLabel x := by
  have hcut : costaArticleInnerCutoff (2 * ρ / 3) x = 0 := by
    apply costaArticleInnerCutoff_eq_zero_of_three_mul_le_norm
    · positivity
    · nlinarith
  simp [costaArticleCutoffFieldRegularization, hcut]

/-- The actual signed vertical end field is globally Lipschitz, with the
constant inherited from the scalar article profile. -/
theorem costaArticleEndVelocity_lipschitz : ∃ K : NNReal,
    LipschitzWith K (costaArticleEndVelocity costaArticleEndLabel) := by
  obtain ⟨K, hK⟩ := costaArticleEndSpeed_lipschitz
  have hcoord : LipschitzWith 1 (fun x : CostaAmbient ↦ x 2) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (x 2) (y 2) ≤ (1 : NNReal) * dist x y
    rw [Real.dist_eq, dist_eq_norm]
    simpa using costaVerticalCoordinate_abs_le_norm (x - y)
  have hscalar : LipschitzWith K (fun x : CostaAmbient ↦ costaArticleEndSpeed (x 2)) := by
    simpa [Function.comp_def] using hK.comp hcoord
  have he3 : ‖costaVerticalUnitDirection‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [costaVerticalUnitDirection, costaAmbientCoordinates, Fin.sum_univ_three]
  refine ⟨K, ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖costaArticleEndVelocity costaArticleEndLabel x -
    costaArticleEndVelocity costaArticleEndLabel y‖ ≤ K * dist x y
  rw [costaArticleEndVelocity, costaArticleEndVelocity,
    ← sub_smul, norm_smul, Real.norm_eq_abs, he3, mul_one]
  have hs := hscalar.dist_le_mul x y
  simpa only [costaArticleEndSpeed_eq_label, Real.dist_eq] using hs

/-- Convex interpolation with the constant unit vector preserves a global
bound for the regularized field. -/
theorem costaArticleCutoffFieldRegularization_exists_global_bound
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : CostaAmbient,
      ‖costaArticleCutoffFieldRegularization ρ R normalExtension x‖ ≤ B := by
  obtain ⟨C, hC⟩ := costaArticleCutoffField_exists_global_bound
    ρ R hρ hgap normalExtension hF
  let B := max C 1
  have hB : 1 ≤ B := le_max_right _ _
  have hCB : C ≤ B := le_max_left _ _
  have he3 : ‖costaVerticalUnitDirection‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [costaVerticalUnitDirection, costaAmbientCoordinates, Fin.sum_univ_three]
  refine ⟨B, hB, ?_⟩
  intro x
  let c := costaArticleInnerCutoff (2 * ρ / 3) x
  have hc0 : 0 ≤ c := costaArticleInnerCutoff_nonneg _ x
  have hc1 : c ≤ 1 := costaArticleInnerCutoff_le_one _ x
  have hα0 : 0 ≤ 1 - c := by linarith
  have hfield := hC x
  change ‖(1 - c) • costaArticleCutoffField ρ R normalExtension costaArticleEndLabel x +
      c • costaVerticalUnitDirection‖ ≤ B
  calc
    _ ≤ ‖(1 - c) • costaArticleCutoffField ρ R normalExtension costaArticleEndLabel x‖ +
        ‖c • costaVerticalUnitDirection‖ := norm_add_le _ _
    _ = (1 - c) * ‖costaArticleCutoffField ρ R normalExtension costaArticleEndLabel x‖ +
        c * ‖costaVerticalUnitDirection‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα0,
            norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    _ ≤ (1 - c) * B + c * B := by
          rw [he3]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (hfield.trans hCB) hα0)
            (mul_le_mul_of_nonneg_left hB hc0)
    _ = B := by ring

/-- The smooth regularization has a globally bounded derivative: compactness
controls the finite region, while the exact outer plateau inherits the global
Lipschitz bound of the scalar end velocity. -/
theorem costaArticleCutoffFieldRegularization_lipschitz
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) :
    ∃ K : NNReal,
      LipschitzWith K (costaArticleCutoffFieldRegularization ρ R normalExtension) := by
  let G := costaArticleCutoffFieldRegularization ρ R normalExtension
  have hG : ContDiff ℝ ∞ G := by
    exact costaArticleCutoffFieldRegularization_contDiff ρ R hρ normalExtension hF
  have hGdiff : Differentiable ℝ G := hG.differentiable (by simp)
  let dG : CostaAmbient → ℝ := fun x => ‖fderiv ℝ G x‖
  have hdG : Continuous dG := (hG.continuous_fderiv (by simp)).norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : CostaAmbient) (2 * R)).bddAbove_image
    hdG.continuousOn
  let C' := max C 0
  have hC'nonneg : 0 ≤ C' := le_max_right _ _
  have hCball (x : CostaAmbient) (hx : ‖x‖ ≤ 2 * R) : dG x ≤ C' := by
    have hxball : x ∈ Metric.closedBall (0 : CostaAmbient) (2 * R) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hmem : dG x ∈ dG '' Metric.closedBall (0 : CostaAmbient) (2 * R) :=
      ⟨x, hxball, rfl⟩
    exact (hC hmem).trans (le_max_left _ _)
  obtain ⟨Kend, hEndLip⟩ := costaArticleEndVelocity_lipschitz
  have houter (x : CostaAmbient) (hx : 2 * R < ‖x‖) :
      fderiv ℝ G x = fderiv ℝ (costaArticleEndVelocity costaArticleEndLabel) x := by
    have hopen : {y : CostaAmbient | 2 * R < ‖y‖} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hx
    have heq : G =ᶠ[𝓝 x] costaArticleEndVelocity costaArticleEndLabel := by
      filter_upwards [hopen] with y hy
      have hreg := costaArticleCutoffFieldRegularization_eq_cutoffField
        ρ R hρ normalExtension y (by nlinarith [hgap])
      have hfield := costaArticleCutoffField_eq_endVelocity
        ρ R hρ (by linarith [hρ, hgap]) hgap normalExtension costaArticleEndLabel y hy.le
      exact hreg.trans hfield
    have hG' := (hGdiff x).hasFDerivAt
    have hEndSmooth : ContDiff ℝ ∞ (costaArticleEndVelocity costaArticleEndLabel) := by
      change ContDiff ℝ ∞ (fun x ↦ costaArticleEndLabel x • costaVerticalUnitDirection)
      exact costaArticleEndLabel_contDiff.smul contDiff_const
    have hEnd' := (hEndSmooth.differentiable (by simp) x).hasFDerivAt
    exact hG'.unique (hEnd'.congr_of_eventuallyEq heq)
  have hbound (x : CostaAmbient) : ‖fderiv ℝ G x‖ ≤ max C' (Kend : ℝ) := by
    by_cases hx : ‖x‖ ≤ 2 * R
    · exact (hCball x hx).trans (le_max_left _ _)
    · have hderiv := houter x (lt_of_not_ge hx)
      rw [hderiv]
      exact (norm_fderiv_le_of_lipschitz ℝ hEndLip).trans (le_max_right _ _)
  let L : ℝ := max C' (Kend : ℝ)
  have hL : 0 ≤ L := le_trans hC'nonneg (le_max_left _ _)
  refine ⟨⟨L, hL⟩, ?_⟩
  apply lipschitzWith_of_nnnorm_fderiv_le hGdiff
  intro x
  change ‖fderiv ℝ G x‖₊ ≤ ⟨L, hL⟩
  exact_mod_cast hbound x

/-- The smooth globally bounded Lipschitz regularization has a trajectory for
all real times from every ambient point. -/
theorem costaArticleCutoffFieldRegularization_exists_global_solution
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) (x₀ : CostaAmbient) :
    ∃ γ : ℝ → CostaAmbient, γ 0 = x₀ ∧
      ∀ t : ℝ, HasDerivAt γ
        (costaArticleCutoffFieldRegularization ρ R normalExtension (γ t)) t := by
  let G := costaArticleCutoffFieldRegularization ρ R normalExtension
  let v : (x : CostaAmbient) → TangentSpace (𝓡 3) x := fun x ↦ G x
  have hG : ContDiff ℝ ∞ G :=
    costaArticleCutoffFieldRegularization_contDiff ρ R hρ normalExtension hF
  have hv : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, CostaAmbient)) 1
      (fun x ↦ (⟨x, v x⟩ : TangentBundle (𝓡 3) CostaAmbient)) := by
    have hG' : ContMDiff (𝓡 3) (𝓡 3) ∞ G :=
      contMDiff_iff_contDiff.mpr hG
    intro x
    apply (Bundle.contMDiffAt_section x).mpr
    have he :
        (fun y ↦ (trivializationAt CostaAmbient (TangentSpace (𝓡 3)) x
          (⟨y, v y⟩ : TangentBundle (𝓡 3) CostaAmbient)).2) =ᶠ[𝓝 x]
          (fun y ↦ G y) := by
      filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
      simp [v, G, mfld_simps]
    exact ContMDiffAt.congr_of_eventuallyEq
      ((hG'.of_le (by norm_num : (1 : ℕ∞) ≤ ∞)).contMDiffAt) he
  obtain ⟨K, hK⟩ := costaArticleCutoffFieldRegularization_lipschitz
    ρ R hρ hgap normalExtension hF
  obtain ⟨B, hB1, hB⟩ := costaArticleCutoffFieldRegularization_exists_global_bound
    ρ R hρ hgap normalExtension hF
  let ε := 1 / (B + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hlocal (x : CostaAmbient) : ∃ γ : ℝ → CostaAmbient,
      γ 0 = x ∧ IsMIntegralCurveOn γ v (Ioo (-ε) ε) := by
    let f : ℝ → CostaAmbient → CostaAmbient := fun _ y ↦ G y
    let t₀ : Icc (-ε) ε := ⟨0, by constructor <;> linarith⟩
    let L : NNReal := ⟨B, le_trans (by norm_num : (0 : ℝ) ≤ 1) hB1⟩
    have hpl : IsPicardLindelof f t₀ x 1 0 L K := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro t ht
        simpa [f, G] using hK.lipschitzOnWith.mono
          (subset_univ (Metric.closedBall x 1))
      · intro y hy
        exact continuousOn_const
      · intro t ht y hy
        change ‖G y‖ ≤ B
        exact hB y
      · change (L : ℝ) * max (ε - (t₀ : ℝ)) ((t₀ : ℝ) - -ε) ≤ (1 : ℝ) - 0
        rw [show (t₀ : ℝ) = 0 by rfl, show (L : ℝ) = B by rfl]
        rw [show max (ε - 0) (0 - -ε) = ε by simp]
        dsimp [ε]
        calc
          B * (1 / (B + 1)) = B / (B + 1) := by ring
          _ ≤ 1 - 0 := by
            simpa using (div_le_one₀ (by positivity)).2 (by linarith [hB1])
    obtain ⟨γ, hγ₀, hγ⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    have hODE (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
        HasDerivAt γ (G (γ t)) t := by
      have h := hγ t (Ioo_subset_Icc_self ht)
      simpa [f] using h.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    refine ⟨γ, hγ₀, ?_⟩
    intro t ht
    exact (hODE t ht).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  obtain ⟨γ, hγ₀, hγ⟩ :=
    exists_isMIntegralCurve_of_isMIntegralCurveOn hv hε hlocal x₀
  refine ⟨γ, hγ₀, ?_⟩
  intro t
  have hF' : HasFDerivAt γ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (G (γ t))) t :=
    (hasMFDerivAt_iff_hasFDerivAt).mp (hγ t)
  have hCLM :
      (1 : ℝ →L[ℝ] ℝ).smulRight (G (γ t)) =
        ContinuousLinearMap.toSpanSingleton ℝ (G (γ t)) := by
    ext
    simp [ContinuousLinearMap.smulRight_apply]
  rw [hCLM] at hF'
  exact (hasDerivAt_iff_hasFDerivAt).2 hF'

/-- The sphere of radius `2ρ` is an invariant barrier for the regularized
flow. At a proposed contact, the explicit meridian trajectory gives a second
global solution through the contact point, so global ODE uniqueness forces
the original starting point to lie on the same sphere. -/
theorem costaArticleCutoffFieldRegularization_solution_never_touches_inner_sphere
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (γ : ℝ → CostaAmbient) (x₀ : CostaAmbient)
    (hγ₀ : γ 0 = x₀)
    (hγ : ∀ t : ℝ, HasDerivAt γ
      (costaArticleCutoffFieldRegularization ρ R normalExtension (γ t)) t)
    (houter : 2 * ρ < ‖x₀‖) :
    ∀ t : ℝ, ‖γ t‖ ≠ 2 * ρ := by
  let G := costaArticleCutoffFieldRegularization ρ R normalExtension
  obtain ⟨K, hK⟩ := costaArticleCutoffFieldRegularization_lipschitz
    ρ R hρ hgap normalExtension hF
  intro t hcontact
  let x := γ t
  have hxnorm : ‖x‖ = 2 * ρ := by simpa [x] using hcontact
  have hx : x ≠ 0 := norm_pos_iff.mp (by rw [hxnorm]; positivity)
  obtain ⟨hpath₀, hpath⟩ := costaArticleCutoffField_meridianPath_isGlobalSolution
    ρ R hρ hgap normalExtension x hx (by rw [hxnorm])
  let η : ℝ → CostaAmbient := fun s ↦ costaSphericalMeridianPath x (-t + s)
  have hηnorm (s : ℝ) : ‖η s‖ = 2 * ρ := by
    have hsquared := costaSphericalMeridianPath_norm_sq x (-t + s) hx
    rw [hxnorm] at hsquared
    dsimp [η]
    nlinarith [norm_nonneg (costaSphericalMeridianPath x (-t + s))]
  have hη (s : ℝ) : HasDerivAt η (G (η s)) s := by
    have hbase := (hpath (-t + s)).comp_const_add (-t) s
    have hfield := costaArticleCutoffFieldRegularization_eq_cutoffField
      ρ R hρ normalExtension (η s) (by rw [hηnorm])
    change HasDerivAt η
      (costaArticleCutoffFieldRegularization ρ R normalExtension (η s)) s
    rw [hfield]
    simpa [η] using hbase
  have hηt : η t = γ t := by
    dsimp [η]
    rw [show -t + t = 0 by ring, hpath₀]
  have hLip : ∀ s : ℝ, LipschitzOnWith K (fun y : CostaAmbient ↦ G y)
      (Set.univ : Set CostaAmbient) := by
    intro s
    simpa [G] using hK.lipschitzOnWith (s := Set.univ)
  have hγpair (s : ℝ) : HasDerivAt γ (G (γ s)) s ∧ γ s ∈ Set.univ := by
    constructor
    · simpa [G] using hγ s
    · exact Set.mem_univ _
  have hηpair (s : ℝ) : HasDerivAt η (G (η s)) s ∧ η s ∈ Set.univ :=
    ⟨hη s, Set.mem_univ _⟩
  have heq := ODE_solution_unique_univ (K := K)
    (v := fun _ : ℝ ↦ fun y : CostaAmbient ↦ G y)
    (s := fun _ : ℝ ↦ (Set.univ : Set CostaAmbient))
    (f := γ) (g := η) (t₀ := t) hLip hγpair hηpair hηt.symm
  have hzero := congrFun heq 0
  have hηzero : ‖η 0‖ = 2 * ρ := hηnorm 0
  have hγzero : ‖γ 0‖ = ‖x₀‖ := by rw [hγ₀]
  have hnormeq := congrArg norm hzero
  rw [hγzero, hηzero] at hnormeq
  linarith


end SteklovLean.Costa
