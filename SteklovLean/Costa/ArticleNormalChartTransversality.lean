module

public import SteklovLean.Costa.ArticleCompactFlowTube
public import SteklovLean.Costa.ArticleWeightedSourceFlowInjectivity

@[expose] public section

/-! Convert the actual Costa cutoff field's positive normal speed into a
positive derivative of a defining function on the genuine normal chart. -/
noncomputable section
namespace SteklovLean.Costa

open scoped ContDiff Topology RealInnerProductSpace NNReal

/-- A positive normal component of the actual article field becomes a
positive derivative of an oriented defining function in the genuine Costa
normal chart. The sign is chosen from the chart's normal complement; no
orientation of that auxiliary complement is assumed. -/
theorem exists_oriented_costaNormalChart_transversality
    {z : ℂ} (hz : z ∈ costaRegularParameters)
    (ρ R : ℝ) (normalExtension : CostaAmbient → CostaAmbient)
    (hspeed : (1 / 2 : ℝ) ≤ inner ℝ
      (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (costaEuclideanCover z)) (costaGaussNormal z)) :
    ∃ B : (ℂ × ℝ) ≃L[ℝ] CostaAmbient,
      (∀ v : ℂ, B (v, 0) = costaEuclideanDifferential z v) ∧
      ∃ e : OpenPartialHomeomorph (ℂ × ℝ) CostaAmbient,
        (z, 0) ∈ e.source ∧
        (e : (ℂ × ℝ) → CostaAmbient) = costaNormalAugmentation B ∧
        ContDiffOn ℝ ∞ e.symm e.target ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          0 < fderiv ℝ (fun y => σ * (e.symm y).2)
            (costaEuclideanCover z)
            (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
              (costaEuclideanCover z)) := by
  obtain ⟨B, hB, e, hesource, he, _, hinverse⟩ :=
    exists_costa_smooth_normal_chart hz
  let n := costaGaussNormal z
  let W := costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
    (costaEuclideanCover z)
  let c := (B.symm n).2
  let d := (B.symm W).2
  let b := inner ℝ n (B (0, 1))
  have hnormal : ‖n‖ = 1 := costaGaussNormal_norm z
  have hnormalInner : inner ℝ n n = 1 := by
    rw [real_inner_self_eq_norm_sq, hnormal]
    norm_num
  have hnormalOrthogonal (v : ℂ) : inner ℝ n (B (v, 0)) = 0 := by
    rw [hB v]
    exact costaGaussNormal_orthogonal hz v
  have hsplit (v : ℂ) (t : ℝ) :
      B (v, t) = B (v, 0) + t • B (0, 1) := by
    rw [show (v, t) = (v, 0) + t • (0, 1) by ext <;> simp,
      map_add, map_smul]
  have hnormalDecomp : n = B ((B.symm n).1, 0) + c • B (0, 1) := by
    calc
      n = B (B.symm n) := (B.apply_symm_apply n).symm
      _ = B ((B.symm n).1, 0) + c • B (0, 1) := by
        rw [hsplit]
  have hcb : c * b = 1 := by
    calc
      c * b = inner ℝ n (B ((B.symm n).1, 0)) +
          inner ℝ n (c • B (0, 1)) := by
            simp [b, hnormalOrthogonal, inner_smul_right]
      _ = inner ℝ n n := by
            rw [← inner_add_right, ← hnormalDecomp]
      _ = 1 := hnormalInner
  have hfieldDecomp : W = B ((B.symm W).1, 0) + d • B (0, 1) := by
    calc
      W = B (B.symm W) := (B.apply_symm_apply W).symm
      _ = B ((B.symm W).1, 0) + d • B (0, 1) := by
        rw [hsplit]
  have hdbEq : inner ℝ n W = d * b := by
    rw [hfieldDecomp, inner_add_right]
    simp [d, b, hnormalOrthogonal, inner_smul_right]
  have hdb : (1 / 2 : ℝ) ≤ d * b := by
    calc
      1 / 2 ≤ inner ℝ n W := by
        simpa [real_inner_comm] using hspeed
      _ = d * b := hdbEq
  have hc : c ≠ 0 := by
    intro hc0
    rw [hc0] at hcb
    norm_num at hcb
  let σ : ℝ := if 0 < c then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by
    dsimp [σ]
    split_ifs <;> simp
  have hσd : 0 < σ * d := by
    by_cases hcpos : 0 < c
    · have hbpos : 0 < b := by
        by_contra hb
        have hnonpos := mul_nonpos_of_nonneg_of_nonpos hcpos.le (le_of_not_gt hb)
        rw [hcb] at hnonpos
        norm_num at hnonpos
      have hdpos : 0 < d := by
        by_contra hd
        have hnonpos := mul_nonpos_of_nonpos_of_nonneg
          (le_of_not_gt hd) hbpos.le
        linarith
      simpa [σ, hcpos] using (mul_pos (by norm_num : (0 : ℝ) < 1) hdpos)
    · have hcneg : c < 0 := lt_of_le_of_ne (le_of_not_gt hcpos) hc
      have hbneg : b < 0 := by
        by_contra hb
        have hnonpos := mul_nonpos_of_nonpos_of_nonneg
          hcneg.le (le_of_not_gt hb)
        rw [hcb] at hnonpos
        norm_num at hnonpos
      have hdneg : d < 0 := by
        by_contra hd
        have hnonpos := mul_nonpos_of_nonneg_of_nonpos
          (le_of_not_gt hd) hbneg.le
        linarith
      simpa [σ, hcpos, neg_mul] using (neg_pos.mpr hdneg)
  let x := costaEuclideanCover z
  have hmap : e (z, 0) = x := by
    rw [he]
    simp [costaNormalAugmentation, x]
  have hxTarget : x ∈ e.target := by
    rw [← hmap]
    exact e.map_source hesource
  have hread := costa_normal_chart_surface_readout B e he hesource
  have hsymmAt : ContDiffAt ℝ ∞ e.symm x :=
    (hinverse.contDiffWithinAt hxTarget).contDiffAt (e.open_target.mem_nhds hxTarget)
  have hsymmDeriv : HasFDerivAt e.symm B.symm.toContinuousLinearMap x := by
    have h := (hsymmAt.differentiableAt (by simp)).hasFDerivAt
    rw [fderiv_costaNormalChart_symm_at_surface hz B hB e he hesource hinverse] at h
    exact h
  have hcoordinate : HasFDerivAt (fun p : ℂ × ℝ => σ * p.2)
      (σ • (ContinuousLinearMap.snd ℝ ℂ ℝ)) (z, 0) := by
    simpa using (hasFDerivAt_snd.const_mul σ)
  rw [← hread] at hcoordinate
  have hdefined := hcoordinate.comp x hsymmDeriv
  let g : CostaAmbient → ℝ := fun y => σ * (e.symm y).2
  have hderivEval : fderiv ℝ g x W = σ * d := by
    have hEq := congrArg
      (fun L : CostaAmbient →L[ℝ] ℝ => L W) hdefined.fderiv
    change fderiv ℝ ((fun p : ℂ × ℝ => σ * p.2) ∘ e.symm) x W = σ * d
    simpa [d, ContinuousLinearMap.comp_apply, smul_apply] using hEq
  have hderivPos : 0 < fderiv ℝ g x W := by
    rw [hderivEval]
    exact hσd
  refine ⟨B, hB, e, hesource, he, hinverse, σ, hσ, ?_⟩
  simpa [g, x, W] using hderivPos

/-- The article cutoff flow has a genuinely injective local tube near each
nonzero regular Costa point with positive normal speed. The chart, defining
function, conormal sign, flow group law, and ODE are all derived from the
actual Costa parametrization and cutoff field. -/
theorem exists_local_costaCover_flowTube_of_positive_normal_speed
    {z : ℂ} (hz : z ∈ costaRegularParameters)
    (hx : costaEuclideanCover z ≠ 0)
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (hspeed : (1 / 2 : ℝ) ≤ inner ℝ
      (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (costaEuclideanCover z)) (costaGaussNormal z)) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      ∃ a : ℝ, 0 < a ∧ ∀ p ∈ U, ∀ q ∈ U, ∀ s t : ℝ,
        |s| < a → |t| < a →
        costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
            s (costaEuclideanCover p) =
          costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
            t (costaEuclideanCover q) → p = q ∧ s = t := by
  obtain ⟨B, hB, e, hesource, he, hinverse, σ, hσ, htransverseAt⟩ :=
    exists_oriented_costaNormalChart_transversality hz ρ R normalExtension hspeed
  let x := costaEuclideanCover z
  let g : CostaAmbient → ℝ := fun y => σ * (e.symm y).2
  let V : CostaAmbient → CostaAmbient :=
    costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
  have hmap : e (z, 0) = x := by
    rw [he]
    simp [costaNormalAugmentation, x]
  have hxTarget : x ∈ e.target := by
    rw [← hmap]
    exact e.map_source hesource
  have hread := costa_normal_chart_surface_readout B e he hesource
  have hInvAt : ContDiffAt ℝ ∞ e.symm x :=
    (hinverse.contDiffWithinAt hxTarget).contDiffAt (e.open_target.mem_nhds hxTarget)
  have hcoordAt : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => σ * p.2) (e.symm x) := by
    fun_prop
  have hgAt : ContDiffAt ℝ ∞ g x := by
    dsimp [g]
    exact hcoordAt.comp x hInvAt
  have hDg : ContinuousAt (fderiv ℝ g) x :=
    hgAt.continuousAt_fderiv (by norm_num)
  have hVdiff : ContDiffOn ℝ ∞ V {y : CostaAmbient | y ≠ 0} :=
    costaArticleCutoffField_actualLabel_contDiffOn ρ R normalExtension hF.contDiffOn
  have hVAt : ContDiffAt ℝ ∞ V x :=
    (hVdiff.contDiffWithinAt hx).contDiffAt
      (isOpen_compl_singleton.mem_nhds hx)
  have hVcont : ContinuousAt V x := hVAt.continuousAt
  have hD : ContinuousAt (fun y => fderiv ℝ g y (V y)) x := hDg.clm_apply hVcont
  have hpositive : 0 < fderiv ℝ g x (V x) := by
    simpa [g, V, x] using htransverseAt
  have hpositiveNhd : {y : CostaAmbient | 0 < fderiv ℝ g y (V y)} ∈ 𝓝 x :=
    hD.eventually (Ioi_mem_nhds hpositive)
  obtain ⟨δ, hδ, hballPositive⟩ := Metric.mem_nhds_iff.mp hpositiveNhd
  let O : Set CostaAmbient :=
    e.target ∩ ({y : CostaAmbient | y ≠ 0} ∩ Metric.ball x δ)
  have hOopen : IsOpen O := by
    dsimp [O]
    exact e.open_target.inter (isOpen_compl_singleton.inter Metric.isOpen_ball)
  have hxO : x ∈ O := by
    refine ⟨hxTarget, hx, Metric.mem_ball_self hδ⟩
  have hcoverCont : ContinuousAt costaEuclideanCover z :=
    (contDiffAt_costaEuclideanCover hz).continuousAt
  have hcoverBall :
      {p : ℂ | costaEuclideanCover p ∈ Metric.ball x δ} ∈ 𝓝 z := by
    filter_upwards [hcoverCont.eventually
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))] with p hp
    simpa [x] using hp
  have hcoverNonzero :
      {p : ℂ | costaEuclideanCover p ≠ 0} ∈ 𝓝 z := by
    have h := hcoverCont.eventually
      (isOpen_compl_singleton.mem_nhds hx)
    exact h
  have hchartSource : {p : ℂ | (p, 0) ∈ e.source} ∈ 𝓝 z := by
    have h := (continuousAt_id.prodMk continuousAt_const).eventually
      (e.open_source.mem_nhds hesource)
    exact h
  have hgood : {p : ℂ | p ∈ costaRegularParameters ∧
      costaEuclideanCover p ∈ Metric.ball x δ ∧ costaEuclideanCover p ≠ 0 ∧
      (p, 0) ∈ e.source} ∈ 𝓝 z := by
    filter_upwards [isOpen_costaRegularParameters.mem_nhds hz,
      hcoverBall, hcoverNonzero, hchartSource] with p hpreg hpball hpne hsource
    exact ⟨hpreg, hpball, hpne, hsource⟩
  obtain ⟨r, hr, hballGood⟩ := Metric.mem_nhds_iff.mp hgood
  let U₀ : Set ℂ := Metric.ball z r
  have hU₀ : IsOpen U₀ := Metric.isOpen_ball
  have hzU₀ : z ∈ U₀ := by
    exact Metric.mem_ball_self hr
  have hchartOn : ∀ p ∈ U₀, (p, 0) ∈ e.source := by
    intro p hp
    have hgoodp := hballGood (by simpa [U₀] using hp)
    exact hgoodp.2.2.2
  have hpositionO : ∀ p ∈ U₀, costaEuclideanCover p ∈ O := by
    intro p hp
    have hgoodp := hballGood (by simpa [U₀] using hp)
    have hregular := hgoodp.1
    have hinside := hgoodp.2.1
    have hnonzero := hgoodp.2.2.1
    have hsource := hgoodp.2.2.2
    have hposition : costaEuclideanCover p = e (p, 0) := by
      rw [he]
      simp [costaNormalAugmentation]
    exact ⟨by rw [hposition]; exact e.map_source hsource,
      hnonzero, hinside⟩
  let flow : CostaAmbient → ℝ → CostaAmbient := fun y t =>
    costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF t y
  have hflowZero : ∀ y, flow y 0 = y := by
    intro y
    exact costaArticleCutoffFlowAmbientMap_zero ρ R hρ hgap normalExtension hF y
  have hflowAdd : ∀ y s t, flow (flow y s) t = flow y (s + t) := by
    intro y s t
    exact costaArticleCutoffFlowAmbientMap_add ρ R hρ hgap normalExtension hF y s t
  let P := {p : ℂ // p ∈ U₀}
  let position : P → CostaAmbient := fun p => costaEuclideanCover p.1
  have hregular (p : P) : p.1 ∈ costaRegularParameters :=
    (hballGood p.2).1
  have hpositionContinuous : Continuous position := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (contDiffAt_costaEuclideanCover (hregular p)).continuousAt.comp
      continuous_subtype_val.continuousAt
  have hflowJointContinuous : Continuous
      (fun q : P × ℝ => flow (position q.1) q.2) := by
    exact costaArticleCutoffFlowAmbientMap_continuous_variable_time
      ρ R hρ hgap normalExtension hF
      (fun q : P × ℝ => position q.1) (fun q => q.2)
      (hpositionContinuous.comp continuous_fst) continuous_snd
  have hflowDeriv : ∀ p : P, ∀ t,
      HasDerivAt (flow (position p))
        (V (flow (position p) t)) t := by
    intro p t
    have hpne : costaEuclideanCover p.1 ≠ 0 := by
      exact (hballGood p.2).2.2.1
    exact costaArticleCutoffFlowAmbientMap_hasDerivAt
      ρ R hρ hgap normalExtension hF (position p) hpne t
  have hlevelDeriv : ∀ y ∈ O, HasFDerivAt g (fderiv ℝ g y) y := by
    intro y hy
    have hyAt : ContDiffAt ℝ ∞ e.symm y :=
      (hinverse.contDiffWithinAt hy.1).contDiffAt (e.open_target.mem_nhds hy.1)
    have hyCoord : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => σ * p.2) (e.symm y) := by
      fun_prop
    have hyG : ContDiffAt ℝ ∞ g y := by
      dsimp [g]
      exact hyCoord.comp y hyAt
    exact (hyG.differentiableAt (by simp)).hasFDerivAt
  have htransverse : ∀ y ∈ O, 0 < fderiv ℝ g y (V y) := by
    intro y hy
    exact hballPositive hy.2.2
  have hstayLevel : ∀ p : P, g (position p) = 0 := by
    intro p
    have hpChart : (p.1, 0) ∈ e.source := hchartOn p.1 p.2
    have hreadp := costa_normal_chart_surface_readout B e he hpChart
    change σ * (e.symm (costaEuclideanCover p.1)).2 = 0
    rw [hreadp]
    simp
  have hinjPosition : ∀ p q : P, position p = position q → p = q := by
    intro p q hpq
    apply Subtype.ext
    have hpChart : (p.1, 0) ∈ e.source := hchartOn p.1 p.2
    have hqChart : (q.1, 0) ∈ e.source := hchartOn q.1 q.2
    have hpositionP : position p = e (p.1, (0 : ℝ)) := by
      dsimp [position]
      rw [he]
      simp [costaNormalAugmentation]
    have hpositionQ : position q = e (q.1, (0 : ℝ)) := by
      dsimp [position]
      rw [he]
      simp [costaNormalAugmentation]
    have heq : e (p.1, (0 : ℝ)) = e (q.1, (0 : ℝ)) := by
      rw [← hpositionP, ← hpositionQ, hpq]
    have hpair := e.injOn hpChart hqChart heq
    exact congrArg (Prod.fst : ℂ × ℝ → ℂ) hpair
  have hlocal := exists_local_flowTube_injOn_of_regular_level_transversality
    position ⟨z, hzU₀⟩ Set.univ isOpen_univ (Set.mem_univ _)
    O hOopen (by intro p _; exact hpositionO p.1 p.2)
    g V flow hflowJointContinuous hflowZero hflowAdd
    (by intro p _ t; exact hflowDeriv p t) hlevelDeriv htransverse
    (by intro p _; exact hstayLevel p)
    (by intro p _ q _ hpq; exact hinjPosition p q hpq)
  obtain ⟨Usub, hUsubOpen, hp₀Usub, a, ha, hlocalInj⟩ := hlocal
  let U : Set ℂ := Subtype.val '' Usub
  have hUopen : IsOpen U := by
    exact hU₀.isOpenMap_subtype_val Usub hUsubOpen
  have hzU : z ∈ U := by
    exact ⟨⟨z, hzU₀⟩, hp₀Usub, rfl⟩
  refine ⟨U, hUopen, hzU, a, ha, ?_⟩
  intro p hp q hq s t hs ht heq
  obtain ⟨p', hp', rfl⟩ := hp
  obtain ⟨q', hq', rfl⟩ := hq
  have hresult := hlocalInj p' hp' q' hq'
    s t hs ht heq
  exact ⟨congrArg Subtype.val hresult.1, hresult.2⟩


/-- Transfer an injective local tube on the covering plane through a genuine
Costa torus chart. The chart readout identifies its torus position with the
covering position throughout the chart target. -/
theorem exists_local_costaArticle_cutoffFlow_tube_on_torus
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (q : costaRegularTorusOpen)
    (hqnonzero : costaEuclideanTorusMap q ≠ 0)
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (hspeed : (1 / 2 : ℝ) ≤ inner ℝ
      (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (costaEuclideanTorusMap q)) (costaUnitNormal q)) :
    ∃ U : Set costaRegularTorusOpen, IsOpen U ∧ q ∈ U ∧
      ∃ a : ℝ, 0 < a ∧ ∀ p ∈ U, ∀ q' ∈ U, ∀ s t : ℝ,
        |s| < a → |t| < a →
        costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
            s (costaEuclideanTorusMap p) =
          costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
            t (costaEuclideanTorusMap q') → p = q' ∧ s = t := by
  let d := chartAt ℂ q
  let z := d q
  have hz : z ∈ costaRegularParameters := by
    rw [show z = Quotient.out (q : CostaParameterTorus) from costa_source_chart_center q]
    have hq : (q : CostaParameterTorus) ∈ costaRegularTorusDomain := q.property
    exact (mem_costaRegularTorusDomain _).mp (by
      simpa only [Quotient.out_eq] using hq)
  have hreadCenter := costa_source_chart_readout q (d.map_source (mem_chart_source ℂ q))
  rw [d.left_inv (mem_chart_source ℂ q)] at hreadCenter
  have hbase : costaEuclideanCover z = costaEuclideanTorusMap q := hreadCenter.symm
  have hnormal : costaUnitNormal q = costaGaussNormal z :=
    costaUnitNormal_eq_costaGaussNormal_of_cover hHM q z hz hbase
  have hspeedCover : (1 / 2 : ℝ) ≤ inner ℝ
      (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (costaEuclideanCover z)) (costaGaussNormal z) := by
    rw [hbase, ← hnormal]
    exact hspeed
  obtain ⟨Uplane, hUplane, hzUplane, a, ha, hplane⟩ :=
    exists_local_costaCover_flowTube_of_positive_normal_speed
      hz (by simpa [hbase] using hqnonzero)
      ρ R hρ hgap normalExtension hF hspeedCover
  let V := Uplane ∩ d.target
  have hVopen : IsOpen V := hUplane.inter d.open_target
  have hVtarget : V ⊆ d.target := Set.inter_subset_right
  let U : Set costaRegularTorusOpen := d.symm '' V
  have hUopen : IsOpen U := d.isOpen_image_symm_of_subset_target hVopen hVtarget
  have hztarget : z ∈ d.target := d.map_source (mem_chart_source ℂ q)
  have hqU : q ∈ U := by
    refine ⟨z, ⟨hzUplane, hztarget⟩, ?_⟩
    exact d.left_inv (mem_chart_source ℂ q)
  refine ⟨U, hUopen, hqU, a, ha, ?_⟩
  intro p hp q' hq' s t hs ht hcollision
  rcases hp with ⟨w, hw, rfl⟩
  rcases hq' with ⟨w', hw', rfl⟩
  have hreadW := costa_source_chart_readout q hw.2
  have hreadW' := costa_source_chart_readout q hw'.2
  have hcollisionCover :
      costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
          s (costaEuclideanCover w) =
        costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
          t (costaEuclideanCover w') := by
    rw [← hreadW, ← hreadW']
    exact hcollision
  have hplaneResult := hplane w hw.1 w' hw'.1 s t hs ht hcollisionCover
  refine ⟨?_, hplaneResult.2⟩
  calc
    d.symm w = d.symm w' := congrArg d.symm hplaneResult.1
    _ = d.symm w' := rfl


/-- Compact-core injectivity with one prescribed article cutoff field. Keeping
the field and its global positive normal-speed bound as inputs lets this
compact estimate be combined with the same field's saddle and end-tail flow
theorems. -/
theorem exists_costaArticleWeightedSourceFlow_injOn_on_compact_core_of_fixed_field
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (K : Set costaRegularTorusOpen) (hK : IsCompact K) (hKne : K.Nonempty)
    (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hKr₀ : ∀ q ∈ K, r₀ ≤ ‖costaEuclideanTorusMap q‖)
    (C : ℝ) (hC : 0 ≤ C)
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (hspeed : ∀ q : costaRegularTorusOpen,
      (1 / 2 : ℝ) ≤ inner ℝ
        (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
          (costaEuclideanTorusMap q)) (costaUnitNormal q)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ r₀ ∧
      ∃ hε₀scale : ε₀ ≤ costaArticleScaleRadius hHM,
        ∀ ε (hε : 0 < ε) (hεsmall : ε < ε₀) (α : ℝ≥0)
          (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          ‖u‖ ≤ C * ε →
          Set.InjOn
            (costaArticleWeightedSourceActualFlowMap hHM ε hε
              (lt_of_lt_of_le hεsmall hε₀scale) α u
              ρ R hρ hgap normalExtension hF)
            {q : CostaArticleExteriorDomain ε | q.val ∈ K} := by
  have hKnonzero : ∀ q ∈ K, costaEuclideanTorusMap q ≠ 0 := by
    intro q hq hzero
    have hnorm : ‖costaEuclideanTorusMap q‖ = 0 := by rw [hzero, norm_zero]
    have := hKr₀ q hq
    rw [hnorm] at this
    linarith
  have hlocal : ∀ q ∈ K,
      ∃ U : Set costaRegularTorusOpen, IsOpen U ∧ q ∈ U ∧
        ∃ a : ℝ, 0 < a ∧ ∀ p ∈ U, ∀ q' ∈ U, ∀ s t : ℝ,
          |s| < a → |t| < a →
          costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
              s (costaEuclideanTorusMap p) =
            costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
              t (costaEuclideanTorusMap q') → p = q' ∧ s = t := by
    intro q hq
    exact exists_local_costaArticle_cutoffFlow_tube_on_torus hHM q
      (hKnonzero q hq) ρ R hρ hgap normalExtension hF (hspeed q)
  obtain ⟨a, ha, hTube⟩ :=
    exists_uniform_costaArticleCutoffFlow_tube_injOn_of_local_tubes
      hHM ρ R hρ hgap normalExtension hF K hK hKne hlocal
  let M : ℝ := 6 * costaArticleScaleRadius hHM * C
  let D : ℝ := M + 1
  let ε₀ : ℝ := min r₀ (min (costaArticleScaleRadius hHM) (a / D))
  have hscale : 0 < costaArticleScaleRadius hHM := costaArticleScaleRadius_pos hHM
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hD : 0 < D := by dsimp [D]; linarith
  have hε₀ : 0 < ε₀ := lt_min hr₀ (lt_min hscale (div_pos ha hD))
  have hε₀r : ε₀ ≤ r₀ := min_le_left _ _
  have hε₀scale : ε₀ ≤ costaArticleScaleRadius hHM :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hε₀tube : ε₀ ≤ a / D :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε₀, hε₀, hε₀r, hε₀scale, ?_⟩
  intro ε hε hεsmall α u hnorm
  have hεscale : ε < costaArticleScaleRadius hHM :=
    lt_of_lt_of_le hεsmall hε₀scale
  have hεr : ε < r₀ := lt_of_lt_of_le hεsmall hε₀r
  have hεD : ε * D < a := by
    have hεdiv : ε < a / D := lt_of_lt_of_le hεsmall hε₀tube
    exact (lt_div_iff₀ hD).mp hεdiv
  let τ : costaRegularTorusOpen → ℝ := fun q =>
    if hq : ε ≤ ‖costaEuclideanTorusMap q‖ then
      costaArticleWeightedSourceTime hHM ε hε hεscale α u
        ρ R normalExtension ⟨q, hq⟩
    else 0
  have htime (q : costaRegularTorusOpen) (hq : q ∈ K) : |τ q| < a := by
    have hqε : ε ≤ ‖costaEuclideanTorusMap q‖ :=
      le_trans (le_of_lt hεr) (hKr₀ q hq)
    have hbound := costaArticleWeightedSourceTime_abs_le hHM ε hε hεscale α u
      ρ R normalExtension hspeed C hC hnorm ⟨q, hqε⟩
    have hweight := costaPhysicalHoleWeight_upper_bound hHM ε
      (costaArticleExteriorSourceCarrierPoint hHM ε hεscale ⟨q, hqε⟩)
    have hCε : 0 ≤ C * ε := mul_nonneg hC hε.le
    have hτeq : τ q = costaArticleWeightedSourceTime hHM ε hε hεscale α u
        ρ R normalExtension ⟨q, hqε⟩ := by
      simp [τ, hqε]
    have hτ : |τ q| ≤ M * ε := by
      rw [hτeq]
      calc
        |costaArticleWeightedSourceTime hHM ε hε hεscale α u
            ρ R normalExtension ⟨q, hqε⟩|
          ≤ 2 * (costaPhysicalHoleWeight hHM ε
              (costaArticleExteriorSourceCarrierPoint hHM ε hεscale ⟨q, hqε⟩) * (C * ε)) :=
                hbound
        _ ≤ 2 * (3 * costaArticleScaleRadius hHM * (C * ε)) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hweight hCε) (by norm_num)
        _ = M * ε := by dsimp [M]; ring
    have hεM : ε * (M + 1) < a := by
      calc
        ε * (M + 1) = ε * D := by simp [D]
        _ < a := hεD
    calc
      |τ q| ≤ M * ε := hτ
      _ ≤ ε * (M + 1) := by
        calc
          M * ε ≤ (M + 1) * ε :=
            mul_le_mul_of_nonneg_right (by linarith) hε.le
          _ = ε * (M + 1) := mul_comm _ _
      _ < a := hεM
  have hsection : Set.InjOn
      (fun q : costaRegularTorusOpen =>
        costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
          (τ q) (costaEuclideanTorusMap q)) K := by
    intro q hq r hr heq
    exact (hTube q hq r hr (τ q) (τ r) (htime q hq) (htime r hr) heq).1
  intro q hq r hr hcollision
  have hqK : q.val ∈ K := hq
  have hrK : r.val ∈ K := hr
  have hqε : ε ≤ ‖costaEuclideanTorusMap q.val‖ :=
    le_trans (le_of_lt hεr) (hKr₀ q.val hqK)
  have hrε : ε ≤ ‖costaEuclideanTorusMap r.val‖ :=
    le_trans (le_of_lt hεr) (hKr₀ r.val hrK)
  have hτq : τ q.val = costaArticleWeightedSourceTime hHM ε hε hεscale α u
      ρ R normalExtension q := by
    change (if h : ε ≤ ‖costaEuclideanTorusMap q.val‖ then
      costaArticleWeightedSourceTime hHM ε hε hεscale α u
        ρ R normalExtension ⟨q.val, h⟩ else 0) = _
    rw [dite_eq_left hqε]
  have hτr : τ r.val = costaArticleWeightedSourceTime hHM ε hε hεscale α u
      ρ R normalExtension r := by
    change (if h : ε ≤ ‖costaEuclideanTorusMap r.val‖ then
      costaArticleWeightedSourceTime hHM ε hε hεscale α u
        ρ R normalExtension ⟨r.val, h⟩ else 0) = _
    rw [dite_eq_left hrε]
  have hcollision' :
      costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
          (τ q.val) (costaEuclideanTorusMap q.val) =
        costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
          (τ r.val) (costaEuclideanTorusMap r.val) := by
    have hcollision'' := hcollision
    simp only [costaArticleWeightedSourceActualFlowMap] at hcollision''
    rw [← hτq, ← hτr] at hcollision''
    exact hcollision''
  have hval : q.val = r.val := hsection hqK hrK hcollision'
  exact Subtype.ext hval

end SteklovLean.Costa
