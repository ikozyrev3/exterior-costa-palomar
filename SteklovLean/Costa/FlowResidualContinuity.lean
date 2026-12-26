module

public import SteklovLean.Costa.FlowResidualDescent

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Filter Complex
open scoped Topology NNReal RealInnerProductSpace ContDiff
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1000000
variable (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)

include ha in
theorem costaArticleSectionKernel_smooth {z : ℂ} (hz : z ∈ costaRegularParameters)
    (hx : costaEuclideanCover z ≠ 0) (t : ℝ) :
    ContDiffAt ℝ ∞ (costaArticleSectionKernel D) (z,t) := by
  let X := fun y => D.position (costaSquareProjection y)
  let θ := fun y => D.theta (costaSquareProjection y)
  have he : X =ᶠ[𝓝 z] costaEuclideanCover := by
    filter_upwards [isOpen_costaRegularParameters.mem_nhds hz] with y hy
    exact (congrFun ha.1 _).trans (costaChallenge_position_lift hy)
  have hn : X z ≠ 0 := he.eq_of_nhds.symm ▸ hx
  have hX : ContDiffAt ℝ ∞ X z :=
    (contDiffAt_costaEuclideanCover hz).congr_of_eventuallyEq he
  have hθ : θ = fun y => ⟪D.field (X y),costaGaussNormal y⟫ := by
    unfold θ
    rw [ha.2.2.2.2.2.2.2,ha.2.1]
    rfl
  have hne : θ z ≠ 0 := by
    have hb := D.theta_bound (costaSquareProjection z) (by
      rw [costaChallenge_regular,costaChallenge_projection]
      exact (mem_costaRegularTorusDomain z).mpr hz)
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) hb)
  have ht : ContDiffAt ℝ ∞ θ z := by
    rw [hθ]
    exact ((D.field_smooth.contDiffAt ((isOpen_ne_fun continuous_id continuous_const).mem_nhds hn)).comp
      z hX).inner ℝ (contDiffAt_costaGaussNormal hz)

  have hh : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => (X p.1,p.2 / θ p.1)) (z,t) :=
    (hX.comp (z,t) contDiffAt_fst).prodMk
      (contDiffAt_snd.div (ht.comp (z,t) contDiffAt_fst) (by exact hne))
  exact (costaChallengeJointFlow_smooth D ha (X z,t / θ z) hn).comp (z,t) hh

theorem costaArticleScalarJet_smooth_at (K : ℂ × ℝ → CostaAmbient) (j : CostaTimeJet) {z : ℂ} (hz : z ∈ costaRegularParameters)
    (hk : ContDiffAt ℝ ∞ K (z,j.1)) :
    ContDiffAt ℝ ∞ (fun p : ℂ × CostaTimeJet => costaArticleScalarJet K p.1 p.2) (z,j) := by
  have hd := hk.fderiv_right (m := ∞) (by simp)
  have hh := hd.fderiv_right (m := ∞) (by simp)
  have hs : ContDiffAt ℝ ∞ (fun p : ℂ × CostaTimeJet => (p.1,p.2.1)) (z,j) := by fun_prop
  have hn : ContDiffAt ℝ ∞ (fun p : ℂ × CostaTimeJet => costaGaussNormal p.1) (z,j) :=
    (contDiffAt_costaGaussNormal hz).comp (f := Prod.fst) (z,j) contDiffAt_fst
  have hu : ContDiffAt ℝ ∞ (fun p : ℂ × CostaTimeJet => p.2.2) (z,j) := by fun_prop
  have he := hn.prodMk (((hd.comp (z,j) hs).prodMk (hh.comp (z,j) hs)).prodMk hu)
  have h := (flowScalarCurvature_contDiff (V := CostaAmbient) (1 : ℂ) I).contDiffAt.comp (z,j) he
  exact h


theorem remCont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℂ × E → ℝ) (z : ℂ) (j : E)
    (hf : ∀ k : E, ContDiffAt ℝ ∞ F (z,k)) :
    ContinuousAt (fun p : ℂ × E => costaFirstOrderRemainder (fun k => F (p.1,k)) 0 p.2)
      (z,j) := by
  have h0 : ContinuousAt (fun p : ℂ × E => (p.1,(0:E))) (z,j) := by fun_prop
  have hd := ((hf 0).fderiv_right (m := 1) (by simp)).continuousAt.comp (f := fun p : ℂ × E => (p.1,(0:E))) h0
  have hv : ContinuousAt (fun p : ℂ × E => ((0:ℂ),p.2)) (z,j) := by fun_prop
  have h := ((hf j).continuousAt.sub ((hf 0).continuousAt.comp (f := fun p : ℂ × E => (p.1,(0:E))) h0)).sub (hd.clm_apply hv)
  apply h.congr
  have he := ((hf 0).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  filter_upwards [h0.eventually he] with p hp
  have hb := ((hp.differentiableAt one_ne_zero).hasFDerivAt.comp (0 : E)
    ((hasFDerivAt_const (𝕜 := ℝ) p.1 (0 : E)).prodMk (hasFDerivAt_id (𝕜 := ℝ) 0))).fderiv
  change fderiv ℝ (fun k => F (p.1,k)) 0 = _ at hb
  unfold costaFirstOrderRemainder
  rw [hb,sub_zero]
  rfl

include ha in
theorem costaNormalizedJetResidual_continuousAt {z : ℂ} (hz : z ∈ costaRegularParameters)
    (hx : costaEuclideanCover z ≠ 0) (j : CostaTimeJet) :
    ContinuousAt (fun p : ℂ × CostaTimeJet => costaNormalizedJetResidual D p.1 p.2) (z,j) := by
  have h := remCont (fun p : ℂ × CostaTimeJet =>
    costaArticleScalarJet (costaArticleSectionKernel D) p.1 p.2) z j
    (fun k => costaArticleScalarJet_smooth_at _ k hz (costaArticleSectionKernel_smooth D ha hz hx k.1))
  exact ((costaJetMultiplier_smooth hz).continuousAt.comp (f := Prod.fst)
    (continuousAt_fst (p := (z,j)))).mul h

variable (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)

include ha in
theorem costaRegularCarrierResidual_continuous
    (u : CostaPhysicalHoleWeightedSource H ε hε α) :
    Continuous (costaRegularCarrierResidual D H ε hε α u) := by
  rw [continuous_iff_continuousAt]
  intro q
  let Q := {p : CostaPhysicalHoleCarrier ε // p.val ∈ costaRegularTorusDomain}
  let z := Quotient.out q.val.val
  have hz : z ∈ costaRegularParameters := costa_chart_center_regular ⟨q.val.val,q.property⟩
  have he : costaTorusProjection z = q.val.val := Quotient.out_eq _
  have hx : costaEuclideanCover z ≠ 0 := by
    intro h
    have hs : costaSaddle ∈ costaRegularTorusDomain :=
      (mem_costaRegularTorusDomain omega).mpr omega_mem_costaRegularParameters
    have hp : D.position q.val.val = 0 := by
      rw [← he,ha.1]
      exact (costaChallenge_position_lift hz).trans h
    have hq : (⟨q.val.val,q.property⟩ : costaRegularTorusOpen) = ⟨costaSaddle,hs⟩ := by
      apply H
      have hh := hp.trans D.position_zero.symm
      rw [ha.1] at hh
      exact hh
    apply costaPhysicalHoleDomain_saddle_not_mem ε hε
    have eq : q.val.val = costaTorusProjection omega := congrArg Subtype.val hq
    rw [← eq]
    exact q.val.property
  let e := isLocalHomeomorph_costaTorusProjection.localInverseAt z
  have hs : q.val.val ∈ e.source := he ▸
    isLocalHomeomorph_costaTorusProjection.apply_self_mem_localInverseAt_source (x := z)
  have hq : e q.val.val = z := by
    rw [← he]
    exact isLocalHomeomorph_costaTorusProjection.localInverseAt_apply_self
  let b : Q → CostaParameterTorus := fun a => a.val.val
  have hb : Continuous b := continuous_subtype_val.comp continuous_subtype_val
  have hc : ContinuousAt (fun a : Q => e (b a)) q :=
    (e.continuousOn.continuousAt (e.open_source.mem_nhds hs)).comp (f := b) hb.continuousAt
  let J := costaCarrierTimeJet H ε hε α u
  have hj : ContinuousAt (fun a : Q => J a.val) q :=
    (J.continuous.comp continuous_subtype_val).continuousAt
  have ht := costaNormalizedJetResidual_continuousAt D ha hz hx (J q.val)
  rw [← hq] at ht
  apply (ht.comp (f := fun a : Q => (e (b a),J a.val)) (hc.prodMk_nhds hj)).congr
  filter_upwards [hb.continuousAt.eventually (e.open_source.eventually_mem hs)] with a ha'
  exact (costaRegularCarrierResidual_cover D H ε hε α u a (e (b a))
    (isLocalHomeomorph_costaTorusProjection.apply_localInverseAt_of_mem ha')).symm

open InnerProductSpace Laplacian

include ha in
theorem costaArticleScalarJet_base {z : ℂ} (hz : z ∈ costaRegularParameters)
    (hx : costaEuclideanCover z ≠ 0) :
    costaArticleScalarJet (costaArticleSectionKernel D) z 0 = 0 := by
  let K := costaArticleSectionKernel D
  have he : (fun x => K (x,0)) =ᶠ[𝓝 z] costaEuclideanCover := by
    filter_upwards [isOpen_costaRegularParameters.mem_nhds hz,
      (contDiffAt_costaEuclideanCover hz).continuousAt.eventually_ne hx] with x hr hn
    exact (costaArticleSectionKernel_data D ha hr hn).2.1
  have h := costaArticleScalarJet_eq K z (fun _ => 0) contDiffAt_const
    ((costaArticleSectionKernel_smooth D ha hz hx 0).of_le (by simp))
  have hj : costaTimeJet (fun _ => 0) z = 0 := by
    unfold costaTimeJet
    have hzero : fderiv ℝ (fun _ : ℂ => (0 : ℝ)) = fun _ => 0 :=
      funext fun x => (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).fderiv
    rw [hzero, (hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ →L[ℝ] ℝ) z).fderiv]
    rfl
  dsimp only at h
  rw [hj, (he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ), he.fderiv_eq (𝕜 := ℝ)] at h
  refine h.trans ?_
  have ht : fderiv ℝ (fderiv ℝ costaEuclideanCover) z 1 1 +
      fderiv ℝ (fderiv ℝ costaEuclideanCover) z I I = 0 := by
    simpa [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply]
      using (harmonicAt_costaEuclideanCover hz).2.eq_of_nhds
  unfold parametricCurvatureJet
  simp only [costaEuclideanCover_conformal_metric hz]
  simp [eq_neg_of_add_eq_zero_right ht]

end SteklovLean.Costa
