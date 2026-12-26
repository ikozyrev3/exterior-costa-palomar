module

public import SteklovLean.Costa.ArticleConformalArea

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory InnerProductSpace Laplacian Filter Set Metric
open scoped Topology ContDiff ComplexConjugate NNReal
set_option maxHeartbeats 1500000

def costaArticle_stripTest (φ η : ℝ → ℝ) (ε : ℝ) (z : ℂ) :=
  φ z.re * (ε * η (ε⁻¹ * z.im))

local notation "T" => costaArticle_stripTest

variable {φ η : ℝ → ℝ} {ε : ℝ}

theorem costaArticle_strip_smooth (hφ : ContDiff ℝ ∞ φ) (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (T φ η ε) :=
  (hφ.comp Complex.reCLM.contDiff).mul (contDiff_const.mul
    (hη.comp (contDiff_const.mul Complex.imCLM.contDiff)))

lemma strip_dir (hφ : ContDiff ℝ ∞ φ) (hη : ContDiff ℝ ∞ η)
    (he : 0 < ε) (z v : ℂ) :
    fderiv ℝ (T φ η ε) z v =
      T (deriv φ) η ε z * v.re + (φ z.re * deriv η (ε⁻¹ * z.im)) * v.im := by
  have ha := ((hφ.differentiable (by simp) z.re).hasDerivAt.comp_hasFDerivAt z
    Complex.reCLM.hasFDerivAt)
  have hb := ((hη.differentiable (by simp) (ε⁻¹ * z.im)).hasDerivAt.comp_hasFDerivAt z
    (ε⁻¹ • Complex.imCLM).hasFDerivAt)
  unfold costaArticle_stripTest
  erw [(ha.mul (hb.const_mul ε)).fderiv]
  simp
  field_simp
  ring

lemma smooth_deriv (h : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (deriv φ) :=
  ContDiff.deriv' (by simpa using h : ContDiff ℝ (∞ + 1) φ)

theorem costaArticle_strip_laplacian (hφ : ContDiff ℝ ∞ φ) (hη : ContDiff ℝ ∞ η)
    (he : 0 < ε) (z : ℂ) :
    Δ (T φ η ε) z = ε * deriv (deriv φ) z.re * η (ε⁻¹ * z.im) +
      ε⁻¹ * φ z.re * deriv (deriv η) (ε⁻¹ * z.im) := by
  have hx : (fun y => fderiv ℝ (T φ η ε) y 1) = T (deriv φ) η ε := by
    funext y; simp [strip_dir hφ hη he]
  have hy : (fun y => fderiv ℝ (T φ η ε) y Complex.I) =
      fun y => ε⁻¹ * T φ (deriv η) ε y := by
    funext y
    simp [strip_dir hφ hη he,costaArticle_stripTest]
    field_simp
  rw [costaPlane_C2_laplacian_direction_trace _ ((costaArticle_strip_smooth hφ hη).of_le (by simp))]
  dsimp only
  rw [hx,hy,((((costaArticle_strip_smooth hφ (smooth_deriv hη) (ε := ε)).differentiable
    (by simp) z).hasFDerivAt).const_mul ε⁻¹).fderiv]
  simp [strip_dir (smooth_deriv hφ) hη he,strip_dir hφ (smooth_deriv hη) he]
  unfold costaArticle_stripTest
  ring

theorem costaArticle_strip_boundary (hφ : ContDiff ℝ ∞ φ) (hη : ContDiff ℝ ∞ η)
    (he : 0 < ε) (h0 : η 0 = 0) (h1 : deriv η 0 = 1) (t : ℝ) :
    T φ η ε t = 0 ∧ fderiv ℝ (T φ η ε) t Complex.I = φ t := by
  rw [strip_dir hφ hη he]
  simp [costaArticle_stripTest,h0,h1]

theorem costaArticle_strip_mass (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (h1 : deriv η 0 = 1) : (∫ t in Ioi (0 : ℝ), deriv (deriv η) t) = -1 := by
  have ht : Tendsto (deriv η) atTop (𝓝 0) := by
    obtain ⟨c,hc'⟩ := hc.deriv.isCompact.bddAbove
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop c] with x hx
    exact (image_eq_zero_of_notMem_tsupport (fun h => hx.not_ge (hc' h))).symm
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ =>
    ((smooth_deriv hη).differentiable (by simp) x).hasDerivAt)
    (((smooth_deriv (smooth_deriv hη)).continuous.integrable_of_hasCompactSupport
      hc.deriv.deriv).integrableOn) ht,h1,zero_sub]

theorem costaArticle_strip_profile :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ tsupport η ⊆ closedBall 0 1 ∧
      η 0 = 0 ∧ deriv η 0 = 1 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  refine ⟨fun t => t * χ t,contDiff_id.mul χ.contDiff,
    tsupport_mul_subset_right.trans χ.tsupport_eq.subset,by simp,?_⟩
  have he : (fun t => t * χ t) =ᶠ[𝓝 (0 : ℝ)] id := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball (mem_ball_self χ.rIn_pos)] with t ht
    simp [show χ t = 1 from ht]
  rw [he.deriv_eq,deriv_id]

theorem costaArticle_strip_support {a : ℝ} (he : 0 < ε) (hea : ε < a/2)
    (hp : tsupport φ ⊆ ball 0 (a/2)) (hq : tsupport η ⊆ closedBall 0 1) :
    tsupport (T φ η ε) ⊆ ball 0 a := by
  intro z hz
  have hx := hp (tsupport_comp_subset_preimage φ Complex.continuous_re
    (tsupport_mul_subset_left hz))
  have hy := hq (tsupport_comp_subset_preimage η (continuous_const.mul Complex.continuous_im)
    (tsupport_mul_subset_right (tsupport_mul_subset_right hz)))
  simp only [mem_ball,mem_closedBall,dist_zero_right,Real.norm_eq_abs,Pi.mul_apply,abs_mul,
    abs_inv,abs_of_pos he] at hx hy ⊢
  have hi := (inv_mul_le_iff₀ he).mp hy
  linarith [Complex.norm_le_abs_re_add_abs_im z]


theorem costaArticle_strip_unit_mass (hη : ContDiff ℝ ∞ η)
    (hq : tsupport η ⊆ closedBall 0 1) (h1 : deriv η 0 = 1) :
    (∫ t in Icc (0 : ℝ) 1, deriv (deriv η) t) = -1 := by
  have hc : HasCompactSupport η := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) hq
  rw [← costaArticle_strip_mass hη hc h1,← integral_Ici_eq_integral_Ioi]
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici Icc_subset_Ici_self
  intro t ht
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have hb := hq (tsupport_deriv_subset (tsupport_deriv_subset h))
  exact ht.2 ⟨ht.1,(le_abs_self t).trans (by simpa [mem_closedBall] using hb)⟩

def costaArticle_stripRescaled (φ η : ℝ → ℝ) (v : ℂ → ℝ) (e : ℝ) (p : ℝ × ℝ) :=
  (e^2 * deriv (deriv φ) p.1 * η p.2 + φ p.1 * deriv (deriv η) p.2) *
    v (p.1 + (e * p.2 : ℝ) * Complex.I)

theorem costaArticle_strip_limit (hφ : ContDiff ℝ ∞ φ) (hη : ContDiff ℝ ∞ η)
    (hq : tsupport η ⊆ closedBall 0 1) (h1 : deriv η 0 = 1)
    (a : ℝ) (v : ℂ → ℝ) (hv : Continuous v) :
    Tendsto (fun e => ∫ p in closedBall (0 : ℝ) a ×ˢ Icc (0 : ℝ) 1,
      costaArticle_stripRescaled φ η v e p) (𝓝[>] 0)
        (𝓝 (-(∫ t in closedBall (0 : ℝ) a, φ t * v t))) := by
  have h : Continuous (Function.uncurry (costaArticle_stripRescaled φ η v)) := by
    have hφ' := (smooth_deriv (smooth_deriv hφ)).continuous
    have hη' := (smooth_deriv (smooth_deriv hη)).continuous
    have hp := hφ.continuous
    have he := hη.continuous
    unfold Function.uncurry costaArticle_stripRescaled
    fun_prop
  have ht := (continuous_parametric_integral_of_continuous (μ := volume) h
    ((isCompact_closedBall (0 : ℝ) a).prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))).continuousWithinAt
    (x := (0:ℝ)) (s := Ioi 0)
  have hz : costaArticle_stripRescaled φ η v 0 = fun p =>
      (φ p.1 * v p.1) * deriv (deriv η) p.2 := by
    funext p
    simp [costaArticle_stripRescaled]
    ring
  unfold ContinuousWithinAt at ht
  simp only [hz,Measure.volume_eq_prod,setIntegral_prod_mul (fun t : ℝ => φ t * v t)
    (deriv (deriv η)),costaArticle_strip_unit_mass hη hq h1,mul_neg_one] at ht
  exact ht

theorem costaArticle_strip_change_variables (a : ℝ) (he : 0 < ε)
    (f : ℂ → ℝ) (hf : Continuous f) :
    (∫ z in Complex.measurableEquivRealProd ⁻¹' (closedBall (0 : ℝ) a ×ˢ Icc 0 ε), f z) =
      ∫ p in closedBall (0 : ℝ) a ×ˢ Icc (0 : ℝ) 1,
        ε * f (p.1 + (ε * p.2 : ℝ) * Complex.I) := by
  let F := fun p : ℝ × ℝ => f (p.1 + p.2 * Complex.I)
  let G := fun p : ℝ × ℝ => ε * f (p.1 + (ε * p.2 : ℝ) * Complex.I)
  have h := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding F (closedBall (0 : ℝ) a ×ˢ Icc 0 ε)
  have heq : (fun z => F (Complex.measurableEquivRealProd z)) = f := by
    funext z
    exact congrArg f (Complex.re_add_im z)
  rw [heq] at h
  rw [h,Measure.volume_eq_prod]
  have hF : Continuous F := by unfold F; fun_prop
  have hG : Continuous G := by unfold G; fun_prop
  rw [setIntegral_prod F (hF.continuousOn.integrableOn_compact
    ((isCompact_closedBall _ _).prod isCompact_Icc)),
    setIntegral_prod G (hG.continuousOn.integrableOn_compact
    ((isCompact_closedBall _ _).prod isCompact_Icc))]
  apply integral_congr_ae
  filter_upwards with x
  have hh := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun t => F (x,t)) ε
  rw [mul_zero,mul_one,intervalIntegral.integral_of_le he.le,
    intervalIntegral.integral_of_le zero_le_one,smul_eq_mul,← integral_const_mul] at hh
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]
  exact hh.symm

theorem costaArticle_strip_laplacian_limit {a r : ℝ} (hr : a < r)
    (hφ : ContDiff ℝ ∞ φ) (hp : tsupport φ ⊆ ball 0 a)
    (hη : ContDiff ℝ ∞ η) (hq : tsupport η ⊆ closedBall 0 1)
    (h1 : deriv η 0 = 1) (v : ℂ → ℝ) (hv : Continuous v) :
    Tendsto (fun e => ∫ z in costaArticle_upperHalfDisk r, Δ (T φ η e) z * v z)
      (𝓝[>] 0) (𝓝 (-(∫ t in closedBall (0 : ℝ) a, φ t * v t))) := by
  refine (costaArticle_strip_limit hφ hη hq h1 a v hv).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (sub_pos.mpr hr))] with e he he'
  change 0 < e at he
  change e < r - a at he'
  let S := Complex.measurableEquivRealProd ⁻¹' (closedBall (0 : ℝ) a ×ˢ Icc 0 e)
  have hs : S ⊆ costaArticle_upperHalfDisk r := by
    intro z hz
    change z.re ∈ closedBall (0 : ℝ) a ∧ z.im ∈ Icc 0 e at hz
    refine ⟨?_,hz.2.1⟩
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hz.2.1] at h
    rw [mem_closedBall,dist_zero_right]
    have hx : |z.re| ≤ a := by simpa [mem_closedBall] using hz.1
    linarith [hz.2.2]
  have hT : ContDiff ℝ 2 (T φ η e) := (costaArticle_strip_smooth hφ hη).of_le (by simp)
  symm
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (costaArticle_upperHalfDisk_compact r).measurableSet hs,
    costaArticle_strip_change_variables a he (fun z => Δ (T φ η e) z * v z) ((costaPlane_C2_laplacian_continuous _ hT).mul hv)]
  · apply integral_congr_ae
    filter_upwards with p
    rw [costaArticle_strip_laplacian hφ hη he]
    simp [costaArticle_stripRescaled,inv_mul_cancel_left₀ he.ne']
    field_simp
  · intro z hz
    rw [costaArticle_strip_laplacian hφ hη he]
    by_cases hx : z.re ∈ tsupport φ
    · have hy : e⁻¹ * z.im ∉ tsupport η := by
        intro ht
        have hb := hq ht
        rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hb
        apply hz.2
        exact ⟨ball_subset_closedBall (hp hx),hz.1.2,by
          simpa using (inv_mul_le_iff₀ he).mp ((le_abs_self _).trans hb)⟩
      simp [image_eq_zero_of_notMem_tsupport hy,image_eq_zero_of_notMem_tsupport
        (show e⁻¹ * z.im ∉ tsupport (deriv (deriv η)) from fun h => hy (tsupport_deriv_subset (tsupport_deriv_subset h)))]
    · simp [image_eq_zero_of_notMem_tsupport hx,image_eq_zero_of_notMem_tsupport
        (show z.re ∉ tsupport (deriv (deriv φ)) from fun h => hx (tsupport_deriv_subset (tsupport_deriv_subset h)))]

theorem costaArticle_strip_error {a r : ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hp : tsupport φ ⊆ ball 0 a) (hη : ContDiff ℝ ∞ η) (hq : tsupport η ⊆ closedBall 0 1)
    {f : ℂ → ℝ} (hf : IntegrableOn f (costaArticle_upperHalfDisk r)) :
    Tendsto (fun e => ∫ z in costaArticle_upperHalfDisk r, f z * T φ η e z)
      (𝓝[>] 0) (𝓝 0) := by
  have hcp : HasCompactSupport φ := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) (hp.trans ball_subset_closedBall)
  have hcq : HasCompactSupport η := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) hq
  obtain ⟨A,hA⟩ := hcp.exists_bound_of_continuous hφ.continuous
  obtain ⟨B,hB⟩ := hcq.exists_bound_of_continuous hη.continuous
  have hb (e : ℝ) (z : ℂ) :
      ‖f z * T φ η e z‖ ≤ ‖f z‖ * (A * (‖e‖ * B)) := by
    unfold costaArticle_stripTest
    simp only [norm_mul]
    gcongr
    · exact (norm_nonneg (φ 0)).trans (hA 0)
    · exact hA _
    · exact hB _
  have ht : Tendsto (fun e : ℝ => (∫ z in costaArticle_upperHalfDisk r, ‖f z‖) *
      (A * (‖e‖ * B))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun e : ℝ =>
      (∫ z in costaArticle_upperHalfDisk r, ‖f z‖) * (A * (‖e‖ * B))) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto
  refine squeeze_zero_norm (fun e => ?_) ht
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hf.norm.mul_const _) (ae_of_all _ (hb e))

theorem costaArticle_strip_trace_pairing {a r : ℝ} (ha : 0 < a) (hr : a < r)
    (hφ : ContDiff ℝ ∞ φ) (hp : tsupport φ ⊆ ball 0 (a/2))
    (v : ℂ → ℝ) (hv : Continuous v) (Y : ℝ → ℝ)
    {f : ℂ → ℝ} (hf : IntegrableOn f (costaArticle_upperHalfDisk r))
    (hw : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 a →
      (∀ t : ℝ, ψ t = 0) →
      (∫ z in costaArticle_upperHalfDisk r, Δ ψ z * v z + f z * ψ z) =
        -(∫ t in closedBall (0 : ℝ) a, fderiv ℝ ψ t Complex.I * Y t)) :
    (∫ t in closedBall (0 : ℝ) a, φ t * Y t) =
      ∫ t in closedBall (0 : ℝ) a, φ t * v t := by
  obtain ⟨η,hη,hq,h0,h1⟩ := costaArticle_strip_profile
  have hp' := hp.trans (ball_subset_ball (show a/2 ≤ a by linarith))
  have ht := (costaArticle_strip_laplacian_limit hr hφ hp' hη hq h1 v hv).add
    (costaArticle_strip_error hφ hp' hη hq hf)
  rw [add_zero] at ht
  apply neg_injective
  refine tendsto_nhds_unique tendsto_const_nhds (ht.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos ha))] with e he he'
  have hs : ContDiff ℝ ∞ (T φ η e) := costaArticle_strip_smooth hφ hη
  have hd := costaArticle_strip_boundary hφ hη (show 0 < e from he) h0 h1
  have hc := costaArticle_upperHalfDisk_compact r
  have hi : IntegrableOn (fun z => Δ (T φ η e) z * v z) (costaArticle_upperHalfDisk r) :=
    ((costaPlane_C2_laplacian_continuous _ (hs.of_le (by simp))).mul hv).continuousOn.integrableOn_compact hc
  have hj : IntegrableOn (fun z => f z * T φ η e z) (costaArticle_upperHalfDisk r) :=
    hf.mul_continuousOn hs.continuous.continuousOn hc
  rw [← integral_add hi hj,hw _ hs (costaArticle_strip_support he he' hp hq) (fun t => (hd t).1)]
  simp only [fun t : ℝ => (hd t).2]

theorem costaArticle_strip_trace_ae {a r : ℝ} (ha : 0 < a) (hr : a < r)
    (v : ℂ → ℝ) (hv : Continuous v) (Y : ℝ → ℝ) (hY : IntegrableOn Y (closedBall 0 a))
    {f : ℂ → ℝ} (hf : IntegrableOn f (costaArticle_upperHalfDisk r))
    (hw : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 a →
      (∀ t : ℝ, ψ t = 0) →
      (∫ z in costaArticle_upperHalfDisk r, Δ ψ z * v z + f z * ψ z) =
        -(∫ t in closedBall (0 : ℝ) a, fderiv ℝ ψ t Complex.I * Y t)) :
    ∀ᵐ t : ℝ ∂volume, t ∈ ball 0 (a/2) → Y t = v t := by
  let w := fun t : ℝ => v t
  have hc : Continuous w := hv.comp Complex.continuous_ofReal
  have hi : IntegrableOn w (closedBall 0 a) := hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ) a)
  have he : ∀ᵐ t : ℝ ∂volume, t ∈ ball 0 (a/2) → (Y - w) t = 0 := by
    have hs : ball (0 : ℝ) (a/2) ⊆ closedBall 0 a :=
      (ball_subset_ball (by linarith : a/2 ≤ a)).trans ball_subset_closedBall
    apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((hY.sub hi).mono_set hs).locallyIntegrableOn)
    intro ψ hψ _ ht
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 a)]
    · simp only [smul_eq_mul,Pi.sub_apply,mul_sub]
      rw [integral_sub (hY.continuousOn_mul hψ.continuous.continuousOn (isCompact_closedBall _ _))
        (hi.continuousOn_mul hψ.continuous.continuousOn (isCompact_closedBall _ _))]
      exact sub_eq_zero.mpr (costaArticle_strip_trace_pairing ha hr hψ ht v hv Y hf hw)
    · intro t ht'
      rw [image_eq_zero_of_notMem_tsupport (show t ∉ tsupport ψ from fun h => ht' (hs (ht h))),zero_smul]
  filter_upwards [he] with t ht
  exact fun h => sub_eq_zero.mp (ht h)

end SteklovLean.Costa
