module

public import SteklovLean.Costa.ArticleInteriorPoisson
public import SteklovLean.Costa.ArticleRobinCauchyHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Metric Filter InnerProductSpace Laplacian
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000

local notation "T" => CostaParameterTorus
local notation "π₀" => costaTorusProjection
local notation "ν₀" => costaTorusHaarProbability

variable {b : ℝ} {C α : ℝ≥0} {F : ℂ → ℝ}

theorem costaArticle_disk_extension (hb : 0 < b) (hs : b ≤ 1/16)
    (ha : 0 < α) (hl : α ≤ 1) (hf : HolderOnWith C α F (closedBall 0 b)) :
    ∃ f : C(T,ℝ), MemHolder α f ∧ EqOn (f ∘ π₀) F (closedBall 0 b) := by
  let S := π₀ '' closedBall (0 : ℂ) b
  have hk : IsCompact S := (isCompact_closedBall _ _).image costaTorusProjection_lipschitz.continuous
  let : CompactSpace S := isCompact_iff_compactSpace.mp hk
  let : Nonempty S := ⟨⟨π₀ 0,mem_image_of_mem _ (mem_closedBall_self hb.le)⟩⟩
  choose p hp he using (fun q : S => show ∃ z ∈ closedBall (0 : ℂ) b, π₀ z = q.val from q.property)
  have hi (x y : ℂ) (hx : x ∈ closedBall 0 b) (hy : y ∈ closedBall 0 b) :
      dist (π₀ x) (π₀ y) = dist x y := by
    apply costaTorusProjection_dist_eq_of_norm_sub_le
    rw [mem_closedBall,dist_zero_right] at hx hy
    linarith [norm_sub_le x y]
  have his : Isometry p := Isometry.of_dist_eq (fun x y => by
    rw [← hi _ _ (hp x) (hp y),he,he]; rfl)
  have h : HolderWith C α (F ∘ p) := by
    intro x y
    rw [← his.edist_eq x y]
    exact hf _ (hp x) _ (hp y)
  let g : C(S,ℝ) := ⟨_,h.continuous ha⟩
  obtain ⟨f,hf',he'⟩ := costaArticle_holder_extension S α ha hl g h.memHolder
  refine ⟨f,hf'.memHolder,?_⟩
  intro z hz
  let q : S := ⟨π₀ z,mem_image_of_mem _ hz⟩
  have heq : p q = z := dist_eq_zero.mp (by rw [← hi _ _ (hp q) hz,he]; exact dist_self _)
  exact (he' q).trans (congrArg F heq)

theorem costaArticle_disk_poisson (hb : 0 < b) (hs : b ≤ 1/16)
    (ha : 0 < α) (hl : α < 1) (hf : HolderOnWith C α F (closedBall 0 b)) :
    ∃ u : ℂ → ℝ, ContDiff ℝ 2 u ∧ (∃ K, HolderWith K α (fderiv ℝ (fderiv ℝ u))) ∧
      EqOn (Δ u) F (closedBall 0 b) := by
  obtain ⟨f,hf',he⟩ := costaArticle_disk_extension hb hs ha hl.le hf
  let S := π₀ '' closedBall (0 : ℂ) b
  have hk : IsCompact S := (isCompact_closedBall _ _).image costaTorusProjection_lipschitz.continuous
  have hn : S.Nonempty := ⟨_,mem_image_of_mem π₀ (mem_closedBall_self hb.le)⟩
  have hq : π₀ (1/4) ∉ S := by
    rintro ⟨z,hz,heq⟩
    rw [mem_closedBall,dist_zero_right] at hz
    have hnorm : ‖(1/4 : ℂ)‖ = 1/4 := by norm_num
    have hdist := costaTorusProjection_dist_eq_of_norm_sub_le
      (show ‖z-(1/4 : ℂ)‖ ≤ 1/2 by linarith [norm_sub_le z (1/4 : ℂ)])
    rw [heq,dist_self] at hdist
    rw [dist_eq_zero.mp hdist.symm,hnorm] at hz
    linarith
  let d : C(T,ℝ) := ⟨fun q => infDist q S,continuous_infDist_pt S⟩
  have hd : MemHolder α d := by
    let M : ℝ≥0 := 1 + ‖d‖₊
    have hL : LipschitzWith M d :=
      (lipschitz_infDist_pt S).weaken (le_add_of_nonneg_right (by positivity))
    exact (compactLipschitz_holderWith d M hL (fun q =>
      (d.norm_coe_le_norm q).trans (by change _ ≤ 1 + ‖d‖; linarith)) α hl.le).memHolder
  have hne : (∫ q, d q ∂ν₀) ≠ 0 := by
    intro hz
    have hae := (integral_eq_zero_iff_of_nonneg (f := ⇑d) (fun _ => infDist_nonneg)
      (d.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hz
    have heq := congrFun (Measure.eq_of_ae_eq hae d.continuous continuous_const) (π₀ (1/4))
    exact ((hk.isClosed.notMem_iff_infDist_pos hn).mp hq).ne' heq
  let c := (∫ q, f q ∂ν₀) / ∫ q, d q ∂ν₀
  let y := compactHolderOfMemHolder α f hf' - c • compactHolderOfMemHolder α d hd
  have hy : ∫ q, costaHolderTargetToContinuous α y q ∂ν₀ = 0 := by
    unfold y
    rw [map_sub,map_smul]
    change (∫ q, f q - c * d q ∂ν₀) = 0
    rw [integral_sub (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((d.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _),
      integral_const_mul,div_mul_cancel₀ _ hne,sub_self]
  let v := costaHolderPoissonInverse α ha hl y
  let u := costaHolderSourceToCompactC2 α v
  refine ⟨u.val ∘ π₀,contDiff_costaCompactC2Cover u,?_,?_⟩
  · have h := (costaHolderSource_canonicalHessian_memHolder α v).holderWith.comp
      costaTorusProjection_lipschitz.holderWith
    rw [mul_one] at h
    rw [show fderiv ℝ (fderiv ℝ (u.val ∘ π₀)) = costaCompactC2Hessian u ∘ π₀ from
      funext fun z => (costaCompactC2Hessian_lift u z).symm]
    exact ⟨_,h⟩
  · intro z hz
    rw [← costaCompactScalarLaplacian_lift]
    unfold u
    rw [← costaHolderLaplacian_actual,show costaHolderLaplacian α v = y from
      costaHolderPoissonInverse_solves α ha hl y hy]
    unfold y
    rw [map_sub,map_smul]
    change f (π₀ z) - c * infDist (π₀ z) S = F z
    rw [infDist_zero_of_mem (mem_image_of_mem π₀ hz : π₀ z ∈ S),mul_zero,sub_zero]
    exact he hz

def costaArticle_volume_layer (b : ℝ) (F : ℂ → ℝ) :=
  costaArticle_log_layer (volume.restrict (closedBall (0 : ℂ) b)) id F

local notation "V" => costaArticle_volume_layer

theorem costaArticle_volume_continuous (hs : b ≤ 1/16) (hf : ContinuousOn F (closedBall 0 b)) :
    ContinuousOn (V b F) (closedBall 0 b) := by
  obtain ⟨M,hM⟩ := costaArticle_continuous_potential_holder hs (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) hf (continuousOn_const (c := (0:ℝ)))
  intro z hz
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun w : ℂ => M * dist w z ^ (1/2 : ℝ)) (𝓝[closedBall 0 b] z) (𝓝 0) := by
    simpa [Real.zero_rpow] using (show Continuous (fun w : ℂ =>
      M * dist w z ^ (1/2 : ℝ)) by fun_prop (disch := norm_num)).continuousWithinAt
      (x := z) (s := closedBall 0 b) |>.tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hn (x : ℂ) (hx : x ∈ closedBall 0 b) : ‖x‖ ≤ 1/16 := by
    simpa [mem_closedBall] using closedBall_subset_closedBall hs hx
  simpa [Real.dist_eq,costaArticle_volume_layer,costaArticle_robin_potential,costaArticle_log_layer]
    using hM w z (hn w hw) (hn z hz)

theorem costaArticle_volume_remainder (hb : 0 < b) (hs : b ≤ 1/16)
    (hf : ContinuousOn F (closedBall 0 b)) {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (he : EqOn (Δ u) F (closedBall 0 b)) :
    ∃ w : ℂ → ℝ, ContDiff ℝ ∞ w ∧ EqOn (V b F) (w + u) (ball 0 (b/2)) := by
  have hc := costaArticle_volume_continuous hs hf
  have hi := (hc.sub hu.continuous.continuousOn).integrableOn_compact
    (μ := volume) (isCompact_closedBall _ _)
  suffices h : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 b →
      (∫ z in closedBall (0 : ℂ) b, (V b F - u) z * Δ ψ z) = 0 by
    obtain ⟨w,hw,heq⟩ := costaArticle_disk_weyl _ b hb hi h
    refine ⟨w,hw,Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_ball
      (hc.mono ((ball_subset_ball (by linarith : b/2 ≤ b)).trans ball_subset_closedBall))
      (hw.continuous.add hu.continuous).continuousOn⟩
    filter_upwards [ae_restrict_of_ae heq,ae_restrict_mem measurableSet_ball] with z hz hm
    exact sub_eq_iff_eq_add.mp (hz hm)
  intro ψ hψ ht
  have h2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  have hts := ht.trans ball_subset_closedBall
  have hcp : HasCompactSupport ψ := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) hts
  have hvol : (∫ z : ℂ, V b F z * Δ ψ z) = ∫ z in closedBall (0 : ℂ) b, F z * ψ z := by
    apply costaArticle_log_layer_test measurable_id
      (hf.integrableOn_compact (isCompact_closedBall _ _)) _ ψ h2 (ht.trans (ball_subset_ball hs))
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hz
    simpa [mem_closedBall] using closedBall_subset_closedBall hs hz
  have hfull (v : ℂ → ℝ) : (∫ z in closedBall (0 : ℂ) b, v z * Δ ψ z) = ∫ z : ℂ, v z * Δ ψ z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hzero : ψ =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds (show z ∉ tsupport ψ from
        fun h => hz (hts h))] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    rw [(laplacian_congr_nhds hzero).eq_of_nhds]
    simp
  have hd := costaPlane_C2_laplacian_continuous ψ h2
  simp only [Pi.sub_apply,sub_mul]
  rw [integral_sub (f := fun z => V b F z * Δ ψ z) (g := fun z => u z * Δ ψ z) ((hc.mul hd.continuousOn).integrableOn_compact (isCompact_closedBall _ _))
    ((hu.continuous.mul hd).continuousOn.integrableOn_compact (isCompact_closedBall _ _)),
    hfull,hfull,hvol,costaPlane_C2_green_identity u ψ hu h2 hcp,sub_eq_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 b)
    (f := fun z => Δ u z * ψ z)]
  · exact setIntegral_congr_fun isClosed_closedBall.measurableSet (fun z hz => by rw [he hz])
  · intro z hz
    rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport ψ from fun h => hz (hts h)),mul_zero]

lemma smooth_add_holder {w u : ℂ → ℝ} {K : ℝ≥0}
    (hs : b ≤ 1/16) (hl : α < 1) (hw : ContDiff ℝ ∞ w) (hu : ContDiff ℝ 2 u)
    (hK : HolderOnWith K α (fderiv ℝ (fderiv ℝ u)) (closedBall 0 b)) :
    ∃ M, HolderOnWith M α (fderiv ℝ (fderiv ℝ (w + u))) (closedBall 0 b) := by
  have hw' : ContDiff ℝ 1 (fderiv ℝ w) := hw.fderiv_right (by simp)
  have hu' : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hw'' : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ w)) :=
    (hw.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  obtain ⟨L,hL⟩ := hw''.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : ℂ) b) (isCompact_closedBall _ _)
  have hd : fderiv ℝ (w+u) = fderiv ℝ w + fderiv ℝ u :=
    funext fun z => fderiv_add (hw.differentiable (by simp) z) (hu.differentiable (by norm_num) z)
  rw [hd]
  refine ⟨L+K,?_⟩
  intro x hx y hy
  have hxy : dist x y ≤ dist x y ^ (α : ℝ) := by
    by_cases h : x = y
    · subst y; rw [dist_self]; positivity
    have h1 : dist x y ≤ 1 := by
      linarith [dist_triangle_right x y 0,mem_closedBall.mp hx,mem_closedBall.mp hy]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr h) h1
      (show (α : ℝ) ≤ 1 by exact_mod_cast hl.le)
  have h := add_le_add ((hL.dist_le_mul _ hx _ hy).trans
    (mul_le_mul_of_nonneg_left hxy L.coe_nonneg)) (hK.dist_le hx hy)
  rw [← add_mul,← NNReal.coe_add] at h
  rw [fderiv_add (hw'.differentiable one_ne_zero x) (hu'.differentiable one_ne_zero x),
    fderiv_add (hw'.differentiable one_ne_zero y) (hu'.differentiable one_ne_zero y),
    edist_dist,edist_dist]
  simpa only [ENNReal.ofReal_mul (L+K).coe_nonneg,ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist x y) α.coe_nonneg] using
    ENNReal.ofReal_le_ofReal ((dist_add_add_le _ _ _ _).trans h)

theorem costaArticle_volume_C2_holder (hb : 0 < b) (hs : b ≤ 1/16)
    (ha : 0 < α) (hl : α < 1) (hf : HolderOnWith C α F (closedBall 0 b)) :
    ∃ v : ℂ → ℝ, ContDiff ℝ 2 v ∧ EqOn (V b F) v (ball 0 (b/2)) ∧
      ∃ M, HolderOnWith M α (fderiv ℝ (fderiv ℝ v)) (closedBall 0 b) := by
  obtain ⟨u,hu,⟨K,hK⟩,he⟩ := costaArticle_disk_poisson hb hs ha hl hf
  obtain ⟨w,hw,hwv⟩ := costaArticle_volume_remainder hb hs (hf.continuousOn ha) hu he
  refine ⟨w+u,(hw.of_le (by simp)).add hu,hwv,?_⟩
  exact smooth_add_holder hs hl hw hu (hK.holderOnWith _)

local notation "D" => costaArticle_upperHalfDisk
local notation "L" => costaArticle_diameter_layer
local notation "G" => costaArticle_diameter_gradient
local notation "J" => costaArticle_diameter_hessian

theorem costaArticle_robin_split_regular (hb : 0 < b) (hs : b ≤ 1/16)
    (ha : 0 < α) (hl : α < 1) (hf : HolderOnWith C α F (closedBall 0 b))
    {u : ℂ → ℝ} {g : ℝ → ℝ} (hu : ContinuousOn u (closedBall 0 b))
    (hg : ContinuousOn g (closedBall 0 b))
    (he : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 b →
      (∫ z in closedBall (0 : ℂ) b, Δ ψ z * u z - F z * ψ z) =
        ∫ t in closedBall (0 : ℝ) b, g t * ψ t) :
    ∃ v : ℂ → ℝ, ContDiff ℝ 2 v ∧ EqOn u (v + L b g) (ball 0 (b/2)) ∧
      ∃ M, HolderOnWith M α (fderiv ℝ (fderiv ℝ v)) (closedBall 0 b) := by
  obtain ⟨v,hv,heq,⟨M,hM⟩⟩ := costaArticle_volume_C2_holder hb hs ha hl hf
  obtain ⟨w,hw,hw'⟩ := (costaArticle_continuous_robin_bootstrap hb hs hu
    (hf.continuousOn ha) hg he).1
  refine ⟨w+v,(hw.of_le (by simp)).add hv,?_,smooth_add_holder hs hl hw hv hM⟩
  intro z hz
  rw [hw' hz]
  change w z + (V b F z + L b g z) = w z + v z + L b g z
  rw [heq hz,add_assoc]

theorem costaArticle_robin_upper_C2 {r : ℝ} {K : ℝ≥0} {g h : ℝ → ℝ} {u v : ℂ → ℝ}
    (hb : 0 < b) (hs : b ≤ 1/16) (hr : r < b/2) (ha : 0 < α) (hl : α < 1)
    (hv : ContDiff ℝ 2 v) (he : EqOn u (v + L b g) (ball 0 (b/2)))
    (hK : HolderOnWith K α (fderiv ℝ (fderiv ℝ v)) (closedBall 0 b))
    (hd : ∀ t ∈ closedBall (0 : ℝ) b, HasDerivAt g (h t) t)
    (hh : HolderOnWith C α h (closedBall 0 b)) :
    ContDiffOn ℝ 2 u (D r) ∧
    (∀ z ∈ D r, HasFDerivWithinAt u ((fderiv ℝ v + G b g) z) (D r) z) ∧
    (∀ z ∈ D r, HasFDerivWithinAt (fderiv ℝ v + G b g)
      ((fderiv ℝ (fderiv ℝ v) + J b g h) z) (D r) z) ∧
    ∃ M, HolderOnWith M α (fderiv ℝ (fderiv ℝ v) + J b g h) (D r) := by
  have hr' : r < b := by linarith
  obtain ⟨hc,h₁,h₂,M,hM⟩ := costaArticle_diameter_C2_holder hb hs hr' hd hh ha hl
  have hsub : D r ⊆ ball 0 (b/2) := inter_subset_left.trans (closedBall_subset_ball hr)
  have hv' : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  refine ⟨(hv.contDiffOn.add hc).congr (he.mono hsub),?_,?_,K+M,?_⟩
  · intro z hz
    exact (((hv.differentiable (by norm_num) z).hasFDerivAt.hasFDerivWithinAt).add
      (h₁ z hz)).congr (he.mono hsub) (he (hsub hz))
  · intro z hz
    exact ((hv'.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt).add (h₂ z hz)
  intro x hx y hy
  have hsub' : D r ⊆ closedBall 0 b := inter_subset_left.trans (closedBall_subset_closedBall hr'.le)
  have hs' := add_le_add (hK.dist_le (hsub' hx) (hsub' hy)) (hM.dist_le hx hy)
  rw [← add_mul,← NNReal.coe_add] at hs'
  rw [Pi.add_apply,Pi.add_apply,edist_dist,edist_dist]
  simpa only [ENNReal.ofReal_mul (K+M).coe_nonneg,ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist x y) α.coe_nonneg] using
    ENNReal.ofReal_le_ofReal ((dist_add_add_le _ _ _ _).trans hs')

theorem costaArticle_robin_axis_C1 {r : ℝ} {g : ℝ → ℝ} {u v : ℂ → ℝ}
    (hb : 0 < b) (hs : b ≤ 1/16) (hr : r < b/2) (ha : 0 < α) (hl : α < 1)
    (hv : ContDiff ℝ 2 v) (he : EqOn u (v + L b g) (ball 0 (b/2)))
    (hg : HolderOnWith C α g (closedBall 0 b)) :
    ∃ p : ℝ → ℝ, (∀ t ∈ closedBall (0 : ℝ) r, HasDerivAt (fun t : ℝ => u t) (p t) t) ∧
      ∃ M, HolderOnWith M α p (closedBall 0 r) := by
  have hr' : r < b := by linarith
  have hv' : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  let q := fun t : ℝ => fderiv ℝ v t 1
  let w := fun t : ℝ => G b g t 1
  have hq : ContDiff ℝ 1 q := (hv'.comp Complex.ofRealCLM.contDiff).clm_apply contDiff_const
  obtain ⟨N,hN⟩ := hq.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : ℝ) r) (isCompact_closedBall _ _)
  obtain ⟨M,hM⟩ := costaArticle_diameter_gradient_holder hg ha hl hb hr' (hr'.le.trans hs)
  have hm (x : ℝ) (hx : x ∈ closedBall (0 : ℝ) r) : (x : ℂ) ∈ D r :=
    ⟨by simpa [mem_closedBall] using hx,by simp⟩
  refine ⟨q+w,?_,N+M,?_⟩
  · intro t ht
    have ht' : |t| ≤ r := by simpa [mem_closedBall] using ht
    have h1 : HasDerivAt (fun x : ℝ => v x) (q t) t := by
      simpa [q,Function.comp_def] using ((hv.differentiable (by norm_num) (t : ℂ)).hasFDerivAt.comp_hasDerivAt
        t (Complex.ofRealCLM.hasDerivAt (x := t)))
    apply (h1.add (costaArticle_diameter_axis_deriv hb hs hg ha (ht'.trans_lt hr'))).congr_of_eventuallyEq
    filter_upwards [Complex.continuous_ofReal.continuousAt (isOpen_ball.mem_nhds
      (closedBall_subset_ball hr (hm t ht).1))] with x hx
    exact he hx
  intro x hx y hy
  have hd : dist x y ≤ dist x y ^ (α : ℝ) := by
    by_cases h : x = y
    · subst y; rw [dist_self]; positivity
    have h1 : dist x y ≤ 1 := by
      linarith [dist_triangle_right x y 0,mem_closedBall.mp hx,mem_closedBall.mp hy]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr h) h1
      (show (α : ℝ) ≤ 1 by exact_mod_cast hl.le)
  have hw : dist (w x) (w y) ≤ M * dist x y ^ (α : ℝ) := by
    have h := hM.dist_le (hm x hx) (hm y hy)
    rw [dist_eq_norm,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real] at h
    rw [dist_eq_norm,dist_eq_norm]
    exact ((G b g x - G b g y).le_opNorm 1).trans (by simpa using h)
  have h := add_le_add ((hN.dist_le_mul _ hx _ hy).trans
    (mul_le_mul_of_nonneg_left hd N.coe_nonneg)) hw
  rw [← add_mul,← NNReal.coe_add] at h
  rw [Pi.add_apply,Pi.add_apply,edist_dist,edist_dist]
  simpa only [ENNReal.ofReal_mul (N+M).coe_nonneg,ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist x y) α.coe_nonneg] using
    ENNReal.ofReal_le_ofReal ((dist_add_add_le _ _ _ _).trans h)

end SteklovLean.Costa
