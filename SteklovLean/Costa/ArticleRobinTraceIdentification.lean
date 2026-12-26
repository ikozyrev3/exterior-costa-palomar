module

public import SteklovLean.Costa.ArticleRobinDensities
public import SteklovLean.Costa.ArticleRobinStrip

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Metric Filter InnerProductSpace Laplacian
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000

local notation "D" => costaArticle_upperHalfDisk
local notation "σ" => costaArticle_fold
local notation "B" => CostaPhysicalHoleBoundary
local notation "R" => costaPhysicalHoleBoundaryRiemannianMeasure

theorem CostaArticleConformalPatch.trace_integrable {s : ℝ} {q : B s}
    (P : CostaArticleConformalPatch s q) (H : HoffmanMeeks1985CostaEmbeddedness)
    (hs : 0 < s) (ha : s < costaBoundaryAtlasRadius H)
    (a : ℝ) (ha' : 0 < a) (p : ℝ → B s)
    (hp : ∀ t, |t| ≤ a → (p t).val = costaTorusProjection (P.e t)) :
    ∃ b : ℝ, 0 < b ∧ b ≤ a ∧ ∀ Y : Lp ℝ 2 (R H s hs ha),
      IntegrableOn (fun t => Y (p t)) (closedBall 0 b) := by
  obtain ⟨d,hd,hdr,p',_,hp',hm⟩ := P.length_map H hs ha
  let b := min d a
  let K := closedBall (0 : ℝ) b
  refine ⟨b,lt_min hd ha',min_le_right _ _,?_⟩
  intro Y
  let : IsFiniteMeasure (R H s hs ha) := costaPhysicalHoleBoundaryRiemannianMeasure_isFinite H s hs ha
  have h := (hm K (isCompact_closedBall _ _) (closedBall_subset_closedBall
    (min_le_left _ _))).2.integrable_comp_of_integrable
      ((Lp.memLp Y).integrable (by norm_num)).integrableOn
  have hj : Measurable (fun t : ℝ => ENNReal.ofReal ‖deriv (⇑P.e) t‖) :=
    ((measurable_deriv (⇑P.e)).comp Complex.measurable_ofReal).norm.ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul' hj (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  have hb (t : ℝ) (ht : t ∈ K) : |t| ≤ b := by simpa [K,mem_closedBall] using ht
  have hr (t : ℝ) (ht : t ∈ K) : |t| ≤ P.r :=
    ((le_min_iff.mp (hb t ht)).1).trans hdr.le
  have hn (t : ℝ) (ht : t ∈ K) : ‖deriv (⇑P.e) t‖ ≠ 0 := by
    obtain ⟨x,_,_,hx⟩ := P.axis t (hr t ht)
    apply norm_ne_zero_iff.mpr
    intro he
    simp [he] at hx
  have hc : ContinuousOn (fun t : ℝ => ‖deriv (⇑P.e) t‖⁻¹) K := by
    intro t ht
    have hz : (t : ℂ) ∈ closedBall 0 P.r := by simpa [mem_closedBall] using hr t ht
    exact (((P.analytic _ hz).deriv.continuousAt.comp
      Complex.continuous_ofReal.continuousAt).norm.inv₀ (hn t ht)).continuousWithinAt
  apply (IntegrableOn.mul_continuousOn h hc (isCompact_closedBall _ _)).congr_fun _
    isClosed_closedBall.measurableSet
  intro t ht
  have he : p' t = p t := Subtype.ext ((hp' t (le_min_iff.mp (hb t ht)).1).trans
    (hp t (le_min_iff.mp (hb t ht)).2).symm)
  simp only [Function.comp_apply,he,ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul]
  field_simp [hn t ht]

theorem costaArticle_local_trace_identification {r a c s : ℝ}
    (hc : 0 < c) (hca : c ≤ a) (har : a < r)
    (u V F v : ℂ → ℝ) (Y k g : ℝ → ℝ)
    (hu : IntegrableOn u (D r)) (hV : ContinuousOn V (D r))
    (hF : IntegrableOn F (D r)) (hY : IntegrableOn Y (closedBall 0 c))
    (hv : ContinuousOn v (closedBall 0 c))
    (he : ∀ᵐ z : ℂ ∂volume, z ∈ ball 0 c → u (σ z) = v z)
    (hw : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 a →
      (∫ z in D r, (Δ ψ z + V z * ψ z) * u z - F z * ψ z) =
      ∫ t in closedBall (0 : ℝ) a, (-fderiv ℝ ψ t Complex.I + k t * s⁻¹ * ψ t) * Y t -
        k t * g t * ψ t) :
    ∀ᵐ t : ℝ ∂volume, t ∈ ball 0 (c/2) → Y t = v t := by
  let w : C(↥(closedBall (0 : ℂ) c),ℝ) := ⟨_,continuousOn_iff_continuous_domRestrict.mp hv⟩
  obtain ⟨W,hW⟩ := ContinuousMap.exists_restrict_eq isClosed_closedBall w
  have heq (z : ℂ) (hz : z ∈ closedBall 0 c) : W z = v z :=
    DFunLike.congr_fun hW ⟨z,hz⟩
  have hi : IntegrableOn (fun z => u z * V z - F z) (D r) :=
    (hu.mul_continuousOn hV (costaArticle_upperHalfDisk_compact _)).sub hF
  have ht : ∀ᵐ t : ℝ ∂volume, t ∈ ball 0 (c/2) → Y t = W t := by
    apply costaArticle_strip_trace_ae hc (hca.trans_lt har) W W.continuous Y hY hi
    intro ψ hψ hp h0
    refine Eq.trans ?_ ((hw ψ hψ (hp.trans (ball_subset_ball hca))).trans ?_)
    · apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae he,ae_restrict_mem
        (costaArticle_upperHalfDisk_compact r).measurableSet] with z hz hm
      by_cases h : z ∈ tsupport ψ
      · have hvz := hz (hp h)
        rw [(costaArticle_fold_upper hm).1] at hvz
        rw [heq z (ball_subset_closedBall (hp h)),← hvz]
        ring
      · have hzero : ψ =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds h] with x hx
          exact image_eq_zero_of_notMem_tsupport hx
        rw [(laplacian_congr_nhds hzero).eq_of_nhds,image_eq_zero_of_notMem_tsupport h]
        simp
    · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_closedBall.measurableSet
        (closedBall_subset_closedBall hca),← integral_neg]
      · apply integral_congr_ae
        filter_upwards with t
        simp [h0]
      · intro t ht
        have hn : (t : ℂ) ∉ tsupport ψ := by
          intro h
          exact ht.2 (by simpa [mem_closedBall] using
            (ball_subset_closedBall (hp h) : (t : ℂ) ∈ closedBall 0 c))
        simp [h0,fderiv_of_notMem_tsupport ℝ hn]
  filter_upwards [ht] with t ht'
  intro ht
  exact (ht' ht).trans (heq _ (by
    simpa [mem_closedBall] using (ball_subset_closedBall
      (ball_subset_ball (show c/2 ≤ c by linarith) ht) : t ∈ closedBall 0 c)))

theorem costaArticle_robin_holder_with_trace (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
        (q : CostaPhysicalHoleBoundary s), ∃ P : CostaArticleConformalPatch s q,
      ∃ a : ℝ, 0 < a ∧ a < P.r ∧ ∃ p : ℝ → CostaPhysicalHoleBoundary s, Continuous p ∧
        (∀ t, |t| ≤ a → (p t).val = costaTorusProjection (P.e t)) ∧
        ∀ (α : ℝ≥0), α ≤ 1 → ∀ (m : ℝ) (hm : 0 < m)
        (hf : ∀ x : CostaPhysicalHoleBoundary s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular H s ha x)))
        (f : C(CostaPhysicalHoleCarrier s,ℝ)) (g : C(CostaPhysicalHoleBoundary s,ℝ))
        (U : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α),
      let W := costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α
      let Y := costaArticleCompletedTrace H s hs ha hn α m hm hf U
      (∀ v, inner ℝ U v - (costaCompactifiedPotentialSup + 1) * inner ℝ (W U) (W v) =
        (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α (-f) g).fromCompletion v) →
      let u := costaArticle_patch_reading s (W U) P.e
      ∃ b : ℝ, 0 < b ∧ b ≤ a ∧ b ≤ 1/16 ∧
        ∃ v : ℂ → ℝ, (∀ᵐ z : ℂ ∂volume, z ∈ ball 0 (b/2) → u (σ z) = v z) ∧
          (∀ᵐ t : ℝ ∂volume, t ∈ ball 0 (b/4) → Y (p t) = v t) ∧
          (∀ β : ℝ≥0, 0 < β → β < 1/2 → ∃ C, HolderOnWith C β v (closedBall 0 (1/16))) ∧
          ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 (b/8) →
          let j := fun z => ‖deriv (⇑P.e) z‖ ^ 2
          let k := fun t : ℝ => ‖deriv (⇑P.e) t‖ *
            costaArticlePhysicalHoleShiftedRobinExponential H s hs ha (p t)
          let F := costaArticle_patch_reading s f P.e
          (∫ z in closedBall (0 : ℂ) (b/8), Δ ψ z * v z -
            (j (σ z) * F (σ z) - v z * (j (σ z) *
              costaCompactifiedPotential (costaTorusProjection (P.e (σ z))))) * ψ z) =
          ∫ t in closedBall (0 : ℝ) (b/8), 2 * k t * (s⁻¹ * v t - g (p t)) * ψ t := by
  obtain ⟨δ,hδ,h⟩ := costaArticle_robin_holder_representative H
  obtain ⟨d,hd,hw⟩ := costaArticle_boundary_transposition H
  refine ⟨min δ d,lt_min hδ hd,?_⟩
  intro s hs hsd ha hn q
  obtain ⟨P,a,ha',har,p,hp,hval,he⟩ := h s hs (lt_min_iff.mp hsd).1 ha hn q
  obtain ⟨l,hl,hlr,p',_,hp',ht⟩ := P.local_transposition H hs ha hn
  obtain ⟨c,hc,hcl,hi⟩ := P.trace_integrable H hs ha l hl p' hp'
  refine ⟨P,a,ha',har,p,hp,hval,?_⟩
  intro α hα m hm hf f g U W Y hu u
  obtain ⟨b,hb,hba,hbs,v,hv,hH⟩ := he α hα m hm hf f g U hu
  let t := min b c
  have ht0 : 0 < t := lt_min hb hc
  have htb : t ≤ b := min_le_left _ _
  have htc : t ≤ c := min_le_right _ _
  have hv' : ∀ᵐ z : ℂ ∂volume, z ∈ ball 0 (t/2) → u (σ z) = v z := by
    filter_upwards [hv] with z hz
    exact fun h => hz (ball_subset_ball (by linarith : t/2 ≤ b/2) h)
  have hw' := ht α hα (W U) Y f g (hw s hs (lt_min_iff.mp hsd).2 ha hn α m hm hf f g U hu)
  let j := fun z => ‖deriv (⇑P.e) z‖ ^ 2
  let k := fun x : ℝ => ‖deriv (⇑P.e) x‖ * costaArticlePhysicalHoleShiftedRobinExponential H s hs ha (p' x)
  let F := costaArticle_patch_reading s f P.e
  let : IsFiniteMeasure (costaPhysicalHoleFlatAreaMeasure s) :=
    costaPhysicalHoleFlatAreaMeasure_isFinite s
  have huI := P.reading_integrable (W U) ((Lp.memLp (W U)).integrable (by norm_num))
  have hF := P.reading_integrable f (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hj : ContinuousOn j (D P.r) := fun z hz =>
    ((P.analytic z hz.1).deriv.continuousAt.norm.pow 2).continuousWithinAt
  have hV : ContinuousOn (fun z => j z * costaCompactifiedPotential (costaTorusProjection (P.e z)))
      (D P.r) := hj.mul ((continuous_costaCompactifiedPotential.comp
        isCoveringMap_costaTorusProjection.continuous).comp_continuousOn
          (P.e.continuousOn.mono (inter_subset_left.trans P.source)))
  have hF' : IntegrableOn (fun z => j z * F z) (D P.r) := by
    simpa only [mul_comm,F] using hF.mul_continuousOn hj (costaArticle_upperHalfDisk_compact _)
  obtain ⟨C,hC⟩ := hH (1/4) (by norm_num) (by norm_num)
  have hcont := hC.continuousOn (by norm_num)
  have ht' := costaArticle_local_trace_identification (half_pos ht0)
    (show t/2 ≤ l by linarith) hlr u _ _ v (Y ∘ p') k (g ∘ p') (s := s)
    huI hV hF' ((hi Y).mono_set (closedBall_subset_closedBall (by linarith : t/2 ≤ c)))
    (hcont.mono (closedBall_subset_closedBall (by linarith))) hv' hw'
  refine ⟨t,ht0,htb.trans hba,htb.trans hbs,v,hv',?_,hH,?_⟩
  · filter_upwards [ht'] with x hx
    intro hx'
    have hx0 : |x| < t/4 := by simpa [mem_ball] using hx'
    have hpx : p x = p' x := Subtype.ext ((hval x (by linarith)).trans (hp' x (by linarith)).symm)
    rw [hpx]
    exact hx (by simpa [show t/2/2 = t/4 by ring] using hx')
  intro ψ hψ hψs j' k' F'
  have hr := costaArticle_reflected_robin u _ _ (Y ∘ p') k (g ∘ p') huI hV hF'
    hw' ψ hψ (hψs.trans (ball_subset_ball (by linarith)))
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_closedBall.measurableSet
    (closedBall_subset_closedBall (by linarith : t/8 ≤ P.r)),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_closedBall.measurableSet
    (closedBall_subset_closedBall (by linarith : t/8 ≤ l))] at hr
  · refine Eq.trans ?_ (hr.trans ?_)
    · apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hv',ae_restrict_mem
        isClosed_closedBall.measurableSet] with z hz hzm
      rw [hz (closedBall_subset_ball (by linarith : t/8 < t/2) hzm)]
    · apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae ht',ae_restrict_mem
        isClosed_closedBall.measurableSet] with x hx hxm
      have hxx : |x| ≤ t/8 := by simpa [mem_closedBall] using hxm
      have hpx : p' x = p x := Subtype.ext ((hp' x (by linarith)).trans (hval x (by linarith)).symm)
      rw [hx (closedBall_subset_ball (by linarith : t/8 < t/2/2) hxm)]
      simp only [k,k',Function.comp_apply,hpx]
  · intro x hx
    have hn : (x : ℂ) ∉ tsupport ψ := by
      intro h
      exact hx.2 (by simpa [mem_closedBall] using
        (ball_subset_closedBall (hψs h) : (x : ℂ) ∈ closedBall 0 (t/8)))
    rw [image_eq_zero_of_notMem_tsupport hn,mul_zero]
  · intro z hz
    have hn : z ∉ tsupport ψ := fun h => hz.2 (ball_subset_closedBall (hψs h))
    have hzero : ψ =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hn] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    rw [(laplacian_congr_nhds hzero).eq_of_nhds,image_eq_zero_of_notMem_tsupport hn]
    simp

end SteklovLean.Costa
