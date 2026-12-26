module

public import SteklovLean.Costa.ArticleRobinTraceIdentification

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Metric Filter InnerProductSpace Laplacian
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000

local notation "D" => costaArticle_upperHalfDisk
local notation "σ" => costaArticle_fold
local notation "G" => costaPlaneLocalizedLogPotential

theorem costaArticle_bounded_layer_modulus {Z : Type} [MeasurableSpace Z] {ν : Measure Z}
    {p : Z → ℂ} (hp : Measurable p) (hz : ∀ᵐ t ∂ν, ‖p t‖ ≤ 1/16)
    (hn : ∀ x : ℂ, ∀ᵐ t ∂ν, x ≠ p t) {g : Z → ℝ} (hg : AEStronglyMeasurable g ν) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᵐ t ∂ν, |g t| ≤ M)
    (β : ℝ) (hb : 0 < β) (hb' : β ≤ 1) (C : ℝ)
    (hC : ∀ x : ℂ, ‖x‖ ≤ 1/16 →
      Integrable (fun t => (‖x - p t‖ ^ (-β))) ν ∧
      (∫ t, (‖x - p t‖ ^ (-β)) ∂ν) ≤ C)
    (x y : ℂ) (hx : ‖x‖ ≤ 1/16) (hy : ‖y‖ ≤ 1/16) :
    |costaArticle_log_layer ν p g x - costaArticle_log_layer ν p g y| ≤
      (2 * Real.pi)⁻¹ * β⁻¹ * (M * (C + C)) * dist x y ^ β := by
  let w := fun x t => ‖x - p t‖ ^ (-β)
  have hi (x : ℂ) (hx : ‖x‖ ≤ 1/16) : Integrable (fun t => g t * G (x - p t)) ν := by
    have hm : Measurable G := by
      unfold costaPlaneLocalizedLogPotential costaPlaneLogPotential
      exact costaPlaneLogCutoff.continuous.measurable.mul
        (measurable_const.mul (Real.measurable_log.comp (measurable_id.norm.pow_const 2)))
    apply (((hC x hx).1.const_mul M).const_mul ((2 * Real.pi)⁻¹ * β⁻¹)).mono'
      (hg.mul (hm.comp (measurable_const.sub hp)).aestronglyMeasurable)
    filter_upwards [hz,hn x,hbound] with t ht hne hgt
    simp only [Pi.mul_apply,Function.comp_apply,Pi.sub_apply]
    rw [costaArticle_log_small hx ht,norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
    have hl : ‖x-p t‖ ≤ 1 := by linarith [norm_sub_le x (p t)]
    rw [abs_of_nonpos (Real.log_nonpos (norm_nonneg _) hl)]
    have h := Real.log_le_rpow_div (inv_nonneg.mpr (norm_nonneg (x-p t))) hb
    rw [Real.log_inv,Real.inv_rpow (norm_nonneg _),← Real.rpow_neg (norm_nonneg _)] at h
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ (2 * Real.pi)⁻¹)) (abs_nonneg (g t))).trans (by
        rw [show |g t| * ((2 * Real.pi)⁻¹ * (‖x - p t‖ ^ (-β) / β)) =
          (2 * Real.pi)⁻¹ * β⁻¹ * (|g t| * ‖x - p t‖ ^ (-β)) by ring]
        gcongr)
  let c := (2 * Real.pi)⁻¹ * β⁻¹ * dist x y ^ β
  have hc : 0 ≤ c := by unfold c; positivity
  unfold costaArticle_log_layer
  rw [← integral_sub (hi x hx) (hi y hy),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h2 := (hC x hx).1
  have h3 := (hC y hy).1
  have hm := ((h2.add h3).const_mul M).const_mul c
  refine (integral_mono_ae ((hi x hx).sub (hi y hy)).norm hm ?_).trans ?_
  · filter_upwards [hz,hn x,hn y,hbound] with t ht hxt hyt hgt
    simp only [Pi.sub_apply,Pi.add_apply,costaArticle_log_small hx ht,costaArticle_log_small hy ht,← mul_sub,Real.norm_eq_abs,abs_mul,
      abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
    have hd := costaArticle_log_difference_bound x y (p t) hxt hyt β hb hb'
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
      (by positivity : 0 ≤ (2 * Real.pi)⁻¹)) (abs_nonneg (g t))).trans ?_
    exact le_trans (le_of_eq (show _ = c * (|g t| * (w x t + w y t)) by unfold c w; ring))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgt (by unfold w; positivity)) hc)
  · simp only [Pi.add_apply,integral_const_mul,integral_add h2 h3]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (hC x hx).2 (hC y hy).2) hM) hc) (le_of_eq ?_)
    unfold c
    ring

lemma bound_data {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [MeasurableSpace Z] [BorelSpace Z] {ν : Measure Z} {K : Set Z} (hk : IsCompact K)
    {f : Z → ℝ} (hf : ContinuousOn f K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂ν.restrict K, |f t| ≤ M := by
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hf
  refine ⟨max M 0,le_max_right _ _,?_⟩
  filter_upwards [ae_restrict_mem hk.measurableSet] with t ht
  rw [← Real.norm_eq_abs]
  exact (hM t ht).trans (le_max_left _ _)

theorem costaArticle_continuous_potential_holder {b β : ℝ} (hb : b ≤ 1/16)
    (hβ : 0 < β) (hβ' : β < 1) {F : ℂ → ℝ} {g : ℝ → ℝ}
    (hf : ContinuousOn F (closedBall 0 b)) (hg : ContinuousOn g (closedBall 0 b)) :
    ∃ C : ℝ, ∀ x y : ℂ, ‖x‖ ≤ 1/16 → ‖y‖ ≤ 1/16 →
      |costaArticle_robin_potential b F g x - costaArticle_robin_potential b F g y| ≤
        C * dist x y ^ β := by
  obtain ⟨A,hA⟩ := costaArticle_inverse_weight (β := β/2) (volume : Measure ℂ) (by simp) hb
    (by simp; linarith)
  obtain ⟨L,hL⟩ := costaArticle_diameter_weight hb (half_pos hβ) (by linarith)
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x ^ (-(β/2)))^2 = x ^ (-β) := by
    rw [← Real.rpow_mul_natCast hx]
    congr 1
    norm_num
  simp only [hpow _ (norm_nonneg _)] at hA hL
  obtain ⟨M,hM,hM'⟩ := bound_data (ν := volume) (isCompact_closedBall _ _) hf
  obtain ⟨N,hN,hN'⟩ := bound_data (ν := volume) (isCompact_closedBall _ _) hg
  have hv := costaArticle_bounded_layer_modulus measurable_id (by
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with t ht
    exact le_trans (by simpa [mem_closedBall] using ht : ‖t‖ ≤ b) hb)
    (by intro x; apply ae_restrict_of_ae; simp [ae_iff])
    (hf.aestronglyMeasurable isClosed_closedBall.measurableSet) hM hM' β hβ hβ'.le A hA
  have hd := costaArticle_bounded_layer_modulus Complex.measurable_ofReal (by
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with t ht
    exact le_trans (by simpa [mem_closedBall] using ht : ‖(t:ℂ)‖ ≤ b) hb)
    (by
      intro x
      have hn : ∀ᵐ t : ℝ ∂volume, x.re ≠ t := by simp [ae_iff]
      filter_upwards [ae_restrict_of_ae hn] with t ht
      exact fun h => ht (congrArg Complex.re h))
    (hg.aestronglyMeasurable isClosed_closedBall.measurableSet) hN hN' β hβ hβ'.le L hL
  refine ⟨(2 * Real.pi)⁻¹ * β⁻¹ * (M * (A + A)) +
    (2 * Real.pi)⁻¹ * β⁻¹ * (N * (L + L)),?_⟩
  intro x y hx hy
  unfold costaArticle_robin_potential
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hv x y hx hy) (hd x y hx hy))

lemma smooth_plus_potential {b : ℝ} (hbs : b ≤ 1/16) {F : ℂ → ℝ} {g : ℝ → ℝ}
    (hF : ContinuousOn F (closedBall 0 b)) (hg : ContinuousOn g (closedBall 0 b))
    {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (β : ℝ≥0) (hβ : 0 < β) (hβ' : β < 1) :
    ∃ C, HolderOnWith C β (w + costaArticle_robin_potential b F g) (closedBall 0 (1/16)) := by
  have hlt' : (β : ℝ) < 1 := by exact_mod_cast hβ'
  obtain ⟨A,hA⟩ := costaArticle_continuous_potential_holder hbs (by exact_mod_cast hβ) hlt' hF hg
  obtain ⟨K,hK⟩ := hw.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : ℂ) (1/16)) (isCompact_closedBall _ _)
  let C := K + A.toNNReal
  refine ⟨C,?_⟩
  intro x hx y hy
  have hx' : ‖x‖ ≤ 1/16 := by simpa [mem_closedBall] using hx
  have hy' : ‖y‖ ≤ 1/16 := by simpa [mem_closedBall] using hy
  have hd' : dist x y ≤ dist x y ^ (β : ℝ) := by
    by_cases hxy : x = y
    · subst y; rw [dist_self]; positivity
    have hs' : dist x y ≤ 1 := by rw [dist_eq_norm]; linarith [norm_sub_le x y]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (dist_pos.mpr hxy) hs' (show (β : ℝ) ≤ 1 by linarith)
  have hh := add_le_add ((hK.dist_le_mul x hx y hy).trans
      (mul_le_mul_of_nonneg_left hd' K.coe_nonneg))
    ((hA x y hx' hy').trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal A)
      (Real.rpow_nonneg dist_nonneg _)))
  rw [Real.dist_eq,← add_mul] at hh
  rw [edist_dist,edist_dist,Real.dist_eq,Pi.add_apply,Pi.add_apply,add_sub_add_comm]
  have h := ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans hh)
  rw [← NNReal.coe_add] at h
  simpa only [ENNReal.ofReal_mul (K + A.toNNReal).coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist x y) β.coe_nonneg] using h

theorem costaArticle_continuous_robin_bootstrap {b : ℝ} (hb : 0 < b) (hbs : b ≤ 1/16)
    {u F : ℂ → ℝ} {g : ℝ → ℝ} (hu : ContinuousOn u (closedBall 0 b))
    (hF : ContinuousOn F (closedBall 0 b)) (hg : ContinuousOn g (closedBall 0 b))
    (he : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 b →
      (∫ z in closedBall (0 : ℂ) b, Δ ψ z * u z - F z * ψ z) =
        ∫ t in closedBall (0 : ℝ) b, g t * ψ t) :
    (∃ w : ℂ → ℝ, ContDiff ℝ ∞ w ∧
      EqOn u (w + costaArticle_robin_potential b F g) (ball 0 (b/2))) ∧
    ∀ β : ℝ≥0, 0 < β → β < 1 → ∃ C, HolderOnWith C β u (ball 0 (b/2)) := by
  have hr := costaArticle_robin_harmonic_remainder le_rfl le_rfl hbs u F g
    (hu.integrableOn_compact (isCompact_closedBall _ _))
    (hF.integrableOn_compact (isCompact_closedBall _ _))
    (hg.integrableOn_compact (isCompact_closedBall _ _)) he
  obtain ⟨w,hw,heq⟩ := costaArticle_disk_weyl _ b hb hr.1 hr.2
  have hs : ball (0 : ℂ) (b/2) ⊆ closedBall 0 b :=
    (ball_subset_ball (by linarith : b/2 ≤ b)).trans ball_subset_closedBall
  have hs' := hs.trans (closedBall_subset_closedBall hbs)
  have hh := smooth_plus_potential hbs hF hg hw
  obtain ⟨C,hC⟩ := hh (1/2) (by norm_num) (by norm_num)
  have h : EqOn u (w + costaArticle_robin_potential b F g) (ball 0 (b/2)) := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ isOpen_ball (hu.mono hs)
      ((hC.continuousOn (by norm_num)).mono hs')
    filter_upwards [ae_restrict_of_ae heq,ae_restrict_mem measurableSet_ball] with z hz hm
    exact sub_eq_iff_eq_add.mp (hz hm)
  refine ⟨⟨w,hw,h⟩,?_⟩
  intro β hβ hβ'
  obtain ⟨K,hK⟩ := hh β hβ hβ'
  refine ⟨K,?_⟩
  intro x hx y hy
  rw [h hx,h hy]
  exact hK x (hs' hx) y (hs' hy)

theorem costaArticle_fold_continuous : Continuous σ := by
  have he : σ = fun z : ℂ => (z.re : ℂ) + (|z.im| : ℝ) * Complex.I := by
    funext z
    unfold costaArticle_fold
    split
    · rename_i h
      rw [abs_of_nonneg h,Complex.re_add_im]
    · rename_i h
      apply Complex.ext <;> simp [abs_of_neg (lt_of_not_ge h)]
  rw [he]
  fun_prop

theorem costaArticle_fold_maps (r : ℝ) : MapsTo σ (closedBall 0 r) (D r) := by
  intro z hz
  unfold costaArticle_fold
  split
  · exact ⟨hz,by assumption⟩
  · rename_i h
    exact ⟨by simpa [mem_closedBall] using hz,by simp [le_of_not_ge h]⟩

theorem CostaArticleConformalPatch.reading_continuous {s : ℝ} {q : CostaPhysicalHoleBoundary s}
    (P : CostaArticleConformalPatch s q) (f : C(CostaPhysicalHoleCarrier s,ℝ)) :
    ContinuousOn (costaArticle_patch_reading s f P.e) (D P.r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let e : D P.r → CostaPhysicalHoleCarrier s := fun z =>
    ⟨costaTorusProjection (P.e z), (P.side _ z.property.1).mpr z.property.2⟩
  have hc : Continuous e :=
    (isCoveringMap_costaTorusProjection.continuous.comp
      (continuousOn_iff_continuous_domRestrict.mp
        (P.e.continuousOn.mono (inter_subset_left.trans P.source) :
          ContinuousOn (⇑P.e) (D P.r)))).subtype_mk _
  exact (f.continuous.comp hc).congr (fun z =>
    (costaArticle_patch_reading_apply s f P.e z (e z).property).symm)

theorem costaArticle_robin_subunit_holder (H : HoffmanMeeks1985CostaEmbeddedness) :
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
          let j := fun z => ‖deriv (⇑P.e) z‖ ^ 2
          let k := fun t : ℝ => ‖deriv (⇑P.e) t‖ *
            costaArticlePhysicalHoleShiftedRobinExponential H s hs ha (p t)
          let F := costaArticle_patch_reading s f P.e
          let source := fun z => j (σ z) * F (σ z) - v z * (j (σ z) *
            costaCompactifiedPotential (costaTorusProjection (P.e (σ z))))
          let line := fun t : ℝ => 2 * k t * (s⁻¹ * v t - g (p t))
          ContinuousOn source (closedBall 0 (b/8)) ∧ ContinuousOn line (closedBall 0 (b/8)) ∧
          (∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 (b/8) →
            (∫ z in closedBall (0 : ℂ) (b/8), Δ ψ z * v z - source z * ψ z) =
              ∫ t in closedBall (0 : ℝ) (b/8), line t * ψ t) ∧
          (∃ w : ℂ → ℝ, ContDiff ℝ ∞ w ∧ EqOn v
            (w + costaArticle_robin_potential (b/8) source line) (ball 0 (b/16))) ∧
          ∀ β : ℝ≥0, 0 < β → β < 1 → ∃ C, HolderOnWith C β v (ball 0 (b/16)) := by
  obtain ⟨δ,hδ,h⟩ := costaArticle_robin_holder_with_trace H
  refine ⟨δ,hδ,?_⟩
  intro s hs hd ha hn q
  obtain ⟨P,a,hpos,hlt,p,hp,hval,he⟩ := h s hs hd ha hn q
  refine ⟨P,a,hpos,hlt,p,hp,hval,?_⟩
  intro α hl m hm hf f g U W Y hu u
  obtain ⟨b,hb,hba,hbs,v,hv,ht,hh,hw⟩ := he α hl m hm hf f g U hu
  refine ⟨b,hb,hba,hbs,v,hv,ht,?_⟩
  intro j k F source line
  obtain ⟨C,hC⟩ := hh (1/4) (by norm_num) (by norm_num)
  have hc : ContinuousOn v (closedBall 0 (b/8)) :=
    (hC.continuousOn (by norm_num)).mono (closedBall_subset_closedBall (by linarith))
  have hs' : MapsTo σ (closedBall 0 (b/8)) (D P.r) :=
    (costaArticle_fold_maps P.r).mono_left (closedBall_subset_closedBall (by linarith))
  have hj : ContinuousOn j (D P.r) := fun z hz =>
    ((P.analytic z hz.1).deriv.continuousAt.norm.pow 2).continuousWithinAt
  have hV : ContinuousOn (fun z => j z * costaCompactifiedPotential (costaTorusProjection (P.e z)))
      (D P.r) := hj.mul ((continuous_costaCompactifiedPotential.comp
        isCoveringMap_costaTorusProjection.continuous).comp_continuousOn
          (P.e.continuousOn.mono (inter_subset_left.trans P.source)))
  have hsrc : ContinuousOn source (closedBall 0 (b/8)) :=
    ((hj.mul (P.reading_continuous f)).comp costaArticle_fold_continuous.continuousOn hs').sub
      (hc.mul (hV.comp costaArticle_fold_continuous.continuousOn hs'))
  have hreal (r : ℝ) : MapsTo Complex.ofReal (closedBall 0 r) (closedBall 0 r) := by
    intro t ht'
    simpa [mem_closedBall] using ht'
  have hk : ContinuousOn k (closedBall 0 (b/8)) := by
    have hder : ContinuousOn (fun t : ℝ => ‖deriv (⇑P.e) t‖) (closedBall 0 (b/8)) := by
      intro t hx
      have hz := closedBall_subset_closedBall (show b/8 ≤ P.r by linarith) (hreal _ hx)
      exact ((P.analytic _ hz).deriv.continuousAt.comp
        Complex.continuous_ofReal.continuousAt).norm.continuousWithinAt
    exact hder.mul (((costaArticlePhysicalHoleShiftedRobinExponential H s hs ha).continuous.comp hp).continuousOn)
  have hline : ContinuousOn line (closedBall 0 (b/8)) :=
    (continuousOn_const.mul hk).mul ((continuousOn_const.mul
      (hc.comp Complex.continuous_ofReal.continuousOn (hreal _))).sub (g.continuous.comp hp).continuousOn)
  refine ⟨hsrc,hline,hw,?_⟩
  have hboot := costaArticle_continuous_robin_bootstrap (by linarith : 0 < b/8)
    (by linarith) hc hsrc hline hw
  rw [show b/8/2 = b/16 by ring] at hboot
  exact hboot

end SteklovLean.Costa
