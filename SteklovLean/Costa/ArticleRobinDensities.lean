module

public import SteklovLean.Costa.ArticleRobinPotential
public import SteklovLean.Costa.ArticleRobinReflection
public import SteklovLean.Costa.ArticleRobinWeyl

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000

local notation "D" => costaArticle_upperHalfDisk
local notation "σ" => costaArticle_fold
local notation "B" => CostaPhysicalHoleBoundary
local notation "X" => CostaPhysicalHoleCarrier
local notation "μ" => costaPhysicalHoleFlatAreaMeasure
local notation "R" => costaPhysicalHoleBoundaryRiemannianMeasure

lemma mul_on_compact {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [MeasurableSpace Z] [BorelSpace Z] {ν : Measure Z} {K : Set Z} (hk : IsCompact K)
    {u f : Z → ℝ} (hu : MemLp u 2 (ν.restrict K)) (hf : ContinuousOn f K) :
    MemLp (fun x => u x * f x) 2 (ν.restrict K) := by
  apply (memLp_two_iff_integrable_sq
    (hu.aestronglyMeasurable.mul (hf.aestronglyMeasurable hk.measurableSet))).mpr
  change Integrable (fun x => (u x * f x)^2) (ν.restrict K)
  simp only [mul_pow]
  exact IntegrableOn.mul_continuousOn hu.integrable_sq (hf.pow 2) hk

variable {s : ℝ} {q : B s} (P : CostaArticleConformalPatch s q)

theorem CostaArticleConformalPatch.reading_memLp (v : X s → ℝ) (hv : MemLp v 2 (μ s)) :
    MemLp (costaArticle_patch_reading s v P.e) 2 (volume.restrict (D P.r)) := by
  let : IsFiniteMeasure (μ s) := costaPhysicalHoleFlatAreaMeasure_isFinite s
  apply (memLp_two_iff_integrable_sq
    (P.reading_integrable v (hv.integrable (by norm_num))).aestronglyMeasurable).mpr
  apply (P.reading_integrable _ hv.integrable_sq).congr_fun _
    (costaArticle_upperHalfDisk_compact _).measurableSet
  intro z hz
  have h := (P.side z hz.1).mpr hz.2
  dsimp only
  rw [costaArticle_patch_reading_apply _ _ _ _ h,costaArticle_patch_reading_apply _ _ _ _ h]

theorem CostaArticleConformalPatch.volume_density_memLp (v : Lp ℝ 2 (μ s)) (f : C(X s,ℝ)) :
    let j := fun z => ‖deriv (⇑P.e) z‖ ^ 2
    let u := costaArticle_patch_reading s v P.e
    let F := costaArticle_patch_reading s f P.e
    MemLp (fun z => j (σ z) * F (σ z) - u (σ z) *
      (j (σ z) * costaCompactifiedPotential (costaTorusProjection (P.e (σ z)))))
      2 (volume.restrict (closedBall 0 P.r)) := by
  intro j u F
  let : IsFiniteMeasure (μ s) := costaPhysicalHoleFlatAreaMeasure_isFinite s
  have hj : ContinuousOn j (D P.r) := fun z hz =>
    ((P.analytic z hz.1).deriv.continuousAt.norm.pow 2).continuousWithinAt
  have hV : ContinuousOn (fun z => j z * costaCompactifiedPotential (costaTorusProjection (P.e z)))
      (D P.r) := hj.mul ((continuous_costaCompactifiedPotential.comp
        isCoveringMap_costaTorusProjection.continuous).comp_continuousOn
          (P.e.continuousOn.mono (inter_subset_left.trans P.source)))
  have hk := costaArticle_upperHalfDisk_compact P.r
  have hF : MemLp (fun z => j z * F z) 2 (volume.restrict (D P.r)) := by
    simpa only [mul_comm,F] using mul_on_compact hk (P.reading_memLp f (f.memLp _ ℝ)) hj
  have h := hF.sub (mul_on_compact hk (P.reading_memLp v (Lp.memLp v)) hV)
  let : IsFiniteMeasure (volume.restrict (D P.r)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  exact (memLp_two_iff_integrable_sq
    (costaArticle_fold_integrable (h.integrable (by norm_num))).aestronglyMeasurable).mpr
      (costaArticle_fold_integrable h.integrable_sq)

theorem CostaArticleConformalPatch.line_density_memLp
    (H : HoffmanMeeks1985CostaEmbeddedness) (hs : 0 < s) (ha : s < costaBoundaryAtlasRadius H)
    (a : ℝ) (ha' : 0 < a) (p : ℝ → B s)
    (hp : ∀ t, |t| ≤ a → (p t).val = costaTorusProjection (P.e t)) :
    ∃ b : ℝ, 0 < b ∧ b ≤ a ∧
      ∀ (Y : Lp ℝ 2 (R H s hs ha)) (g : C(B s,ℝ)),
      MemLp (fun t : ℝ => 2 * (‖deriv (⇑P.e) t‖ *
        costaArticlePhysicalHoleShiftedRobinExponential H s hs ha (p t)) *
        (s⁻¹ * Y (p t) - g (p t))) 2 (volume.restrict (closedBall 0 b)) := by
  obtain ⟨d,hd,hdr,p',_,hp',hm⟩ := P.length_map H hs ha
  obtain ⟨c,hc,_,hi⟩ := P.line_density_integrable H hs ha a ha' p hp
  let b := min (min d a) c
  let K := closedBall (0 : ℝ) b
  have hbd : b ≤ d := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨b,lt_min (lt_min hd ha') hc,(min_le_left _ _).trans (min_le_right _ _),?_⟩
  intro Y g
  apply (memLp_two_iff_integrable_sq
    ((hi Y g).mono_set (closedBall_subset_closedBall (min_le_right (min d a) c))).aestronglyMeasurable).mpr
  let : IsFiniteMeasure (R H s hs ha) := costaPhysicalHoleBoundaryRiemannianMeasure_isFinite H s hs ha
  let E := costaArticlePhysicalHoleShiftedRobinExponential H s hs ha
  have hY := ((Lp.memLp Y).const_mul s⁻¹).sub (g.memLp _ ℝ)
  have hv := mul_on_compact isCompact_univ (hY.mono_measure Measure.restrict_le_self)
    E.continuous.continuousOn
  rw [Measure.restrict_univ] at hv
  have h := (hm K (isCompact_closedBall _ _) (closedBall_subset_closedBall hbd)).2.integrable_comp_of_integrable
    (hv.const_mul 2).integrable_sq.integrableOn
  have hj : Measurable (fun t : ℝ => ENNReal.ofReal ‖deriv (⇑P.e) t‖) :=
    ((measurable_deriv (⇑P.e)).comp Complex.measurable_ofReal).norm.ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul' hj (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  have hcont : ContinuousOn (fun t : ℝ => ‖deriv (⇑P.e) t‖) K := by
    intro t ht
    have htr : (t : ℂ) ∈ closedBall 0 P.r := by
      simpa [mem_closedBall] using closedBall_subset_closedBall (hbd.trans hdr.le) ht
    exact ((P.analytic _ htr).deriv.continuousAt.comp Complex.continuous_ofReal.continuousAt).norm.continuousWithinAt
  apply (IntegrableOn.mul_continuousOn h hcont (isCompact_closedBall _ _)).congr_fun _
    isClosed_closedBall.measurableSet
  intro t ht
  have ht' : |t| ≤ min d a := by
    simpa [mem_closedBall] using closedBall_subset_closedBall (min_le_left (min d a) c) ht
  have he : p' t = p t := Subtype.ext ((hp' t (le_min_iff.mp ht').1).trans
    (hp t (le_min_iff.mp ht').2).symm)
  simp only [Function.comp_apply,Pi.sub_apply,he,ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul,E]
  ring

theorem costaArticle_robin_L2_decomposition (H : HoffmanMeeks1985CostaEmbeddedness) :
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
      let j := fun z => ‖deriv (⇑P.e) z‖ ^ 2
      let k := fun t : ℝ => ‖deriv (⇑P.e) t‖ * costaArticlePhysicalHoleShiftedRobinExponential H s hs ha (p t)
      let u := costaArticle_patch_reading s (W U) P.e
      let F := costaArticle_patch_reading s f P.e
      let source := fun z => j (σ z) * F (σ z) - u (σ z) *
        (j (σ z) * costaCompactifiedPotential (costaTorusProjection (P.e (σ z))))
      let line := fun t => 2 * k t * (s⁻¹ * Y (p t) - g (p t))
      ∃ b : ℝ, 0 < b ∧ b ≤ a ∧ b ≤ 1/16 ∧
        MemLp source 2 (volume.restrict (closedBall 0 b)) ∧ MemLp line 2 (volume.restrict (closedBall 0 b)) ∧
        ∃ w : ℂ → ℝ, ContDiff ℝ ∞ w ∧
          ∀ᵐ z : ℂ ∂volume, z ∈ ball 0 (b/2) →
            u (σ z) = w z + costaArticle_robin_potential b source line z := by
  obtain ⟨δ,hδ,h⟩ := costaArticle_reflected_weak_equation H
  refine ⟨δ,hδ,?_⟩
  intro s hs hd ha hn q
  obtain ⟨P,a,hpos,hlt,p,hp,hval,he⟩ := h s hs hd ha hn q
  refine ⟨P,a,hpos,hlt,p,hp,hval,?_⟩
  intro α hl m hm hf f g U W Y hu j k u F source line
  obtain ⟨d,hd',hda,hline⟩ := P.line_density_memLp H hs ha a hpos p hval
  let b := min d (1/16)
  have hb : 0 < b := lt_min hd' (by norm_num)
  have hba : b ≤ a := (min_le_left _ _).trans hda
  have hbr := hba.trans hlt.le
  have hi : MemLp line 2 (volume.restrict (closedBall 0 b)) :=
    (hline Y g).mono_measure (Measure.restrict_mono (closedBall_subset_closedBall (min_le_left _ _)) le_rfl)
  have hsrc : MemLp source 2 (volume.restrict (closedBall 0 P.r)) :=
    P.volume_density_memLp (W U) f
  let : IsFiniteMeasure (μ s) := costaPhysicalHoleFlatAreaMeasure_isFinite s
  have hv := P.reading_integrable (W U) ((Lp.memLp (W U)).integrable (by norm_num))
  let : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) P.r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  let : IsFiniteMeasure (volume.restrict (closedBall (0 : ℝ) b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  have hrem := costaArticle_robin_harmonic_remainder hbr hba (min_le_right _ _) (u ∘ σ) source line
    (costaArticle_fold_integrable hv) (hsrc.integrable (by norm_num)) (hi.integrable (by norm_num))
    (he α hl m hm hf f g U hu)
  obtain ⟨w,hw,heq⟩ := costaArticle_disk_weyl _ b hb hrem.1 hrem.2
  refine ⟨b,hb,hba,min_le_right _ _,hsrc.mono_measure
    (Measure.restrict_mono (closedBall_subset_closedBall hbr) le_rfl),hi,w,hw,?_⟩
  filter_upwards [heq] with z hz
  exact fun h => sub_eq_iff_eq_add.mp (hz h)

lemma log_ratio_bound {x y d β : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 ≤ d)
    (h : x ≤ y + d) (hb : 0 < β) (hb' : β ≤ 1) :
    Real.log x - Real.log y ≤ β⁻¹ * d ^ β * y ^ (-β) := by
  have he := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (div_pos hx hy) β)
  rw [Real.log_rpow (div_pos hx hy),Real.log_div hx.ne' hy.ne'] at he
  have hl : x / y ≤ 1 + d / y := by
    rw [← div_self hy.ne',← add_div]
    exact div_le_div_of_nonneg_right h hy.le
  have hr := (Real.rpow_le_rpow (div_pos hx hy).le hl hb.le).trans
    (Real.rpow_add_le_add_rpow zero_le_one (div_nonneg hd hy.le) hb.le hb')
  rw [Real.one_rpow,Real.div_rpow hd hy.le] at hr
  rw [Real.rpow_neg hy.le,mul_assoc,← div_eq_mul_inv]
  apply (le_inv_mul_iff₀ hb).mpr
  linarith

theorem costaArticle_log_difference_bound (x y z : ℂ) (hx : x ≠ z) (hy : y ≠ z)
    (β : ℝ) (hb : 0 < β) (hb' : β ≤ 1) :
    |Real.log ‖x-z‖ - Real.log ‖y-z‖| ≤
      β⁻¹ * dist x y ^ β * (‖x-z‖ ^ (-β) + ‖y-z‖ ^ (-β)) := by
  have h1 := log_ratio_bound (norm_sub_pos_iff.mpr hx) (norm_sub_pos_iff.mpr hy)
    (dist_nonneg (x := x) (y := y)) (by
      rw [← dist_eq_norm,← dist_eq_norm,add_comm]; exact dist_triangle _ _ _) hb hb'
  have h2 := log_ratio_bound (norm_sub_pos_iff.mpr hy) (norm_sub_pos_iff.mpr hx)
    (dist_nonneg (x := x) (y := y)) (by
      rw [← dist_eq_norm,← dist_eq_norm,dist_comm x y,add_comm]; exact dist_triangle _ _ _) hb hb'
  rw [abs_sub_le_iff,mul_add]
  exact ⟨h1.trans (le_add_of_nonneg_left (by positivity)),
    h2.trans (le_add_of_nonneg_right (by positivity))⟩

local notation "G" => costaPlaneLocalizedLogPotential

theorem costaArticle_log_small {x z : ℂ} (hx : ‖x‖ ≤ 1/16) (hz : ‖z‖ ≤ 1/16) :
    G (x-z) = (2 * Real.pi)⁻¹ * Real.log ‖x-z‖ := by
  unfold costaPlaneLocalizedLogPotential
  rw [costaPlaneLogCutoff.one_of_mem_closedBall,one_mul,costaPlaneLogPotential_eq_log_norm]
  rw [mem_closedBall,dist_zero_right]
  change ‖x-z‖ ≤ 1/8
  linarith [norm_sub_le x z]

theorem costaArticle_layer_modulus {Z : Type} [MeasurableSpace Z] {ν : Measure Z}
    {p : Z → ℂ} (hp : Measurable p) (hz : ∀ᵐ t ∂ν, ‖p t‖ ≤ 1/16)
    (hn : ∀ x : ℂ, ∀ᵐ t ∂ν, x ≠ p t) {g : Z → ℝ} (hg : MemLp g 2 ν)
    (β : ℝ) (hb : 0 < β) (hb' : β ≤ 1) (C : ℝ)
    (hC : ∀ x : ℂ, ‖x‖ ≤ 1/16 →
      Integrable (fun t => (‖x - p t‖ ^ (-β))^2) ν ∧
      (∫ t, (‖x - p t‖ ^ (-β))^2 ∂ν) ≤ C)
    (x y : ℂ) (hx : ‖x‖ ≤ 1/16) (hy : ‖y‖ ≤ 1/16) :
    |costaArticle_log_layer ν p g x - costaArticle_log_layer ν p g y| ≤
      (2 * Real.pi)⁻¹ * β⁻¹ * ((∫ t, g t ^ 2 ∂ν) + C) * dist x y ^ β := by
  let w := fun x t => ‖x - p t‖ ^ (-β)
  have hw (x : ℂ) (hx : ‖x‖ ≤ 1/16) : MemLp (w x) 2 ν :=
    (memLp_two_iff_integrable_sq
      (((measurable_const.sub hp).norm.pow_const (-β)).aestronglyMeasurable)).mpr (hC x hx).1
  have hi (x : ℂ) (hx : ‖x‖ ≤ 1/16) : Integrable (fun t => g t * G (x - p t)) ν := by
    have hm : Measurable G := by
      unfold costaPlaneLocalizedLogPotential costaPlaneLogPotential
      exact costaPlaneLogCutoff.continuous.measurable.mul
        (measurable_const.mul (Real.measurable_log.comp (measurable_id.norm.pow_const 2)))
    apply (((hg.norm.integrable_mul (hw x hx)).const_mul ((2 * Real.pi)⁻¹ * β⁻¹))).mono'
      (hg.aestronglyMeasurable.mul (hm.comp (measurable_const.sub hp)).aestronglyMeasurable)
    filter_upwards [hz,hn x] with t ht hne
    simp only [Pi.mul_apply,Function.comp_apply,Pi.sub_apply]
    rw [costaArticle_log_small hx ht,norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
    have hl : ‖x-p t‖ ≤ 1 := by linarith [norm_sub_le x (p t)]
    rw [abs_of_nonpos (Real.log_nonpos (norm_nonneg _) hl)]
    have h := Real.log_le_rpow_div (inv_nonneg.mpr (norm_nonneg (x-p t))) hb
    rw [Real.log_inv,Real.inv_rpow (norm_nonneg _),← Real.rpow_neg (norm_nonneg _)] at h
    unfold w
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ (2 * Real.pi)⁻¹)) (abs_nonneg (g t))).trans_eq (by ring)
  let c := (2 * Real.pi)⁻¹ * β⁻¹ * dist x y ^ β
  have hc : 0 ≤ c := by unfold c; positivity
  unfold costaArticle_log_layer
  rw [← integral_sub (hi x hx) (hi y hy),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h1 := hg.integrable_sq
  have h2 := (hC x hx).1
  have h3 := (hC y hy).1
  have hm := (h1.add ((h2.add h3).div_const 2)).const_mul c
  refine (integral_mono_ae ((hi x hx).sub (hi y hy)).norm hm ?_).trans ?_
  · filter_upwards [hz,hn x,hn y] with t ht hxt hyt
    simp only [Pi.sub_apply,Pi.add_apply,costaArticle_log_small hx ht,costaArticle_log_small hy ht,← mul_sub,Real.norm_eq_abs,abs_mul,
      abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
    have hd := costaArticle_log_difference_bound x y (p t) hxt hyt β hb hb'
    have hu : |g t| * (w x t + w y t) ≤ (g t)^2 + ((w x t)^2 + (w y t)^2)/2 := by
      nlinarith [sq_nonneg (|g t| - w x t),sq_nonneg (|g t| - w y t),sq_abs (g t)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
      (by positivity : 0 ≤ (2 * Real.pi)⁻¹)) (abs_nonneg (g t))).trans ?_
    exact le_trans (le_of_eq (show _ = c * (|g t| * (w x t + w y t)) by unfold c w; ring))
      (mul_le_mul_of_nonneg_left hu hc)
  · have h23 : Integrable (fun t => ((w x t)^2 + (w y t)^2)/2) ν := (h2.add h3).div_const 2
    simp only [Pi.add_apply]
    change (∫ t, c * (g t ^ 2 + ((w x t)^2 + (w y t)^2)/2) ∂ν) ≤ _
    rw [integral_const_mul,integral_add h1 h23,integral_div]
    unfold w
    rw [integral_add h2 h3]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc) (le_of_eq (show c * ((∫ t, g t ^ 2 ∂ν) + C) = _ by unfold c; ring))
    linarith [(hC x hx).2,(hC y hy).2]

theorem costaArticle_inverse_weight {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure] (hd : 1 ≤ Module.finrank ℝ E)
    {β b : ℝ} (hb : b ≤ 1/16) (hβ : 2*β < Module.finrank ℝ E) :
    ∃ C : ℝ, ∀ x : E, ‖x‖ ≤ 1/16 →
      IntegrableOn (fun t => (‖x-t‖ ^ (-β))^2) (closedBall 0 b) ν ∧
      (∫ t in closedBall 0 b, (‖x-t‖ ^ (-β))^2 ∂ν) ≤ C := by
  let f := fun t : E => (‖t‖ ^ (-β))^2
  have hi : IntegrableOn f (ball 0 1) ν := by
    apply integrableOn_ball_of_norm_le_rpow hd (C := 1) hβ
    · filter_upwards with t
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f t from sq_nonneg _),one_mul]
      unfold f
      rw [← Real.rpow_mul_natCast (norm_nonneg _)]
      norm_num
      exact le_of_eq (by congr 1; ring)
    · exact ((measurable_id.norm.pow_const (-β)).pow_const (2:ℕ)).aestronglyMeasurable
  let F := (ball (0 : E) 1).indicator f
  have hF : Integrable F ν := hi.integrable_indicator measurableSet_ball
  refine ⟨∫ t, F t ∂ν,?_⟩
  intro x hx
  have he : EqOn (fun t => F (x-t)) (fun t => f (x-t)) (closedBall 0 b) := by
    intro t ht
    have ht' : ‖t‖ ≤ b := by simpa [mem_closedBall] using ht
    exact indicator_of_mem (show x-t ∈ ball 0 1 by
      rw [mem_ball,dist_zero_right]; linarith [norm_sub_le x t]) _
  refine ⟨(hF.comp_sub_left x).integrableOn.congr_fun he isClosed_closedBall.measurableSet,?_⟩
  rw [← integral_sub_left_eq_self F ν x,← setIntegral_congr_fun isClosed_closedBall.measurableSet he]
  apply setIntegral_le_integral (hF.comp_sub_left x)
  exact ae_of_all _ fun t => indicator_nonneg (fun y _ => sq_nonneg _) _

lemma diameter_ne (b : ℝ) (x : ℂ) :
    ∀ᵐ t ∂volume.restrict (closedBall (0 : ℝ) b), x.re ≠ t := by
  apply ae_restrict_of_ae
  simp [ae_iff]

theorem costaArticle_diameter_weight {β b : ℝ} (hb : b ≤ 1/16) (hβ : 0 < β) (hβ' : 2*β < 1) :
    ∃ C : ℝ, ∀ x : ℂ, ‖x‖ ≤ 1/16 →
      IntegrableOn (fun t : ℝ => (‖x-(t:ℂ)‖ ^ (-β))^2) (closedBall 0 b) ∧
      (∫ t : ℝ in closedBall 0 b, (‖x-(t:ℂ)‖ ^ (-β))^2) ≤ C := by
  obtain ⟨C,hC⟩ := costaArticle_inverse_weight (β := β) (volume : Measure ℝ) (by simp) hb (by simpa using hβ')
  refine ⟨C,?_⟩
  intro x hx
  obtain ⟨hi,hl⟩ := hC x.re (by simpa using (Complex.abs_re_le_norm x).trans hx)
  have hle : ∀ᵐ t : ℝ ∂volume.restrict (closedBall (0 : ℝ) b),
      (‖x-(t:ℂ)‖ ^ (-β))^2 ≤ (‖x.re-t‖ ^ (-β))^2 := by
    filter_upwards [diameter_ne b x] with t ht
    apply pow_le_pow_left₀ (by positivity) _ 2
    apply Real.rpow_le_rpow_of_nonpos (norm_sub_pos_iff.mpr ht) _ (neg_nonpos.mpr hβ.le)
    simpa using Complex.abs_re_le_norm (x-(t:ℂ))
  have hh : IntegrableOn (fun t : ℝ => (‖x-(t:ℂ)‖ ^ (-β))^2) (closedBall 0 b) := by
    refine Integrable.mono' hi ((((measurable_const.sub Complex.measurable_ofReal).norm.pow_const
      (-β)).pow_const (2:ℕ)).aestronglyMeasurable) ?_
    filter_upwards [hle] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (‖x-(t:ℂ)‖ ^ (-β)))]
    exact ht
  exact ⟨hh,(integral_mono_ae hh hi hle).trans hl⟩

theorem costaArticle_robin_potential_holder {b β : ℝ} (hb : b ≤ 1/16)
    (hβ : 0 < β) (hβ' : β < 1/2) {F : ℂ → ℝ} {g : ℝ → ℝ}
    (hf : MemLp F 2 (volume.restrict (closedBall 0 b)))
    (hg : MemLp g 2 (volume.restrict (closedBall 0 b))) :
    ∃ C : ℝ, ∀ x y : ℂ, ‖x‖ ≤ 1/16 → ‖y‖ ≤ 1/16 →
      |costaArticle_robin_potential b F g x - costaArticle_robin_potential b F g y| ≤
        C * dist x y ^ β := by
  obtain ⟨A,hA⟩ := costaArticle_inverse_weight (β := β) (volume : Measure ℂ) (by simp) hb
    (by simp; linarith)
  obtain ⟨L,hL⟩ := costaArticle_diameter_weight hb hβ (by linarith)
  have hv := costaArticle_layer_modulus measurable_id (by
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with t ht
    exact le_trans (by simpa [mem_closedBall] using ht : ‖t‖ ≤ b) hb)
    (by intro x; apply ae_restrict_of_ae; simp [ae_iff]) hf β hβ (by linarith) A hA
  have hd := costaArticle_layer_modulus Complex.measurable_ofReal (by
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with t ht
    exact le_trans (by simpa [mem_closedBall] using ht : ‖(t:ℂ)‖ ≤ b) hb)
    (by intro x; filter_upwards [diameter_ne b x] with t ht; exact fun h => ht (congrArg Complex.re h))
    hg β hβ (by linarith) L hL
  refine ⟨(2 * Real.pi)⁻¹ * β⁻¹ * ((∫ t in closedBall 0 b, F t ^ 2) + A) +
    (2 * Real.pi)⁻¹ * β⁻¹ * ((∫ t in closedBall 0 b, g t ^ 2) + L),?_⟩
  intro x y hx hy
  unfold costaArticle_robin_potential
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hv x y hx hy) (hd x y hx hy))

theorem costaArticle_robin_holder_representative (H : HoffmanMeeks1985CostaEmbeddedness) :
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
      (∀ v, inner ℝ U v - (costaCompactifiedPotentialSup + 1) * inner ℝ (W U) (W v) =
        (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α (-f) g).fromCompletion v) →
      let u := costaArticle_patch_reading s (W U) P.e
      ∃ b : ℝ, 0 < b ∧ b ≤ a ∧ b ≤ 1/16 ∧
        ∃ v : ℂ → ℝ, (∀ᵐ z : ℂ ∂volume, z ∈ ball 0 (b/2) → u (σ z) = v z) ∧
          ∀ β : ℝ≥0, 0 < β → β < 1/2 → ∃ C, HolderOnWith C β v (closedBall 0 (1/16)) := by
  obtain ⟨δ,hδ,h⟩ := costaArticle_robin_L2_decomposition H
  refine ⟨δ,hδ,?_⟩
  intro s hs hd ha hn q
  obtain ⟨P,a,hpos,hlt,p,hp,hval,he⟩ := h s hs hd ha hn q
  refine ⟨P,a,hpos,hlt,p,hp,hval,?_⟩
  intro α hl m hm hf f g U W hu u
  obtain ⟨b,hb,hba,hbs,hF,hg,w,hw,heq⟩ := he α hl m hm hf f g U hu
  refine ⟨b,hb,hba,hbs,_,heq,?_⟩
  intro β hβ hβ'
  have hlt' : (β : ℝ) < 1/2 := by exact_mod_cast hβ'
  obtain ⟨A,hA⟩ := costaArticle_robin_potential_holder hbs (by exact_mod_cast hβ) hlt' hF hg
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
  rw [edist_dist,edist_dist,Real.dist_eq,add_sub_add_comm]
  have h := ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans hh)
  rw [← NNReal.coe_add] at h
  simpa only [ENNReal.ofReal_mul (K + A.toNNReal).coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist x y) β.coe_nonneg] using h

end SteklovLean.Costa
