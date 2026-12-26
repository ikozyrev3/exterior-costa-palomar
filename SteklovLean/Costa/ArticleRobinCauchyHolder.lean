module

public import SteklovLean.Costa.ArticleRobinLayerJet

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Metric Filter InnerProductSpace Laplacian
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000

open Complex (I)

local notation "D" => costaArticle_upperHalfDisk
local notation "A" => costaArticle_cauchy_extension

local notation "K" => costaArticle_cauchy_constant

def profile (a t : ℝ) := |t| ^ (a-1) / (1 + |t|)

lemma profile_integrable {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    Integrable (profile a) := by
  let f := fun y : ℝ => y ^ (a-1) / (1+y)
  change Integrable (fun t : ℝ => f ‖t‖)
  rw [integrable_fun_norm_addHaar (volume : Measure ℝ)]
  simp only [Module.finrank_self,Nat.sub_self,pow_zero,one_smul]
  have hm : Measurable f := (measurable_id.pow_const _).div (measurable_const.add measurable_id)
  have h₁ : IntegrableOn f (Ioc 0 1) := by
    apply Integrable.mono' ((intervalIntegral.intervalIntegrable_rpow'
      (a := 0) (b := 1) (by linarith : -1 < a-1)).1) hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h := ht.1
    unfold f
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by linarith)
  have h₂ : IntegrableOn f (Ioi 1) := by
    apply Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by linarith : a-2 < -1) zero_lt_one)
      hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h : 0 < t := zero_lt_one.trans ht
    unfold f
    rw [Real.norm_of_nonneg (by positivity),show a-2 = a-1-1 by ring,Real.rpow_sub_one h.ne' (a-1)]
    exact div_le_div_of_nonneg_left (by positivity) h (by linarith)
  exact (h₁.union h₂).mono_set (by intro t ht; exact (le_or_gt t 1).imp (fun h => ⟨ht,h⟩) id)

def major (a d x t : ℝ) := d ^ (a-1) * profile a (d⁻¹ • (x-t))

lemma major_eq {d : ℝ} (hd : 0 < d) (a x t : ℝ) :
    major a d x t = |x-t| ^ (a-1) * d / (d + |x-t|) := by
  unfold major profile
  rw [smul_eq_mul,abs_mul,abs_inv,abs_of_pos hd,Real.mul_rpow (by positivity) (by positivity),
    Real.inv_rpow hd.le]
  have h : 0 < d ^ (a-1) := by positivity
  field_simp

lemma major_int {a d : ℝ} (ha : 0 < a) (ha' : a < 1) (hd : 0 < d) (x : ℝ) :
    Integrable (major a d x) ∧ (∫ t, major a d x t) = (∫ t, profile a t) * d ^ a := by
  refine ⟨(((profile_integrable ha ha').comp_smul (inv_ne_zero hd.ne')).comp_sub_left x).const_mul _,?_⟩
  unfold major
  rw [integral_const_mul,integral_sub_left_eq_self (fun t : ℝ => profile a (d⁻¹ • t)) volume x,
    Measure.integral_comp_inv_smul,Module.finrank_self,pow_one,abs_of_pos hd,smul_eq_mul,
    Real.rpow_sub_one hd.ne']
  field_simp

variable {g : ℝ → ℝ} {C α : ℝ≥0} {b d : ℝ} {z w : ℂ}

lemma kernel_bound (hg : HolderOnWith C α g (closedBall 0 b))
    (hz : |z.re| ≤ b) (hd : 0 < d) (hw : d ≤ w.im) (hdist : dist z w ≤ 2*d)
    {t : ℝ} (ht : t ∈ closedBall (0 : ℝ) b) (ht' : z.re ≠ t) :
    ‖((g t - g z.re : ℝ) : ℂ) * ((z-t)⁻¹ - (w-t)⁻¹)‖ ≤
      8 * (C : ℝ) * major α d z.re t := by
  have hx : 0 < |z.re-t| := abs_pos.mpr (sub_ne_zero.mpr ht')
  have hl : |z.re-t| ≤ ‖z-t‖ := by simpa using Complex.abs_re_le_norm (z-t)
  have hm : d ≤ ‖w-t‖ := hw.trans (by simpa [abs_of_pos (hd.trans_le hw)] using Complex.abs_im_le_norm (w-t))
  have hu : d + |z.re-t| ≤ 4 * ‖w-t‖ := by
    rw [dist_eq_norm] at hdist
    linarith [norm_sub_le_norm_sub_add_norm_sub z w (t : ℂ)]
  have hz' := hx.trans_le hl
  have hw' := hd.trans_le hm
  have hgt := hg.dist_le ht (show z.re ∈ closedBall (0 : ℝ) b by simpa [mem_closedBall] using hz)
  rw [Real.dist_eq,dist_comm,Real.dist_eq] at hgt
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    inv_sub_inv (norm_pos_iff.mp hz') (norm_pos_iff.mp hw'),norm_div,norm_mul,
    sub_sub_sub_cancel_right,← dist_eq_norm,dist_comm,major_eq hd,Real.rpow_sub_one hx.ne']
  calc
    _ ≤ ((C : ℝ) * |z.re-t| ^ (α : ℝ)) * (2*d / (|z.re-t| * ((d+|z.re-t|)/4))) := by
      gcongr
      linarith
    _ = _ := by field_simp; ring

lemma compare_above (hg : HolderOnWith C α g (closedBall 0 b))
    (ha : 0 < α) (ha' : α < 1) (hb : 0 < b) (hz : |z.re| < b)
    (hd : 0 < d) (hw : d ≤ w.im) (hdist : dist z w ≤ 2*d) :
    ‖A b g z - A b g w - (g z.re : ℂ) * (K b z - K b w)‖ ≤
      8 * (C : ℝ) * (∫ t, profile α t) * d ^ (α : ℝ) := by
  let S := closedBall (0 : ℝ) b
  let F := fun t : ℝ => ((g t - g z.re : ℝ) : ℂ) * ((z-t)⁻¹ - (w-t)⁻¹)
  let H := fun t : ℝ => ((g t - g z.re : ℝ) : ℂ) * (w-t)⁻¹
  have hc := hg.continuousOn ha
  have hv := hd.trans_le hw
  have hn (t : ℝ) : w - t ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he,Complex.ofReal_im] at hv
    exact lt_irrefl _ hv
  have hk : Continuous (fun t : ℝ => (w - t)⁻¹) :=
    (continuous_const.sub Complex.continuous_ofReal).inv₀ hn
  have hj := Complex.continuous_ofReal.comp_continuousOn (hc.sub (continuousOn_const (c := g z.re)))
  have hi : IntegrableOn H S := (hj.mul hk.continuousOn).integrableOn_compact (isCompact_closedBall _ _)
  have hm := major_int (show 0 < (α : ℝ) by exact_mod_cast ha)
    (show (α : ℝ) < 1 by exact_mod_cast ha') hd z.re
  have hbd : ∀ᵐ t ∂volume.restrict S, ‖F t‖ ≤ 8 * (C : ℝ) * major α d z.re t := by
    have hne : ∀ᵐ t : ℝ ∂volume, z.re ≠ t := by simp [ae_iff]
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet,
      ae_restrict_of_ae hne] with t ht ht'
    exact kernel_bound hg hz.le hd hw hdist ht ht'
  have hM := hm.1.const_mul (8 * (C : ℝ))
  have hF : IntegrableOn F S := by
    have hmeas : Measurable (fun t : ℝ => (z-t)⁻¹ - (w-t)⁻¹) :=
      (measurable_const.sub Complex.measurable_ofReal).inv.sub hk.measurable
    exact Integrable.mono' hM.integrableOn ((hj.aestronglyMeasurable
      isClosed_closedBall.measurableSet).mul hmeas.aestronglyMeasurable) hbd
  have he : A b g w = (g z.re : ℂ) * K b w + ∫ t in S, H t := by
    rw [costaArticle_cauchy_extension_eq hb hv hc,← costaArticle_cauchy_constant_eq hb hv,
      ← integral_const_mul,← integral_add ((hk.continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).const_mul _) hi]
    apply integral_congr_ae
    filter_upwards with t
    unfold H
    push_cast
    ring
  have he' : A b g z = (g z.re : ℂ) * K b z + ((∫ t in S, F t) + ∫ t in S, H t) := by
    rw [← integral_add hF hi]
    unfold costaArticle_cauchy_extension
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    unfold F H
    ring
  rw [he',he,mul_sub,show ∀ a b c d : ℂ, a + (b+c) - (d+c) - (a-d) = b by intros; ring]
  refine (norm_integral_le_of_norm_le hM.integrableOn hbd).trans
    ((setIntegral_le_integral hM ?_).trans_eq ?_)
  · filter_upwards with t
    rw [major_eq hd]
    positivity
  · rw [integral_const_mul,hm.2]; ring

variable {r : ℝ}

lemma strip_lipschitz {f : ℂ → ℂ} (hf : ∀ z : ℂ, |z.re| < b → AnalyticAt ℂ f z)
    (hr : r < b) :
    ∃ M : ℝ≥0, LipschitzOnWith M f
      (closedBall (0 : ℂ) (3*r) ∩ {z : ℂ | |z.re| ≤ r}) := by
  have hs : Convex ℝ {z : ℂ | |z.re| ≤ r} := by
    simp only [abs_le, ofPred_and]
    exact (convex_halfSpace_ge Complex.reCLM.isLinear _).inter
      (convex_halfSpace_le Complex.reCLM.isLinear _)
  have hc : ContDiffOn ℝ 1 f (closedBall (0 : ℂ) (3*r) ∩ {z : ℂ | |z.re| ≤ r}) :=
    fun z hz => ((hf z (lt_of_le_of_lt hz.2 hr)).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  exact hc.exists_lipschitzOnWith one_ne_zero ((convex_closedBall _ _).inter hs)
    ((isCompact_closedBall _ _).inter_right (isClosed_le Complex.continuous_re.abs continuous_const))

private lemma to_holder {E : Type} [NormedAddCommGroup E] {f : ℂ → E} {S : Set ℂ}
    {M : ℝ} (h : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ M * dist x y ^ (α : ℝ)) :
    ∃ K' : ℝ≥0, HolderOnWith K' α f S := by
  refine ⟨M.toNNReal,?_⟩
  intro x hx y hy
  have h' := (h x hx y hy).trans (mul_le_mul_of_nonneg_right
    (Real.le_coe_toNNReal M) (Real.rpow_nonneg dist_nonneg _))
  rw [edist_dist,edist_dist,dist_eq_norm (f x)]
  simpa only [ENNReal.ofReal_mul M.toNNReal.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist x y) α.coe_nonneg]
    using ENNReal.ofReal_le_ofReal h'

lemma small_dist (hr : r ≤ 1/16) (hz : z ∈ D r) (hw : w ∈ D r)
    (ha' : α < 1) : dist z w ≤ dist z w ^ (α : ℝ) := by
  by_cases h : z = w
  · subst w; rw [dist_self]; positivity
  have hd : dist z w ≤ 1 := by
    have hx := mem_closedBall.mp hz.1
    have hy := mem_closedBall.mp hw.1
    linarith [dist_triangle_right z w 0]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr h) hd
    (show (α : ℝ) ≤ 1 by exact_mod_cast ha'.le)

theorem costaArticle_cauchy_holder (hg : HolderOnWith C α g (closedBall 0 b))
    (ha : 0 < α) (ha' : α < 1) (hb : 0 < b) (hr : r < b) (hr' : r ≤ 1/16) :
    ∃ M : ℝ≥0, HolderOnWith M α (A b g) (D r) := by
  obtain ⟨M,hM⟩ := strip_lipschitz (fun _ h => costaArticle_cauchy_constant_analytic h) hr
  obtain ⟨N,hN⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn (hg.continuousOn ha)
  let B := 8 * (C : ℝ) * (∫ t, profile α t) + |N| * M * 2
  apply to_holder (M := B+B)
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow (show (α : ℝ) ≠ 0 by exact_mod_cast ha.ne')]
  let d := dist x y
  have hd : 0 < d := dist_pos.mpr hxy
  have hn (v : ℂ) (hv : v ∈ D r) : ‖v‖ ≤ r := by simpa [mem_closedBall] using hv.1
  have hxr := hn x hx
  have hyr := hn y hy
  have hdr : d ≤ 2*r := by unfold d; rw [dist_eq_norm]; linarith [norm_sub_le x y]
  let w := x + (d : ℂ) * I
  have hw : d ≤ w.im := by simpa [w] using (show 0 ≤ x.im from hx.2)
  have hxw : dist x w = d := by simp [dist_eq_norm,w,abs_of_pos hd]
  have hwr : ‖w‖ ≤ 3*r := by
    have he : ‖(d : ℂ) * I‖ = d := by simp [abs_of_pos hd]
    unfold w
    linarith [norm_add_le x ((d : ℂ) * I)]
  have hwr' : |w.re| ≤ r := by simpa [w] using (Complex.abs_re_le_norm x).trans hxr
  have haux (v : ℂ) (hv : v ∈ D r) (hdv : dist v w ≤ 2*d) :
      ‖A b g v - A b g w‖ ≤ B * d ^ (α : ℝ) := by
    have hvr := hn v hv
    have hvr' := (Complex.abs_re_le_norm v).trans hvr
    have hc := compare_above hg ha ha' hb (hvr'.trans_lt hr) hd hw hdv
    have hl := hM.dist_le_mul v ⟨by rw [mem_closedBall,dist_zero_right]; linarith,hvr'⟩
      w ⟨by rw [mem_closedBall,dist_zero_right]; exact hwr,hwr'⟩
    rw [dist_eq_norm (K b v)] at hl
    have hbound : ‖(g v.re : ℂ)‖ ≤ |N| := by
      rw [Complex.norm_real]
      exact (hN _ (by simpa [mem_closedBall] using (hvr'.trans hr.le))).trans (le_abs_self _)
    have hterm : ‖(g v.re : ℂ) * (K b v - K b w)‖ ≤ |N| * M * 2 * d ^ (α : ℝ) := by
      rw [norm_mul]
      refine (mul_le_mul hbound (hl.trans (mul_le_mul_of_nonneg_left hdv M.coe_nonneg))
        (norm_nonneg _) (abs_nonneg _)).trans ?_
      rw [show |N| * (M * (2*d)) = |N| * M * 2 * d by ring]
      exact mul_le_mul_of_nonneg_left (small_dist hr' hx hy ha') (by positivity)
    unfold B
    rw [add_mul]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add hc hterm)
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A b g w) _).trans
    (add_le_add (haux x hx (by linarith)) ?_)
  rw [norm_sub_rev]
  apply haux y hy
  have ht := dist_triangle y x w
  rw [dist_comm y x,hxw] at ht
  exact ht.trans_eq (by unfold d; ring)

lemma transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℂ} {f : ℂ → ℂ} (T : ℂ →L[ℝ] E) (hf : HolderOnWith C α f S) :
    ∃ M : ℝ≥0, HolderOnWith M α (T ∘ f) S := by
  have h := (T.lipschitzWith.holderWith.holderOnWith univ).comp hf (mapsTo_univ _ _)
  rw [one_mul] at h
  exact ⟨_,h⟩

theorem costaArticle_diameter_gradient_holder (hg : HolderOnWith C α g (closedBall 0 b))
    (ha : 0 < α) (ha' : α < 1) (hb : 0 < b) (hr : r < b) (hr' : r ≤ 1/16) :
    ∃ M : ℝ≥0, HolderOnWith M α (costaArticle_diameter_gradient b g) (D r) := by
  obtain ⟨M,hM⟩ := costaArticle_cauchy_holder hg ha ha' hb hr hr'
  rw [costaArticle_gradient_map_eq]
  exact transfer _ hM

theorem costaArticle_diameter_hessian_holder (f : ℝ → ℝ)
    (hg : HolderOnWith C α g (closedBall 0 b))
    (ha : 0 < α) (ha' : α < 1) (hb : 0 < b) (hr : r < b) (hr' : r ≤ 1/16) :
    ∃ M : ℝ≥0, HolderOnWith M α (costaArticle_diameter_hessian b f g) (D r) := by
  let E := fun z : ℂ => (f b : ℂ) * (z-b)⁻¹ - (f (-b) : ℂ) * (z+b)⁻¹
  have he (z : ℂ) (hz : |z.re| < b) : AnalyticAt ℂ E z := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hz
    have hp : z - (b : ℂ) ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h,Complex.ofReal_re] at h₂
      exact lt_irrefl _ h₂
    have hm : z + (b : ℂ) ≠ 0 := by
      intro h
      rw [eq_neg_of_add_eq_zero_left h,Complex.neg_re,Complex.ofReal_re] at h₁
      exact lt_irrefl _ h₁
    exact (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv hp)).sub
      (analyticAt_const.mul ((analyticAt_id.add analyticAt_const).inv hm))
  obtain ⟨N,hN⟩ := strip_lipschitz he hr
  obtain ⟨M,hM⟩ := costaArticle_cauchy_holder hg ha ha' hb hr hr'
  have hjet : ∃ P : ℝ≥0, HolderOnWith P α (costaArticle_cauchy_jet b f g) (D r) := by
    apply to_holder (M := (M : ℝ) + N)
    intro x hx y hy
    have hmem (z : ℂ) (hz : z ∈ D r) :
        z ∈ closedBall (0 : ℂ) (3*r) ∩ {z : ℂ | |z.re| ≤ r} := by
      have hz' : ‖z‖ ≤ r := by simpa [mem_closedBall] using hz.1
      exact ⟨by rw [mem_closedBall,dist_zero_right]; linarith [norm_nonneg z],
        (Complex.abs_re_le_norm z).trans hz'⟩
    change ‖(A b g x - E x) - (A b g y - E y)‖ ≤ _
    rw [sub_sub_sub_comm,add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [← dist_eq_norm]
      exact hM.dist_le hx hy
    · rw [← dist_eq_norm]
      exact (hN.dist_le_mul _ (hmem x hx) _ (hmem y hy)).trans
        (mul_le_mul_of_nonneg_left (small_dist hr' hx hy ha') N.coe_nonneg)
  obtain ⟨P,hP⟩ := hjet
  apply to_holder (M := ‖costaArticle_gradient_map‖ * P)
  intro x hx y hy
  rw [mul_assoc]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let j := costaArticle_cauchy_jet b f g
  change ‖costaArticle_gradient_map (v * j x) - costaArticle_gradient_map (v * j y)‖ ≤ _
  rw [← map_sub,← mul_sub]
  refine (costaArticle_gradient_map.le_opNorm _).trans ?_
  rw [norm_mul,mul_comm ‖v‖,← mul_assoc]
  have hj : ‖j x - j y‖ ≤ P * dist x y ^ (α : ℝ) := by
    rw [← dist_eq_norm]; exact hP.dist_le hx hy
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (norm_nonneg _)) (norm_nonneg _)

theorem costaArticle_diameter_C2_holder {h : ℝ → ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/16) (hr : r < b)
    (hd : ∀ t ∈ closedBall (0 : ℝ) b, HasDerivAt g (h t) t)
    (hh : HolderOnWith C α h (closedBall 0 b)) (ha : 0 < α) (ha' : α < 1) :
    ContDiffOn ℝ 2 (costaArticle_diameter_layer b g) (D r) ∧
    (∀ z ∈ D r, HasFDerivWithinAt (costaArticle_diameter_layer b g)
      (costaArticle_diameter_gradient b g z) (D r) z) ∧
    (∀ z ∈ D r, HasFDerivWithinAt (costaArticle_diameter_gradient b g)
      (costaArticle_diameter_hessian b g h z) (D r) z) ∧
    ∃ M : ℝ≥0, HolderOnWith M α (costaArticle_diameter_hessian b g h) (D r) := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn (hh.continuousOn ha)
  have hg : LipschitzOnWith M.toNNReal g (closedBall 0 b) := by
    apply (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (hd t ht).hasDerivWithinAt)
    intro t ht
    exact (show ‖h t‖ ≤ (M.toNNReal : ℝ) from (hM t ht).trans (Real.le_coe_toNNReal M))
  have h₂ := costaArticle_diameter_C2 hb hb' hd hh ha hr
  exact ⟨h₂.1,(costaArticle_diameter_upper_jet hb hb' hg.holderOnWith one_pos hr).1,h₂.2.2.1,
    costaArticle_diameter_hessian_holder g hh ha ha' hb hr (hr.le.trans hb')⟩

end SteklovLean.Costa
