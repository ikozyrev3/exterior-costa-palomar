module

public import SteklovLean.Costa.ArticleRobinBootstrap
public import SteklovLean.Costa.ArticleRobinCauchy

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
local notation "G" => costaArticle_diameter_gradient
local notation "L" => costaArticle_complex_layer

def costaArticle_diameter_layer (b : ℝ) (g : ℝ → ℝ) :=
  costaArticle_log_layer (volume.restrict (closedBall (0 : ℝ) b)) Complex.ofReal g

def costaArticle_gradient_map : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (2 * Real.pi)⁻¹ • ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM).comp
    (ContinuousLinearMap.mul ℝ ℂ).flip)

theorem costaArticle_gradient_map_eq (b : ℝ) (g : ℝ → ℝ) :
    G b g = costaArticle_gradient_map ∘ A b g := by
  ext z v
  rfl

variable {b r : ℝ} {g : ℝ → ℝ} {C α : ℝ≥0}

theorem costaArticle_upper_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {F : ℂ → ℂ →L[ℝ] E}
    (hc : ∀ z : ℂ, ‖z‖ < b → ContinuousAt f z)
    (hF : ∀ z : ℂ, ‖z‖ < b → ContinuousAt F z)
    (hd : ∀ z : ℂ, ‖z‖ < b → 0 < z.im → HasFDerivAt f (F z) z)
    (hr : r < b) (z : ℂ) (hz : z ∈ D r) :
    HasFDerivWithinAt f (F z) (D r) z := by
  obtain ⟨d,hrd,hdb⟩ := exists_between hr
  let S := ball (0 : ℂ) d ∩ {w : ℂ | 0 < w.im}
  have hs : Convex ℝ S := (convex_ball _ _).inter
    (convex_halfSpace_gt Complex.imCLM.isLinear 0)
  have ho : IsOpen S := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hsub : closure S ⊆ closedBall 0 d :=
    closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall
  have hle (w : ℂ) (hw : w ∈ closure S) : ‖w‖ < b := by
    have h := hsub hw
    rw [mem_closedBall,dist_zero_right] at h
    exact h.trans_lt hdb
  have hmem : D r ⊆ closure S := by
    intro w hw
    let p := fun t : ℝ => w + t * I
    have ht : Tendsto p (𝓝[>] 0) (𝓝 w) := by
      simpa [p] using (show Continuous p by unfold p; fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin,ht (isOpen_ball.mem_nhds
      (closedBall_subset_ball hrd hw.1))] with t ht' h
    refine ⟨h,?_⟩
    change 0 < (p t).im
    simpa [p] using add_pos_of_nonneg_of_pos hw.2 (show 0 < t from ht')
  have hder (w : ℂ) (hw : w ∈ S) := hd w (hle w (subset_closure hw)) hw.2
  apply HasFDerivWithinAt.mono _ hmem
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun w hw => (hder w hw).differentiableAt.differentiableWithinAt) hs ho
    (fun w hw => (hc w (hle w hw)).continuousWithinAt)
  refine (hF z (hle z (hmem hz))).continuousWithinAt.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (hder w hw).fderiv.symm

local notation "U" => costaArticle_diameter_layer

private lemma layer_cont (hb : b ≤ 1/16) (hg : ContinuousOn g (closedBall 0 b))
    (z : ℂ) (hz : ‖z‖ < b) : ContinuousAt (U b g) z := by
  obtain ⟨M,hM⟩ := costaArticle_continuous_potential_holder hb (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) (continuousOn_const (c := (0:ℝ))) hg
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun w : ℂ => M * dist w z ^ (1/2 : ℝ)) (𝓝 z) (𝓝 0) := by
    simpa [Real.zero_rpow] using (show Continuous (fun w : ℂ =>
      M * dist w z ^ (1/2 : ℝ)) by fun_prop (disch := norm_num)).tendsto z
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [continuous_norm.continuousAt (gt_mem_nhds hz)] with w hw
  simpa [Real.dist_eq,costaArticle_diameter_layer,costaArticle_robin_potential,costaArticle_log_layer]
    using hM w z ((le_of_lt hw).trans hb) (hz.le.trans hb)

theorem costaArticle_diameter_upper_jet (hb : 0 < b) (hb' : b ≤ 1/16)
    (hg : HolderOnWith C α g (closedBall 0 b)) (ha : 0 < α) (hr : r < b) :
    (∀ z ∈ D r, HasFDerivWithinAt (U b g) (G b g z) (D r) z) ∧
      ContinuousOn (G b g) (D r) := by
  have hc (z : ℂ) (hz : ‖z‖ < b) : ContinuousAt (G b g) z := by
    rw [costaArticle_gradient_map_eq]
    exact costaArticle_gradient_map.continuous.continuousAt.comp
      (costaArticle_cauchy_extension_continuous hg ha ((Complex.abs_re_le_norm z).trans_lt hz))
  refine ⟨costaArticle_upper_derivative (layer_cont hb' (hg.continuousOn ha)) hc
    (fun z hz hi => costaArticle_diameter_fderiv hb hb' hi (hz.trans_le hb')
      (hg.continuousOn ha)) hr,?_⟩
  intro z hz
  exact (hc z (by simpa [mem_ball] using closedBall_subset_ball hr hz.1)).continuousWithinAt

variable {h : ℝ → ℝ} {z : ℂ}

private lemma slit (hz : 0 < z.im) (t : ℝ) : z - t ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hz.ne'))

theorem costaArticle_cauchy_parts (hb : 0 < b) (hz : 0 < z.im)
    (hd : ∀ t ∈ closedBall (0 : ℝ) b, HasDerivAt g (h t) t)
    (hh : ContinuousOn h (closedBall 0 b)) :
    costaArticle_cauchy b g z = L b h z -
      ((g b : ℂ) * Complex.log (z - b) - (g (-b) : ℂ) * Complex.log (z + b)) := by
  have hn : -b ≤ b := by linarith
  have hK : closedBall (0 : ℝ) b = Icc (-b) b := by simp [Real.closedBall_eq_Icc]
  rw [hK] at hd hh
  have hd' (t : ℝ) (_ : t ∈ uIcc (-b) b) :
      HasDerivAt (fun x : ℝ => Complex.log (z - x)) (-(z-t)⁻¹) t := by
    simpa [neg_div] using (((hasDerivAt_id' (t : ℂ)).const_sub z).clog (slit hz t)).comp_ofReal
  have hc : Continuous (fun t : ℝ => -(z - t)⁻¹) :=
    ((continuous_const.sub Complex.continuous_ofReal).inv₀
      (fun t => Complex.slitPlane_ne_zero (slit hz t))).neg
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => (hd t (by rwa [uIcc_of_le hn] at ht)).ofReal_comp) hd'
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hn).mpr
      ((Complex.continuous_ofReal.comp_continuousOn hh).integrableOn_compact isCompact_Icc))
    (hc.intervalIntegrable _ _)
  unfold costaArticle_cauchy costaArticle_complex_layer
  rw [hK,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hn,← intervalIntegral.integral_of_le hn]
  simp only [mul_neg,intervalIntegral.integral_neg,Complex.ofReal_neg,sub_neg_eq_add] at he
  exact neg_injective (by rw [he]; abel)

def costaArticle_cauchy_jet (b : ℝ) (g h : ℝ → ℝ) (z : ℂ) : ℂ :=
  A b h z - ((g b : ℂ) * (z-b)⁻¹ - (g (-b) : ℂ) * (z+b)⁻¹)

theorem costaArticle_cauchy_jet_interior (hb : 0 < b) (hz : 0 < z.im)
    (hd : ∀ t ∈ closedBall (0 : ℝ) b, HasDerivAt g (h t) t)
    (hh : ContinuousOn h (closedBall 0 b)) :
    HasDerivAt (A b g) (costaArticle_cauchy_jet b g h z) z := by
  have hg : ContinuousOn g (closedBall 0 b) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hp : z + b ∈ Complex.slitPlane := by simpa using slit hz (-b)
  have h₁ := (((hasDerivAt_id' z).sub_const (b : ℂ)).clog (slit hz b)).const_mul (g b : ℂ)
  have h₂ := (((hasDerivAt_id' z).add_const (b : ℂ)).clog hp).const_mul (g (-b) : ℂ)
  unfold costaArticle_cauchy_jet
  rw [costaArticle_cauchy_extension_eq hb hz hh]
  simp only [one_div] at h₁ h₂
  apply ((costaArticle_complex_layer_deriv hz hh).sub (h₁.sub h₂)).congr_of_eventuallyEq
  filter_upwards [Complex.continuous_im.continuousAt (lt_mem_nhds hz)] with w hw
  rw [costaArticle_cauchy_extension_eq hb hw hg,costaArticle_cauchy_parts hb hw hd hh]
  rfl

theorem costaArticle_cauchy_jet_continuous (hh : HolderOnWith C α h (closedBall 0 b))
    (ha : 0 < α) (hz : ‖z‖ < b) : ContinuousAt (costaArticle_cauchy_jet b g h) z := by
  have h₁ : z - (b : ℂ) ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e,Complex.norm_real,Real.norm_eq_abs] at hz
    exact hz.not_ge (le_abs_self _)
  have h₂ : z + (b : ℂ) ≠ 0 := by
    intro e
    rw [eq_neg_of_add_eq_zero_left e,norm_neg,Complex.norm_real,Real.norm_eq_abs] at hz
    exact hz.not_ge (le_abs_self _)
  exact (costaArticle_cauchy_extension_continuous hh ha ((Complex.abs_re_le_norm z).trans_lt hz)).sub
    ((continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ h₁)).sub
      (continuousAt_const.mul ((continuousAt_id.add continuousAt_const).inv₀ h₂)))

def costaArticle_diameter_hessian (b : ℝ) (g h : ℝ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  costaArticle_gradient_map.comp
    ((ContinuousLinearMap.mul ℝ ℂ).flip (costaArticle_cauchy_jet b g h z))

theorem costaArticle_diameter_hessian_continuous (hh : HolderOnWith C α h (closedBall 0 b))
    (ha : 0 < α) (hz : ‖z‖ < b) : ContinuousAt (costaArticle_diameter_hessian b g h) z := by
  exact (ContinuousLinearMap.compL ℝ ℂ ℂ (ℂ →L[ℝ] ℝ) costaArticle_gradient_map).continuous.continuousAt.comp
    ((ContinuousLinearMap.mul ℝ ℂ).flip.continuous.continuousAt.comp
      (costaArticle_cauchy_jet_continuous hh ha hz))

local notation "J" => costaArticle_diameter_hessian

theorem costaArticle_diameter_second_jet {K β : ℝ≥0} (hb : 0 < b)
    (hg : HolderOnWith K β g (closedBall 0 b)) (hβ : 0 < β)
    (hd : ∀ t ∈ closedBall (0 : ℝ) b, HasDerivAt g (h t) t)
    (hh : HolderOnWith C α h (closedBall 0 b)) (ha : 0 < α) (hr : r < b) :
    (∀ z ∈ D r, HasFDerivWithinAt (G b g) (J b g h z) (D r) z) ∧
      ContinuousOn (J b g h) (D r) := by
  have hc (z : ℂ) (hz : ‖z‖ < b) : ContinuousAt (G b g) z := by
    rw [costaArticle_gradient_map_eq]
    exact costaArticle_gradient_map.continuous.continuousAt.comp
      (costaArticle_cauchy_extension_continuous hg hβ ((Complex.abs_re_le_norm z).trans_lt hz))
  have hJ (z : ℂ) (hz : ‖z‖ < b) : ContinuousAt (J b g h) z :=
    costaArticle_diameter_hessian_continuous hh ha hz
  refine ⟨costaArticle_upper_derivative hc hJ ?_ hr,?_⟩
  · intro w _ hw
    rw [costaArticle_gradient_map_eq]
    exact costaArticle_gradient_map.hasFDerivAt.comp w
      ((costaArticle_cauchy_jet_interior hb hw hd (hh.continuousOn ha)).hasFDerivAt.restrictScalars ℝ)
  · intro w hw
    exact (hJ w (by simpa [mem_ball] using closedBall_subset_ball hr hw.1)).continuousWithinAt

lemma step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {F : ℂ → ℂ →L[ℝ] E} {n : ℕ∞ω} (hn : n ≠ ∞) (hn' : n ≠ ω)
    (hd : ∀ z ∈ D r, HasFDerivWithinAt f (F z) (D r) z)
    (hf : ContDiffOn ℝ n F (D r)) : ContDiffOn ℝ (n+1) f (D r) := by
  apply (contDiffOn_succ_iff_hasFDerivWithinAt hn).mpr
  intro z hz
  refine ⟨D r,by rw [insert_eq_of_mem hz]; exact self_mem_nhdsWithin,?_,F,hd,hf⟩
  intro h
  exact (hn' h).elim


theorem costaArticle_diameter_C2 (hb : 0 < b) (hb' : b ≤ 1/16)
    (hd : ∀ t ∈ closedBall (0 : ℝ) b, HasDerivAt g (h t) t)
    (hh : HolderOnWith C α h (closedBall 0 b)) (ha : 0 < α) (hr : r < b) :
    ContDiffOn ℝ 2 (U b g) (D r) ∧ ContDiffOn ℝ 1 (G b g) (D r) ∧
      (∀ z ∈ D r, HasFDerivWithinAt (G b g) (J b g h z) (D r) z) ∧
      ContinuousOn (J b g h) (D r) := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : ℝ) b).exists_bound_of_continuousOn
    (hh.continuousOn ha)
  have hg : LipschitzOnWith M.toNNReal g (closedBall 0 b) := by
    apply (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (hd t ht).hasDerivWithinAt)
    intro t ht
    exact (show ‖h t‖ ≤ (M.toNNReal : ℝ) from (hM t ht).trans (Real.le_coe_toNNReal M))
  have h₁ := costaArticle_diameter_upper_jet hb hb' hg.holderOnWith one_pos hr
  have h₂ := costaArticle_diameter_second_jet hb hg.holderOnWith one_pos hd hh ha hr
  have hc : ContDiffOn ℝ 1 (G b g) (D r) := by
    simpa using step (n := 0) (by simp) (by simp) h₂.1 (contDiffOn_zero.mpr h₂.2)
  refine ⟨?_,hc,h₂⟩
  exact step (n := 1) (by simp) (by simp) h₁.1 hc


theorem costaArticle_diameter_axis_deriv (hb : 0 < b) (hb' : b ≤ 1/16)
    (hg : HolderOnWith C α g (closedBall 0 b)) (ha : 0 < α)
    {x : ℝ} (hx : |x| < b) :
    HasDerivAt (fun t : ℝ => U b g t) (G b g x 1) x := by
  obtain ⟨d,hxd,hdb⟩ := exists_between hx
  have hmem : (x : ℂ) ∈ D d :=
    ⟨by simpa [mem_closedBall] using hxd.le,by simp⟩
  have hm : MapsTo Complex.ofReal (ball (0 : ℝ) d) (D d) := by
    intro t ht
    exact ⟨by simpa [mem_closedBall] using (ball_subset_closedBall ht : t ∈ closedBall 0 d),by simp⟩
  have hd := (costaArticle_diameter_upper_jet hb hb' hg ha hdb).1 x hmem
  have hi := hd.comp x Complex.ofRealCLM.hasFDerivAt.hasFDerivWithinAt hm
  have h := (hi.hasFDerivAt (isOpen_ball.mem_nhds (show x ∈ ball (0 : ℝ) d by
    simpa [mem_ball] using hxd))).hasDerivAt
  simpa [Function.comp_def] using h

end SteklovLean.Costa
