module

public import SteklovLean.Costa.ActualGTSourceInteriorScaleHolder
public import SteklovLean.Costa.FlowSaddleBoundary
public import SteklovLean.Costa.FlowSaddleCarrier

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Metric Set CostaChallenge
open scoped NNReal
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 8000000

variable (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
local notation "X" => CostaPhysicalHoleWeightedSource H ε hε α
local notation "Ω" => CostaPhysicalHoleCarrier ε
local notation "W" => costaPhysicalHoleWeight H ε
local notation "J" => costaCarrierTimeJet H ε hε α

theorem costaCarrierTimeJet_interior_pair (hs : ε < costaArticleScaleRadius H)
    (u : X) (x y : Ω) (hw : ε < W x)
    (hy : dist y x < 2 * costaActualGTInteriorWeightBallScale H * (W x - ε))
    (hd : dist y x < W x / (8 * Real.pi)) :
    ‖(J u x).1 - (J u y).1‖ ≤ ‖u‖ * dist x y ∧
    ‖(J u x).2.1 - (J u y).2.1‖ ≤ (‖u‖ / (W x / 2)) * dist x y := by
  have hx := costaPhysicalHoleWeight_pos H ε hε x
  let r := min (2 * costaActualGTInteriorWeightBallScale H * (W x - ε)) (W x / (8 * Real.pi))
  have hdy : dist y x < r := lt_min hy hd
  have hr := dist_nonneg.trans_lt hdy
  have hr' : r ≤ 1/4 := (min_le_right _ _).trans
    ((div_le_iff₀ (by positivity : 0 < 8 * Real.pi)).mpr
      ((costaArticleSaddleWeight_le_one H x.val).trans (by linarith [Real.pi_gt_three])))
  let z := Quotient.out x.val
  have hz : costaTorusProjection z = x.val := Quotient.out_eq _
  obtain ⟨v,hv,hv'⟩ := costaTorusProjection_exists_lift_in_ball y.val z
    (show dist y.val (costaTorusProjection z) < r by rw [hz]; exact hdy)
  have hz' : z ∈ ball z r := mem_ball_self hr
  have iso (w) (h : w ∈ ball z r) : dist (costaTorusProjection w) x.val < r := by
    rw [← hz,costaTorusProjection_dist_eq_on_quarter_ball z (ball_subset_ball hr' h)
      (mem_ball_self (by norm_num))]
    exact h
  have hi (w) (h : w ∈ ball z r) : w ∈ costaPhysicalHoleInteriorLift ε :=
    costaPhysicalHole_interior_ball_of_weight_gap H ε hs x hw
      (mem_ball.mpr ((iso w h).trans_le (min_le_left _ _)))
  let P := costaPhysicalHoleInteriorReading ε
  let F := openLiftReading (costaPhysicalHoleInteriorLift ε) P u.val.2.1
  have hF (w) (h : w ∈ ball z r) : DifferentiableAt ℝ F w ∧ ‖fderiv ℝ F w‖ ≤ ‖u‖ / (W x / 2) := by
    let a : costaPhysicalHoleInteriorLift ε := ⟨w,hi w h⟩
    have he := weightedOpenC2Graph_second_derivative α W (costaPhysicalHoleWeight_pos H ε hε)
      _ P u a
    refine ⟨he.differentiableAt,?_⟩
    unfold F
    rw [he.fderiv]
    apply costaPhysicalHoleWeightedSource_hessian_norm_le_of_weight_lower H ε hε α u _ (by positivity)
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
      rw [mul_comm]
      exact costaPhysicalHole_weight_le_two_of_article_holder_ball H ε hε x (P a)
        (mem_ball.mpr ((iso w h).trans_le (min_le_right _ _))))
  have hG := (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le
    (fun w h => (hF w h).1) (fun w h => (hF w h).2) (show v ∈ ball z r from hv') hz'
  have he (w) (h : w ∈ ball z r) (p : Ω) (hp : costaTorusProjection w = p.val) :
      F w = (J u p).2.1 := by
    unfold F
    rw [openLiftReading_mem _ _ _ ⟨w,hi w h⟩]
    exact congrArg u.val.2.1 (show P ⟨w,hi w h⟩ = p from Subtype.ext hp)
  rw [he z hz' x hz,he v hv' y hv,← dist_eq_norm z v,
    ← costaTorusProjection_dist_eq_on_quarter_ball z (ball_subset_ball hr' hz')
      (ball_subset_ball hr' hv'),hz,hv] at hG
  refine ⟨?_,hG⟩
  have h := (costaActualWeightedSourceValue_lipschitzOnWith_interior_weight_gap_ball
    H ε hε hs α u x hw).dist_le_mul x (mem_ball_self (dist_nonneg.trans_lt hy)) y hy
  rw [dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Real.coe_toNNReal _ (norm_nonneg u)).le dist_nonneg)

include H in
theorem costaCarrierTimeJet_local_pair :
    ∃ c K s : ℝ, 0 < c ∧ 1 ≤ K ∧ 0 < s ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < s → ∀ (α : ℝ≥0)
      (u : CostaPhysicalHoleWeightedSource H ε hε α) (x y : CostaPhysicalHoleCarrier ε),
      let w := costaPhysicalHoleWeight H ε x
      let j := costaCarrierTimeJet H ε hε α u
      dist x y < c * w →
      ‖(j x).1 - (j y).1‖ ≤ K * ‖u‖ * dist x y ∧
      w * ‖(j x).2.1 - (j y).2.1‖ ≤ K * ‖u‖ * dist x y := by
  obtain ⟨a,η,s,ha,hη,hs,h⟩ := costaCarrierTimeJet_collar_pair H
  let b := 2 * costaActualGTInteriorWeightBallScale H
  have hb : 0 < b := by
    unfold b costaActualGTInteriorWeightBallScale
    positivity [costaArticleScaleRadius_pos H]
  let K := 48 * (1+η)
  have hk : 48 ≤ K := by unfold K; linarith
  refine ⟨min a (min (1/(8*Real.pi)) (b * (η/(1+η)))),K,min s (costaArticleScaleRadius H),
    by positivity,by linarith,lt_min hs (costaArticleScaleRadius_pos H),?_⟩
  intro e he he' β u x y w j hd
  have hw : 0 < w := costaPhysicalHoleWeight_pos H e he x
  rw [dist_comm] at hd
  have ha' := hd.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hw.le)
  have hh := hd.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hw.le)
  have hd' := hh.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hw.le)
  have hg := hh.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hw.le)
  by_cases hlow : w ≤ (1+η)*e
  · obtain ⟨hv,hg'⟩ := h e he (lt_min_iff.mp he').1 x hlow β u x
      (mem_ball_self (mul_pos ha hw)) y ha'
    refine ⟨hv.trans (by gcongr), (mul_le_mul_of_nonneg_left hg' hw.le).trans ?_⟩
    refine (mul_le_mul_of_nonneg_right hlow (by positivity : 0 ≤ 48 * (‖u‖ / e) * dist x y)).trans ?_
    unfold K
    field_simp
    apply le_of_eq; ring
  · have hw' : e < w := by nlinarith
    have hgap : η/(1+η) * w ≤ w-e := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith
    rw [mul_assoc] at hg
    rw [one_div,inv_mul_eq_div] at hd'
    obtain ⟨hv,hg'⟩ := costaCarrierTimeJet_interior_pair H e he β (lt_min_iff.mp he').2
      u x y hw' (hg.trans_le (mul_le_mul_of_nonneg_left hgap hb.le)) hd'
    have hk' : 2 ≤ K := by linarith
    refine ⟨hv.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg u) (by linarith)) dist_nonneg),
      (mul_le_mul_of_nonneg_left hg' hw.le).trans ?_⟩
    change w * (‖u‖ / (w / 2) * dist x y) ≤ _
    rw [show w * (‖u‖ / (w / 2) * dist x y) = 2 * ‖u‖ * dist x y by field_simp]
    gcongr

lemma oscillation {w d c K L n a b f g h : ℝ} (hw : 0 < w) (hd : 0 ≤ d)
    (hdw : d ≤ w) (hc : 0 < c) (hk : 1 ≤ K) (_hl : 0 ≤ L) (hn : 0 ≤ n)
    (ha : a ≤ 1) (hb : w ≤ 2*b) (hg : 0 ≤ g)
    (hnear : d < c*w → f ≤ K*n*d ∧ b*g ≤ K*n*d)
    (hfar : max (f/w) (max g h) ≤ L*n + L*n)
    (hh : h ≤ n * (d/w)^a) :
    max (f/w) (max g h) ≤ max (2*K) (2*L/c) * n * (d/w)^a := by
  have ht : d/w ≤ (d/w)^a := by
    rcases hd.eq_or_lt with hz | hz
    · rw [← hz,zero_div]; positivity
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hz hw)
      ((div_le_one hw).mpr hdw) ha
  have hk' : 0 < K := by linarith
  by_cases he : d < c*w
  · obtain ⟨hf,hb'⟩ := hnear he
    refine le_trans (b := 2*K*n*(d/w)^a) ?_ (by gcongr; exact le_max_left _ _)
    refine max_le ?_ (max_le ?_ (hh.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hn (by linarith)) (by positivity))))
    · refine (div_le_div_of_nonneg_right hf hw.le).trans ?_
      rw [mul_div_assoc]
      gcongr
      linarith
    · refine le_trans (b := 2*K*n*(d/w)) ?_ (by gcongr)
      rw [← mul_div_assoc,le_div_iff₀ hw]
      nlinarith [mul_le_mul_of_nonneg_right hb hg]
  · have hd' := (le_div_iff₀ hw).mpr (le_of_not_gt he)
    refine hfar.trans (le_trans (b := 2*L/c*n*c) ?_ ?_)
    · apply le_of_eq
      field_simp
      ring
    · exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)
        (hd'.trans ht) hc.le (by positivity)

theorem costaCarrierTimeJet_scaled_pair (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ C s : ℝ, 0 < C ∧ 0 < s ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < s → ∀ (α : ℝ≥0), α ≤ 1 →
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α) (p x y : CostaPhysicalHoleCarrier ε),
      let w := costaPhysicalHoleWeight H ε p
      let j := fun z => costaSaddleJet w (costaCarrierTimeJet H ε hε α u z)
      x ∈ ball p (w / (8 * Real.pi)) → y ∈ ball p (w / (8 * Real.pi)) →
      ‖j x - j y‖ ≤ C * ‖u‖ * (dist x y / w) ^ (α : ℝ) := by
  obtain ⟨c,K,s,hc,hk,hs,h⟩ := costaCarrierTimeJet_local_pair H
  let L : ℝ := 2 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap H) : ℝ)
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨max (2*K) (2*L/(c/2)),s,lt_max_of_lt_left (by linarith),hs,?_⟩
  intro e he he' β hβ u p x y w j hx hy
  have hw : 0 < w := costaPhysicalHoleWeight_pos H e he p
  have hd : dist x y ≤ w := by
    have hh : w / (8 * Real.pi) ≤ w/2 := div_le_div_of_nonneg_left hw.le
      (by norm_num) (by linarith [Real.pi_gt_three])
    exact (dist_triangle_right x y p).trans ((add_le_add
      ((mem_ball.mp hx).le.trans hh) ((mem_ball.mp hy).le.trans hh)).trans (by linarith))
  have far : ‖j x - j y‖ ≤ L*‖u‖ + L*‖u‖ :=
    (norm_sub_le (j x) (j y)).trans (add_le_add (costaCarrierTimeJet_scaled_bound H e he β u p x hx)
      (costaCarrierTimeJet_scaled_bound H e he β u p y hy))
  let A := costaCarrierTimeJet H e he β u
  have eq : ‖j x - j y‖ = max (‖(A x).1 - (A y).1‖ / w)
      (max ‖(A x).2.1 - (A y).2.1‖ ‖(j x).2.2 - (j y).2.2‖) := by
    change max ‖(A x).1 / w - (A y).1 / w‖ (max _ _) = _
    rw [← sub_div,norm_div,Real.norm_of_nonneg hw.le]
    rfl
  rw [eq] at far ⊢
  exact oscillation hw dist_nonneg hd (half_pos hc) hk hl (norm_nonneg u)
    (by exact_mod_cast hβ) (costaPhysicalHole_weight_le_two_of_article_holder_ball H e he p x hx)
    (norm_nonneg _) (fun ht => h e he he' β u x y (ht.trans_le (by
      rw [div_mul_eq_mul_div,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
        rw [mul_comm]; exact costaPhysicalHole_weight_le_two_of_article_holder_ball H e he p x hx)) hc.le))) far
    (costaCarrierTimeJet_scaled_hessian H e he β u p x y hx hy)

end SteklovLean.Costa
