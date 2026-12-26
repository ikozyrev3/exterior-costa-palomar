module

public import SteklovLean.Costa.FlowResidualGluing
public import SteklovLean.Costa.FlowSaddleAnnulus
public import SteklovLean.Costa.FlowSaddleOscillation
public import SteklovLean.Costa.FlowSaddleTaylor

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Metric Set
open scoped NNReal
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 16000000

variable (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)

lemma restoreWeights {t w d a b L M : ℝ} (ht : 0 < t) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hL : 1 ≤ L) (hm : 0 ≤ M) (hw : w ≤ L*t)
    (h₁ : t*a ≤ M) (h₂ : t*b ≤ M * (d/t)^(α : ℝ)) :
    w*a ≤ L*M ∧ t^(1+(α : ℝ))*b ≤ L*M*d^(α : ℝ) := by
  constructor
  · exact (mul_le_mul_of_nonneg_right hw ha).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₁ (by linarith))
  rw [Real.div_rpow hd ht.le,← mul_div_assoc,le_div_iff₀ (Real.rpow_pos_of_pos ht _)] at h₂
  rw [Real.rpow_add ht,Real.rpow_one,mul_right_comm]
  exact h₂.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hm hL) (by positivity))

private lemma sizeSum {a b d K : ℝ} (ha : 0 ≤ a) (hd : d ≤ a+b) (hk : 0 ≤ K) :
    K*b + K*d ≤ 2*K*(a+b) := by nlinarith [mul_le_mul_of_nonneg_left hd hk, mul_nonneg hk ha]

private lemma rearrange (C K a b : ℝ) : C*(2*K*a)*(K*b) = C*(2*K)*K*a*b := by ring

include ha in
theorem costaResidual_saddle_centers (hα : α ≤ 1) :
    ∃ c > 0, ∃ s > 0, ∃ M ≥ 0, ∀ (ε : ℝ) (hε : 0 < ε), ε < s →
      ∀ u v : CostaPhysicalHoleWeightedSource H ε hε α, ‖u‖ + ‖v‖ ≤ s →
      CostaResidualOnCenters H ε α {p | costaPhysicalHoleWeight H ε p < c}
        (costaResidualDifference H ε hε α D u v) (M * (‖u‖+‖v‖) * ‖u-v‖) := by
  obtain ⟨c,hc,lift⟩ := costaSaddleAnnulus_lift H D
  obtain ⟨s,hs,r,hr,C,hC,pair⟩ := costaNormalizedJetResidual_saddle_pair D ha
    costaSaddleAnnulus_compact costaSaddleAnnulus_avoids
  obtain ⟨P,h,hP,hh,osc⟩ := costaCarrierTimeJet_scaled_pair H
  let L : ℝ := nnHolderNorm 1 (costaArticleSaddleWeightCMap H)
  have hl : 0 ≤ L := NNReal.coe_nonneg _
  let K := max (2+L) P
  have hk : 0 < K := lt_max_of_lt_right hP
  refine ⟨min c s,lt_min hc hs,min h (r/(2*K)),by positivity,
    (1+L)*(C*(2*K)*K),by positivity,?_⟩
  intro ε hε hsmall u v huv p hp x y hx hy
  let W := costaPhysicalHoleWeight H ε
  let t := W p
  have ht : 0 < t := costaPhysicalHoleWeight_pos H ε hε p
  change t < min c s at hp
  obtain ⟨z,hz,hxz,hz',hrz,hnz,hiz,_⟩ := lift ε hε p (lt_min_iff.mp hp).1 x.val hx
  obtain ⟨w,hw,hyw,hw',hrw,hnw,hiw,hwy⟩ := lift ε hε p (lt_min_iff.mp hp).1 y.val hy
  let δ := (dist x.val y.val / t) ^ (α : ℝ)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hd := (costaSaddleAnnulus_distance H hε p x.val y.val z w α hα hx hy hxz hz' hyw hw').2
  let J := costaCarrierTimeJet H ε hε α
  let T := costaSaddleJet t
  have size (a : CostaPhysicalHoleWeightedSource H ε hε α) (q : CostaPhysicalHoleCarrier ε)
      (hq : q ∈ ball p (t / (8 * Real.pi))) : ‖T (J a q)‖ ≤ K*‖a‖ :=
    (costaCarrierTimeJet_scaled_bound H ε hε α a p q hq).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg a))
  have diff (a : CostaPhysicalHoleWeightedSource H ε hε α) :
      ‖T (J a x.val) - T (J a y.val)‖ ≤ K*‖a‖*δ :=
    (osc ε hε (lt_min_iff.mp hsmall).1 α hα a p x.val y.val hx hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (norm_nonneg a)) hδ)
  have hsum := sizeSum (norm_nonneg u) (norm_sub_le u v) hk.le
  have hs₂ (q : CostaPhysicalHoleCarrier ε) (hq : q ∈ ball p (t / (8 * Real.pi))) :=
    (add_le_add (size v q hq) (size (u-v) q hq)).trans hsum
  have hs₃ := (add_le_add (diff v) (diff (u-v))).trans
    ((add_mul _ _ δ).symm.le.trans (mul_le_mul_of_nonneg_right hsum hδ))
  have he := pair t ht (lt_min_iff.mp hp).2.le z hz w hw (by
    intro q hq
    rcases (show q = z ∨ q = w from hq) with rfl|rfl
    · exact ⟨hrz,hnz,hiz⟩
    · exact ⟨hrw,hnw,hiw⟩)
    (J v x.val) (J v y.val) (J (u-v) x.val) (J (u-v) y.val)
    (2*K*(‖u‖+‖v‖)) (K*‖u-v‖) δ
    ((mul_comm _ _).le.trans ((le_div_iff₀ (by positivity)).mp (le_min_iff.mp huv).2))
    hd (hs₂ _ hx) (hs₂ _ hy) (size (u-v) _ hy) hs₃ (diff (u-v))
  have hj (q : CostaPhysicalHoleCarrier ε) : J v q + J (u-v) q = J u q := by
    exact (congrArg (J v q + ·) (costaCarrierTimeJet_sub H ε hε α u v q)).trans
      (add_sub_cancel (J v q) (J u q))
  dsimp only at he
  rw [hj,hj,rearrange] at he
  unfold costaResidualDifference
  rw [costaRegularCarrierResidual_cover D H ε hε α u y _ hyw,
    costaRegularCarrierResidual_cover D H ε hε α v y _ hyw,
    costaRegularCarrierResidual_cover D H ε hε α u x _ hxz,
    costaRegularCarrierResidual_cover D H ε hε α v x _ hxz,
    mul_assoc (1+L),mul_assoc (1+L)]
  exact restoreWeights α ht dist_nonneg (norm_nonneg _) (by linarith : 1 ≤ 1+L)
    (by positivity) hwy he.1 he.2

include ha in
theorem costaResidual_global_pair (hα : α ≤ 1) :
    ∃ s > 0, ∃ M ≥ 0, ∀ (ε : ℝ) (hε : 0 < ε), ε < s →
      ∀ u v : CostaPhysicalHoleWeightedSource H ε hε α, ‖u‖ + ‖v‖ ≤ s →
      CostaRegularResidualBound H ε α (costaResidualDifference H ε hε α D u v)
        (M * (‖u‖+‖v‖) * ‖u-v‖) := by
  obtain ⟨c,hc,s,hs,L,hL,h⟩ := costaResidual_saddle_centers H α D ha hα
  obtain ⟨t,ht,M,_,g⟩ := costaResidual_reduce_to_saddle H α D ha hα c hc
  refine ⟨min s t,lt_min hs ht,max L M,hL.trans (le_max_left _ _),?_⟩
  intro ε hε he u v huv
  exact g ε hε (lt_min_iff.mp he).2 u v (le_min_iff.mp huv).2 L
    (h ε hε (lt_min_iff.mp he).1 u v (le_min_iff.mp huv).1)

end SteklovLean.Costa
