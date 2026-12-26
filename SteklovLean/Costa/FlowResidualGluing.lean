module

public import SteklovLean.Costa.ActualGTArticlePairWeight
public import SteklovLean.Costa.FlowLocalPatch
public import SteklovLean.Costa.FlowResidualExtension

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Metric Set
open scoped NNReal
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000

variable (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
local notation "Ω" => CostaPhysicalHoleCarrier ε
local notation "S" => costaCarrierRegularSet ε
local notation "W" => costaPhysicalHoleWeight H ε

/-- Both estimates restricted to article balls with centers in a given set. -/
def CostaResidualOnCenters (U : Set Ω) (f : S → ℝ) (A : ℝ) : Prop :=
  ∀ p ∈ U, ∀ x y : S, x.val ∈ ball p (W p / (8 * Real.pi)) →
    y.val ∈ ball p (W p / (8 * Real.pi)) →
    W y.val * ‖f y‖ ≤ A ∧
    W p ^ (1 + (α : ℝ)) * ‖f x - f y‖ ≤ A * dist x.val y.val ^ (α : ℝ)

include hε in
lemma costaResidual_distant (p : Ω) (x y : S) (f : S → ℝ) {A δ : ℝ}
    (hA : 0 ≤ A) (hδ : 0 < δ)
    (hx : x.val ∈ ball p (W p / (8 * Real.pi)))
    (hy : y.val ∈ ball p (W p / (8 * Real.pi)))
    (h₁ : W x.val * ‖f x‖ ≤ A) (h₂ : W y.val * ‖f y‖ ≤ A)
    (hd : δ * W p ≤ dist x.val y.val) :
    W p ^ (1 + (α : ℝ)) * ‖f x - f y‖ ≤
      (4 / δ ^ (α : ℝ)) * A * dist x.val y.val ^ (α : ℝ) := by
  have hw := costaPhysicalHoleWeight_pos H ε hε p
  have hb : W p * ‖f x - f y‖ ≤ 4 * A := by
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw.le).trans ?_
    rw [mul_add]
    have hl := mul_le_mul_of_nonneg_right
      (costaPhysicalHole_weight_le_two_of_article_holder_ball H ε hε p x.val hx) (norm_nonneg (f x))
    have hr := mul_le_mul_of_nonneg_right
      (costaPhysicalHole_weight_le_two_of_article_holder_ball H ε hε p y.val hy) (norm_nonneg (f y))
    linarith
  have hp := Real.rpow_le_rpow (by positivity : 0 ≤ δ * W p) hd α.coe_nonneg
  rw [Real.mul_rpow hδ.le hw.le] at hp
  rw [Real.rpow_add hw,Real.rpow_one,mul_comm (W p),mul_assoc]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  calc
    _ = (4 / δ ^ (α : ℝ)) * A * (δ ^ (α : ℝ) * W p ^ (α : ℝ)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

def costaResidualDifference (D : CostaBackground)
    (u v : CostaPhysicalHoleWeightedSource H ε hε α) (x : S) : ℝ :=
  costaRegularCarrierResidual D H ε hε α u x - costaRegularCarrierResidual D H ε hε α v x

set_option maxHeartbeats 8000000 in
theorem costaResidual_outer_centers (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (hα : α ≤ 1) (c : ℝ) (hc : 0 < c) :
    ∃ t > 0, ∃ M ≥ 0, ∀ (ε : ℝ) (hε : 0 < ε), ε < t →
      ∀ u v : CostaPhysicalHoleWeightedSource H ε hε α, ‖u‖ + ‖v‖ ≤ t →
      CostaResidualOnCenters H ε α {p | c ≤ costaPhysicalHoleWeight H ε p}
        (costaResidualDifference H ε hε α D u v) (M * (‖u‖+‖v‖) * ‖u-v‖) := by
  let K := {z | c / 2 ≤ costaArticleSaddleWeight H z}
  have hk : IsCompact K :=
    (isClosed_le continuous_const (costaArticleSaddleWeight_continuous H)).isCompact
  have ho : costaTorusProjection omega ∉ K := by
    change ¬ c / 2 ≤ costaArticleSaddleWeight H _
    rw [(costaArticleSaddleWeight_zero_iff H _).mpr rfl]
    linarith
  obtain ⟨t,ht,δ,hδ,L,hL,h⟩ := costaPatchEstimate_compact H D ha α hα K hk ho
  let M := max L (4 / δ ^ (α : ℝ) * L)
  refine ⟨t,ht,M,hL.trans (le_max_left _ _),?_⟩
  intro ε hε hsmall u v huv p hp x y hx hy
  let w := costaPhysicalHoleWeight H ε
  let f := costaResidualDifference H ε hε α D u v
  let A := L * (‖u‖+‖v‖) * ‖u-v‖
  have hA : 0 ≤ A := by unfold A; positivity
  have hM : A ≤ M * (‖u‖+‖v‖) * ‖u-v‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
  have mem (z : costaCarrierRegularSet ε)
      (hz : z.val ∈ ball p (w p / (8 * Real.pi))) : z.val.val ∈ K := by
    have hle := costaPhysicalHole_weight_le_two_of_article_holder_ball H ε hε p z.val hz
    change c ≤ w p at hp
    change c / 2 ≤ w z.val
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      ((hp.trans hle).trans_eq (mul_comm _ _))
  have point (z : costaCarrierRegularSet ε)
      (hz : z.val ∈ ball p (w p / (8 * Real.pi))) : w z.val * ‖f z‖ ≤ A := by
    have hb : ‖f z‖ ≤ A := (h ε hε hsmall u v huv p z z (mem z hz)
      (by simpa using hδ) hz hz).1
    exact (mul_le_of_le_one_left (norm_nonneg _) (costaArticleSaddleWeight_le_one H z.val.val)).trans hb
  refine ⟨(point y hy).trans hM,?_⟩
  have hw : w p ≤ 1 := costaArticleSaddleWeight_le_one H p.val
  by_cases hd : dist x.val y.val < δ
  · have hb : ‖f x - f y‖ ≤ A * dist x.val y.val ^ (α : ℝ) :=
      (h ε hε hsmall u v huv p x y (mem x hx) hd hx hy).2
    have hw' := Real.rpow_le_one (costaPhysicalHoleWeight_pos H ε hε p).le hw
      (by positivity : 0 ≤ 1 + (α : ℝ))
    exact (mul_le_of_le_one_left (norm_nonneg _) hw').trans
      (hb.trans (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg dist_nonneg _)))
  have hd' := (mul_le_of_le_one_right hδ.le hw).trans (le_of_not_gt hd)
  refine (costaResidual_distant H ε hε α p x y f hA hδ hx hy (point x hx) (point y hy) hd').trans ?_
  unfold A
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    (norm_nonneg _)) (Real.rpow_nonneg dist_nonneg _)

include hε in
theorem costaResidual_centers_glue (c : ℝ) (f : S → ℝ) {A B C : ℝ}
    (ha : A ≤ C) (hb : B ≤ C)
    (hi : CostaResidualOnCenters H ε α {p | W p < c} f A)
    (ho : CostaResidualOnCenters H ε α {p | c ≤ W p} f B) :
    CostaRegularResidualBound H ε α f C := by
  have pair (p : Ω) (x y : S) (hx : x.val ∈ ball p (W p / (8 * Real.pi)))
      (hy : y.val ∈ ball p (W p / (8 * Real.pi))) :
      W y.val * ‖f y‖ ≤ C ∧
      W p ^ (1 + (α : ℝ)) * ‖f x - f y‖ ≤ C * dist x.val y.val ^ (α : ℝ) := by
    rcases lt_or_ge (W p) c with h|h
    · obtain ⟨h₁,h₂⟩ := hi p h x y hx hy
      exact ⟨h₁.trans ha,h₂.trans (mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg dist_nonneg _))⟩
    obtain ⟨h₁,h₂⟩ := ho p h x y hx hy
    exact ⟨h₁.trans hb,h₂.trans (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg dist_nonneg _))⟩
  refine ⟨?_,fun p x y hx hy => (pair p x y hx hy).2⟩
  intro x
  have hx : x.val ∈ ball x.val (W x.val / (8 * Real.pi)) :=
    mem_ball_self (div_pos (costaPhysicalHoleWeight_pos H ε hε _) (by positivity))
  exact (pair x.val x x hx hx).1

theorem costaResidual_reduce_to_saddle (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (hα : α ≤ 1) (c : ℝ) (hc : 0 < c) :
    ∃ t > 0, ∃ M ≥ 0, ∀ (ε : ℝ) (hε : 0 < ε), ε < t →
      ∀ u v : CostaPhysicalHoleWeightedSource H ε hε α, ‖u‖ + ‖v‖ ≤ t →
      ∀ L : ℝ, CostaResidualOnCenters H ε α {p | costaPhysicalHoleWeight H ε p < c}
        (costaResidualDifference H ε hε α D u v) (L * (‖u‖+‖v‖) * ‖u-v‖) →
      CostaRegularResidualBound H ε α (costaResidualDifference H ε hε α D u v)
        (max L M * (‖u‖+‖v‖) * ‖u-v‖) := by
  obtain ⟨t,ht,M,hM,h⟩ := costaResidual_outer_centers H α D ha hα c hc
  refine ⟨t,ht,M,hM,?_⟩
  intro ε hε hsmall u v huv L hl
  refine costaResidual_centers_glue H ε hε α c _ ?_ ?_ hl (h ε hε hsmall u v huv)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (norm_nonneg u) (norm_nonneg v))) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (add_nonneg (norm_nonneg u) (norm_nonneg v))) (norm_nonneg _)

end SteklovLean.Costa
