module

public import SteklovLean.Costa.ActualGTArticlePairWeight
public import SteklovLean.Costa.ArticleWeightLipschitz
public import SteklovLean.Costa.FlowSaddleDilation

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Metric Set CostaChallenge
open scoped NNReal
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000

variable (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
local notation "X" => CostaPhysicalHoleWeightedSource H ε hε α
local notation "Ω" => CostaPhysicalHoleCarrier ε
local notation "W" => costaPhysicalHoleWeight H ε
local notation "J" => costaCarrierTimeJet H ε hε α

lemma scaledNorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (a : E) :
    ‖r • a‖ = ‖r‖ * ‖a‖ := norm_smul r a

theorem costaCarrierTimeJet_sub (u v : X) (x : Ω) :
    J (u-v) x = J u x - J v x := by
  have he (a : X) : J a x = (W x * a.val.1 x, a.val.2.1 x,
      scaledLocalHolderToContinuous α W (costaPhysicalHoleWeight_pos H ε hε) a.val.2.2 x) :=
    Prod.ext (costaPhysicalHoleWeightedSourceValue_apply H ε hε α a _) rfl
  rw [he,he,he]
  refine Prod.ext (mul_sub _ _ _) (Prod.ext rfl ?_)
  exact congrArg (fun f : C(Ω, ℂ →L[ℝ] ℂ →L[ℝ] ℝ) => f x)
    (map_sub (scaledLocalHolderToContinuous α W (costaPhysicalHoleWeight_pos H ε hε))
      u.val.2.2 v.val.2.2)

theorem costaCarrierTimeJet_scaled_bound (u : X) (p x : Ω)
    (hx : x ∈ ball p (W p / (8 * Real.pi))) :
    ‖costaSaddleJet (W p) (J u x)‖ ≤
      (2 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap H) : ℝ)) * ‖u‖ := by
  let L : ℝ := nnHolderNorm 1 (costaArticleSaddleWeightCMap H)
  have hl : 0 ≤ L := NNReal.coe_nonneg _
  have hp := costaPhysicalHoleWeight_pos H ε hε p
  have hd : dist x p ≤ W p := (mem_ball.mp hx).le.trans
    (div_le_self hp.le (by linarith [Real.pi_gt_three]))
  have hw : W x ≤ (2+L)*W p := by
    have h := (costaPhysicalHoleWeight_lipschitzWith H ε).dist_le_mul x p
    rw [Real.dist_eq] at h
    linarith [(le_abs_self _).trans h,mul_le_mul_of_nonneg_left hd hl]
  have hw' := costaPhysicalHole_weight_le_two_of_article_holder_ball H ε hε p x hx
  change max ‖(J u x).1 / W p‖ (max ‖(J u x).2.1‖ ‖W p • (J u x).2.2‖) ≤ (2+L)*‖u‖
  rw [norm_div,Real.norm_of_nonneg hp.le,scaledNorm (W p) (J u x).2.2,Real.norm_of_nonneg hp.le]
  refine max_le ((div_le_iff₀ hp).mpr ?_) (max_le ?_ ?_)
  · exact (costaPhysicalHoleWeightedSourceValue_norm_le H ε hε α u x).trans
      ((mul_le_mul_of_nonneg_right hw (norm_nonneg u)).trans (by ring_nf; exact le_rfl))
  · exact (costaPhysicalHoleWeightedSource_gradient_norm_le H ε hε α u x).trans
      (le_mul_of_one_le_left (norm_nonneg u) (by linarith))
  · have hh : W x * ‖(J u x).2.2‖ ≤ ‖u‖ :=
      costaPhysicalHoleWeightedSource_weighted_hessian_norm_le H ε hε α u x
    exact (mul_le_mul_of_nonneg_right hw' (norm_nonneg (J u x).2.2)).trans
      (by rw [mul_assoc]; exact mul_le_mul (le_add_of_nonneg_right hl) hh (mul_nonneg (costaPhysicalHoleWeight_pos H ε hε x).le (norm_nonneg _)) (by positivity))

theorem costaCarrierTimeJet_scaled_hessian (u : X) (p x y : Ω)
    (hx : x ∈ ball p (W p / (8 * Real.pi))) (hy : y ∈ ball p (W p / (8 * Real.pi))) :
    ‖(costaSaddleJet (W p) (J u x)).2.2 - (costaSaddleJet (W p) (J u y)).2.2‖ ≤
      ‖u‖ * (dist x y / W p) ^ (α : ℝ) := by
  have hp := costaPhysicalHoleWeight_pos H ε hε p
  by_cases he : x = y
  · have hzero {E : Type} [NormedAddCommGroup E] (A : E) : ‖A - A‖ = 0 := by simp
    rw [he,hzero (E := ℂ →L[ℝ] ℂ →L[ℝ] ℝ) _]
    positivity
  let t : LocalWeightedHolderPairs Ω (fun a => W a / (8 * Real.pi)) :=
    ⟨(p,x,y),he,hx,hy⟩
  have h := ((weightedOpenC2Graph_norm_iff α W (costaPhysicalHoleWeight_pos H ε hε)
    _ (costaPhysicalHoleInteriorReading ε) u ‖u‖ (norm_nonneg u)).mp le_rfl).2.2.2 t
  rw [localWeightedHolderDifference_norm _ _ _ (fun a =>
    Real.rpow_nonneg (costaPhysicalHoleWeight_pos H ε hε a).le _)] at h
  have hh : W p ^ (1+(α : ℝ)) * ‖(J u x).2.2 - (J u y).2.2‖ ≤ ‖u‖ * dist x y ^ (α : ℝ) :=
    (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr he) _)).mp h
  change ‖W p • (J u x).2.2 - W p • (J u y).2.2‖ ≤ _
  rw [← smul_sub (W p) (J u x).2.2 (J u y).2.2,scaledNorm (W p) ((J u x).2.2 - (J u y).2.2),Real.norm_of_nonneg hp.le,Real.div_rpow dist_nonneg hp.le,
    ← mul_div_assoc,le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
  rw [Real.rpow_add hp,Real.rpow_one] at hh
  exact (by rwa [mul_right_comm])

end SteklovLean.Costa
