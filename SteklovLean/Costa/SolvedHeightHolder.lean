module

public import SteklovLean.Costa.SolvedHeightLimit
public import SteklovLean.Costa.UniformInteriorChart

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Metric Filter Set CostaChallenge Topology
open scoped NNReal ContDiff
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

theorem costaSolved_height_holder {H : HoffmanMeeks1985CostaEmbeddedness}
    {D : CostaBackground} {M : ℝ} {α : ℝ≥0} {v : ℝ → CostaSquareTorus → ℝ}
    (hl : α ≤ 1)
    (hv : ∀ᶠ s in 𝓝[>] (0:ℝ), costaSolvedDisplacement H D α M s (v s))
    {z : ℂ} (hz : z ∈ costaLimitDomain) :
    ∃ U ∈ 𝓝 z, ∃ L : ℝ≥0, ∀ᶠ s in 𝓝[>] (0:ℝ),
      CostaHolderBound α L (costaTimeJet (v s ∘ costaSquareProjection)) U := by
  let w := costaArticleSaddleWeight H ∘ costaTorusProjection
  have hw : 0 < w z := costaArticleSaddleWeight_pos H _ (costaLimitDomain_regular hz).2
  let c := w z / 2
  have hc : 0 < c := half_pos hw
  have hwc : Continuous w :=
    (costaArticleSaddleWeight_continuous H).comp isCoveringMap_costaTorusProjection.continuous
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp (costaLimit_interior hz)
  have hn : B ∩ {y | c < w y} ∩ ball z (1/4) ∩ ball z (w z / (8 * Real.pi)) ∈ 𝓝 z :=
    inter_mem (inter_mem (inter_mem hB (hwc.continuousAt (lt_mem_nhds (half_lt_self hw))))
      (ball_mem_nhds _ (by norm_num))) (ball_mem_nhds _ (by positivity))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hn
  let K := max (1/c) (1/c^(1+(α:ℝ)))
  have hk : 0 < K := lt_max_of_lt_left (by positivity)
  refine ⟨ball z r,ball_mem_nhds _ hr,K.toNNReal,?_⟩
  have ht : Tendsto (fun s : ℝ => M*s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hid.const_mul M
  filter_upwards [hv,hA,ht.eventually (gt_mem_nhds zero_lt_one)] with s hsol ha hsmall
  obtain ⟨e,he,u,hu,_,heq⟩ := hsol
  rw [heq]
  subst s
  have hu1 := ((costaPhysicalHoleWeightedArticleSize_comparison H e.val e.property.1 α
    u.val).1.trans hu).trans hsmall.le
  have hi : ball z r ⊆ costaPhysicalHoleInteriorLift e.val := fun y hy =>
    (hAB (show (e.val,y) ∈ A ×ˢ B from ⟨ha,(hs hy).1.1.1⟩)).1
  let P := costaPhysicalHoleInteriorReading e.val
  let W := costaPhysicalHoleWeight H e.val
  let p := P ⟨z,hi (mem_ball_self hr)⟩
  have hlow (y : costaPhysicalHoleInteriorLift e.val) (hy : y.val ∈ ball z r) :
      c ≤ W (P y) := le_of_lt (show c < w y.val from (hs hy).1.1.2)
  have hball (y : costaPhysicalHoleInteriorLift e.val) (hy : y.val ∈ ball z r) :
      P y ∈ ball p (W p / (8 * Real.pi)) := by
    change dist (costaTorusProjection y.val) (costaTorusProjection z) < w z / (8 * Real.pi)
    rw [costaTorusProjection_dist_eq_on_quarter_ball z (hs hy).1.2 (mem_ball_self (by norm_num))]
    exact (hs hy).2
  have hd : ‖u.val‖ / c ≤ K :=
    (div_le_div_of_nonneg_right hu1 hc.le).trans (le_max_left _ _)
  refine CostaHolderBound.congr (f := costaTimeJet (costaTimeReading H e.val e.property.1 α u.val))
    ⟨fun y hy => (costaTimeReading_bound H e.val e.property.1 α u.val ⟨y,hi hy⟩ c hc
      (hlow _ hy)).trans (hd.trans (Real.le_coe_toNNReal _)),?_⟩
    (fun y hy => (costaTimeJet_germ (costaWeightedValue_germ H e.val e.property.1 α u.val
      (hi hy))).symm)
  apply costaHolderOnWith_of_dist_bound
  intro x hx y hy
  rw [dist_eq_norm (costaTimeJet (costaTimeReading H e.val e.property.1 α u.val) x)
    (costaTimeJet (costaTimeReading H e.val e.property.1 α u.val) y)]
  let X : costaPhysicalHoleInteriorLift e.val := ⟨x,hi hx⟩
  let Y : costaPhysicalHoleInteriorLift e.val := ⟨y,hi hy⟩
  have hdxy := costaPatch_distance α hl X Y (hs hx).1.2 (hs hy).1.2
  have he := costaTimeReading_pair H e.val e.property.1 α u.val p _ (convex_ball z r)
    hi c hc hlow X Y hx hy (hball _ hx) (hball _ hy)
  have he' : dist (P X) (P Y) = dist x y :=
    costaTorusProjection_dist_eq_on_quarter_ball z (hs hx).1.2 (hs hy).1.2
  rw [← he']
  refine he.trans (max_le (mul_le_mul hd hdxy (norm_nonneg _) hk.le) ?_)
  have hp : c ≤ W p := (half_lt_self hw).le
  have hpow := Real.rpow_le_rpow hc.le hp (show 0 ≤ 1+(α:ℝ) by positivity)
  rw [mul_comm ‖u.val‖,mul_div_assoc,mul_comm K]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg dist_nonneg _)
  exact ((div_le_div_of_nonneg_right hu1 ((Real.rpow_pos_of_pos hc _).le.trans hpow)).trans
    (one_div_le_one_div_of_le (by positivity) hpow)).trans (le_max_right _ _)

end SteklovLean.Costa
