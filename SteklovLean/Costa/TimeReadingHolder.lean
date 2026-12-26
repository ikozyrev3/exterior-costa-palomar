module

public import SteklovLean.Costa.C2HolderClass
public import SteklovLean.Costa.FlowWeightedJet

@[expose] public section

/-!
# The Hessian of a weighted source is locally Hölder in the time coordinate
-/

noncomputable section
namespace SteklovLean.Costa
open Metric Set Filter Topology
open scoped NNReal ContDiff
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1800000

theorem dist_le_div_mul {V : Type*} [NormedAddCommGroup V] {a b : V} {w N t : ℝ} (hw : 0 < w)
    (h : w * ‖a - b‖ ≤ N * t) : dist a b ≤ N / w * t := by
  rw [dist_eq_norm,div_mul_eq_mul_div,le_div_iff₀ hw,mul_comm]
  exact h

theorem costaTimeReading_c2Germ (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (x : costaPhysicalHoleInteriorLift ε) :
    C2Germ α (costaTimeReading H ε hε α u) x.val := by
  let P := costaPhysicalHoleInteriorReading ε
  let W := costaPhysicalHoleWeight H ε
  have hw : 0 < W (P x) := costaPhysicalHoleWeight_pos H ε hε _
  have hW : 0 < W (P x) ^ (1+(α:ℝ)) := Real.rpow_pos_of_pos hw _
  let δ := min (1/4) (W (P x) / (8 * Real.pi))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hd (y z : costaPhysicalHoleInteriorLift ε) (hy : y.val ∈ ball x.val δ)
      (hz : z.val ∈ ball x.val δ) : dist (P y) (P z) = dist y.val z.val :=
    costaTorusProjection_dist_eq_on_quarter_ball x.val
      (ball_subset_ball (min_le_left _ _) hy) (ball_subset_ball (min_le_left _ _) hz)
  have hb (y : costaPhysicalHoleInteriorLift ε) (hy : y.val ∈ ball x.val δ) :
      P y ∈ ball (P x) (W (P x) / (8 * Real.pi)) := by
    rw [mem_ball,hd y x hy (mem_ball_self hδ)]
    exact (mem_ball.mp hy).trans_le (min_le_right _ _)
  refine C2Germ.of_dist (S := costaPhysicalHoleInteriorLift ε ∩ ball x.val δ)
    (L := ‖u‖ / W (P x) ^ (1+(α:ℝ)))
    (inter_mem ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds x.property)
      (ball_mem_nhds _ hδ)) (by positivity) (fun y hy => ?_) (fun y hy z hz => ?_)
  · exact (costaPhysicalHoleWeightedSource_contDiffOn H ε hε α u).contDiffAt
      ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hy.1)
  · have h := costaTimeReading_hessian_pair H ε hε α u (P x) ⟨y,hy.1⟩ ⟨z,hz.1⟩
      (hb ⟨y,hy.1⟩ hy.2) (hb ⟨z,hz.1⟩ hz.2)
    have h1 := hd ⟨y,hy.1⟩ ⟨z,hz.1⟩ hy.2 hz.2
    change _ * _ ≤ ‖u‖ * dist (P ⟨y,hy.1⟩) (P ⟨z,hz.1⟩) ^ (α:ℝ) at h
    rw [h1] at h
    exact dist_le_div_mul (V := ℂ →L[ℝ] ℂ →L[ℝ] ℝ) hW h

end SteklovLean.Costa
