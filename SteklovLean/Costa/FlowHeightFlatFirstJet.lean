module

public import SteklovLean.Costa.FlowHeightFlat

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1200000

def costaHeightFlatLinear (r : ℝ) : CostaGTPlane →L[ℝ] ℂ :=
  r • equivRealProdCLM.symm.toContinuousLinearMap

theorem costaHeightFlatChart_dist (p : ℂ) (r : ℝ) (y z : CostaGTPlane) :
    dist (costaHeightFlatChart p r y) (costaHeightFlatChart p r z) ≤
      ‖costaHeightFlatLinear r‖ * dist y z := by
  change dist (p + costaHeightFlatLinear r y) (p + costaHeightFlatLinear r z) ≤ _
  rw [dist_add_left]
  rw [dist_eq_norm,dist_eq_norm, ← map_sub]
  exact (costaHeightFlatLinear r).le_opNorm (y-z)

theorem costaHeightFlatChart_fderiv (p : ℂ) (r : ℝ) (w : ℂ → ℝ)
    (z : CostaGTPlane) (hw : DifferentiableAt ℝ w (costaHeightFlatChart p r z)) :
    fderiv ℝ (w ∘ costaHeightFlatChart p r) z =
      (fderiv ℝ w (costaHeightFlatChart p r z)).comp (costaHeightFlatLinear r) := by
  have hφ : costaHeightFlatChart p r = fun z => p + costaHeightFlatLinear r z := rfl
  rw [hφ]
  change fderiv ℝ (w ∘ ((fun _ : CostaGTPlane => p) + (costaHeightFlatLinear r : CostaGTPlane → ℂ))) z = _
  rw [fderiv_comp z (by simpa [hφ] using hw) ((differentiableAt_const p).add (costaHeightFlatLinear r).differentiableAt),
    fderiv_add (differentiableAt_const p) (costaHeightFlatLinear r).differentiableAt]
  simp


theorem costaHeightFlatChart_gradient_control (p : ℂ) (r : ℝ) (w : ℂ → ℝ)
    (s : Set CostaGTPlane) (M L α : ℝ) (hL : 0 ≤ L) (hα : 0 ≤ α)
    (hd : ∀ z ∈ s, DifferentiableAt ℝ w (costaHeightFlatChart p r z))
    (hm : ∀ z ∈ s, ‖fderiv ℝ w (costaHeightFlatChart p r z)‖ ≤ M)
    (hh : ∀ y ∈ s, ∀ z ∈ s,
      dist (fderiv ℝ w (costaHeightFlatChart p r y))
        (fderiv ℝ w (costaHeightFlatChart p r z)) ≤
          L * dist (costaHeightFlatChart p r y) (costaHeightFlatChart p r z) ^ α) :
    (∀ z ∈ s, ‖fderiv ℝ (w ∘ costaHeightFlatChart p r) z‖ ≤
      M * ‖costaHeightFlatLinear r‖) ∧
    ∀ y ∈ s, ∀ z ∈ s,
      dist (fderiv ℝ (w ∘ costaHeightFlatChart p r) y)
        (fderiv ℝ (w ∘ costaHeightFlatChart p r) z) ≤
      (L * ‖costaHeightFlatLinear r‖ ^ α * ‖costaHeightFlatLinear r‖) * dist y z ^ α := by
  constructor
  · intro z hz
    rw [costaHeightFlatChart_fderiv p r w z (hd z hz)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hm z hz) (norm_nonneg _))
  · intro y hy z hz
    rw [costaHeightFlatChart_fderiv p r w y (hd y hy),
      costaHeightFlatChart_fderiv p r w z (hd z hz), dist_eq_norm,
      ← ContinuousLinearMap.sub_comp]
    have hv := hh y hy z hz
    rw [dist_eq_norm] at hv
    have hs := Real.rpow_le_rpow dist_nonneg (costaHeightFlatChart_dist p r y z) hα
    rw [Real.mul_rpow (norm_nonneg _) dist_nonneg] at hs
    calc
      ‖(fderiv ℝ w (costaHeightFlatChart p r y) -
          fderiv ℝ w (costaHeightFlatChart p r z)).comp (costaHeightFlatLinear r)‖ ≤
          ‖fderiv ℝ w (costaHeightFlatChart p r y) -
          fderiv ℝ w (costaHeightFlatChart p r z)‖ * ‖costaHeightFlatLinear r‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (L * (‖costaHeightFlatLinear r‖ ^ α * dist y z ^ α)) * ‖costaHeightFlatLinear r‖ :=
        mul_le_mul_of_nonneg_right (hv.trans (mul_le_mul_of_nonneg_left hs hL)) (norm_nonneg _)
      _ = _ := by ring

end SteklovLean.Costa
