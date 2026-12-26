module

public import SteklovLean.Costa.FlowHeightCutoffHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Metric
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1200000

theorem costaHolderOnWith_of_dist_bound {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (s : Set X) (α : ℝ≥0) (C : ℝ) (f : X → Y)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (α:ℝ)) :
    HolderOnWith C.toNNReal α f s := by
  intro x hx y hy
  have hh := (h x hx y hy).trans (mul_le_mul_of_nonneg_right
    (Real.le_coe_toNNReal C) (Real.rpow_nonneg dist_nonneg _))
  rw [edist_dist,edist_dist]
  simpa only [ENNReal.ofReal_mul C.toNNReal.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist x y) α.coe_nonneg]
    using ENNReal.ofReal_le_ofReal hh

theorem costaGTOuterHalfSquare_diameter :
    ∀ x ∈ costaGTOuterHalfSquare, ∀ y ∈ costaGTOuterHalfSquare, dist x y ≤ 1 := by
  intro x hx y hy
  obtain ⟨⟨hx1,hx2⟩,hx3,hx4⟩ := hx
  obtain ⟨⟨hy1,hy2⟩,hy3,hy4⟩ := hy
  rw [dist_eq_norm,Prod.norm_def]
  simp only [Prod.fst_sub,Prod.snd_sub]
  apply max_le
  · rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  · rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith

theorem costaGTOuterHalfSquare_lipschitz_holder {Y : Type*} [PseudoMetricSpace Y]
    (α : ℝ≥0) (hα : α ≤ 1) (C : ℝ) (f : CostaGTPlane → Y)
    (h : ∀ x ∈ costaGTOuterHalfSquare, ∀ y ∈ costaGTOuterHalfSquare,
      dist (f x) (f y) ≤ C * dist x y) :
    HolderOnWith C.toNNReal α f costaGTOuterHalfSquare := by
  have h1 : HolderOnWith C.toNNReal 1 f costaGTOuterHalfSquare := by
    apply costaHolderOnWith_of_dist_bound
    intro x hx y hy
    simpa using h x hx y hy
  have hdiam : ∀ x ∈ costaGTOuterHalfSquare, ∀ y ∈ costaGTOuterHalfSquare,
      edist x y ≤ ((1 : ℝ≥0) : ENNReal) := by
    intro x hx y hy
    rw [edist_dist]
    simpa using ENNReal.ofReal_le_ofReal (costaGTOuterHalfSquare_diameter x hx y hy)
  simpa using HolderOnWith.of_le (D := 1) hdiam h1 hα

theorem costaHeightCutoff_uniform_of_real_estimates (M K α : ℝ≥0) (hα : α ≤ 1) :
    ∃ B C : ℝ≥0, ∀ (q : CostaGTPlane → ℝ × ℝ × ℝ) (w F : CostaGTPlane → ℝ),
      let S := costaGTOuterHalfSquare
      let P := costaGTFlatOperator (fun y => (q y).1) (fun y => (q y).2.1)
        (fun y => (q y).2.2) 0 0 0
      (∀ z ∈ S, ContDiffAt ℝ 2 w z ∧ P w z = F z) →
      (∀ z ∈ S, ‖z‖ ≤ M ∧ ‖q z‖ ≤ M ∧ ‖F z‖ ≤ M ∧
        ‖w z‖ ≤ M ∧ ‖fderiv ℝ w z‖ ≤ M) →
      (∀ x ∈ S, ∀ y ∈ S, dist (q x) (q y) ≤ K * dist x y) →
      (∀ x ∈ S, ∀ y ∈ S, dist (F x) (F y) ≤ K * dist x y ^ (α:ℝ)) →
      (∀ x ∈ S, ∀ y ∈ S, dist (w x) (w y) ≤ K * dist x y) →
      (∀ x ∈ S, ∀ y ∈ S, dist (fderiv ℝ w x) (fderiv ℝ w y) ≤ K * dist x y ^ (α:ℝ)) →
      let v := fun z => costaHeightCutoff z * w z
      (∀ z ∈ S, ‖P v z‖ ≤ B) ∧ HolderOnWith C α (P v) S ∧
      ∀ t : ℝ, fderiv ℝ v (t,0) (0,1) + v (t,0) = 0 := by
  let K' := max 1 K
  obtain ⟨B,C,h⟩ := costaHeightCutoff_uniform_of_component_bounds M K' α
  refine ⟨B,C,?_⟩
  intro q w F S P he hb hq hF hw hg v
  have hK : (K:ℝ) ≤ K' := by exact_mod_cast le_max_right (1:ℝ≥0) K
  apply h q w F he hb
  all_goals rw [← (Real.toNNReal_coe : (K':ℝ).toNNReal = K')]
  · apply costaGTOuterHalfSquare_lipschitz_holder α hα K'
    intro x hx y hy
    simpa using mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ K' by exact_mod_cast le_max_left (1:ℝ≥0) K) (dist_nonneg : 0 ≤ dist x y)
  · apply costaGTOuterHalfSquare_lipschitz_holder α hα K'
    intro x hx y hy
    exact (hq x hx y hy).trans (mul_le_mul_of_nonneg_right hK dist_nonneg)
  · apply costaHolderOnWith_of_dist_bound
    intro x hx y hy
    exact (hF x hx y hy).trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg dist_nonneg _))
  · apply costaGTOuterHalfSquare_lipschitz_holder α hα K'
    intro x hx y hy
    exact (hw x hx y hy).trans (mul_le_mul_of_nonneg_right hK dist_nonneg)
  · apply costaHolderOnWith_of_dist_bound
    intro x hx y hy
    exact (hg x hx y hy).trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg dist_nonneg _))

end SteklovLean.Costa
