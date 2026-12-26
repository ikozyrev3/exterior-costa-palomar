module

public import SteklovLean.Costa.FlowHeightCutoff

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Metric
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1200000

theorem costaHolderOnWith_prod {X Y Z : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] [PseudoEMetricSpace Z] (s : Set X) (α A B : ℝ≥0)
    (f : X → Y) (g : X → Z)
    (hf : HolderOnWith A α f s) (hg : HolderOnWith B α g s) :
    HolderOnWith (max A B) α (fun x => (f x,g x)) s := by
  intro x hx y hy
  rw [Prod.edist_eq]
  apply max_le
  · exact (hf x hx y hy).trans (mul_le_mul_left
      (by exact_mod_cast le_max_left A B) _)
  · exact (hg x hx y hy).trans (mul_le_mul_left
      (by exact_mod_cast le_max_right A B) _)

theorem costaHeightCutoff_input_holder (s : Set CostaGTPlane) (α K : ℝ≥0)
    (q : CostaGTPlane → ℝ × ℝ × ℝ) (F w : CostaGTPlane → ℝ)
    (hq : HolderOnWith K α q s) (hF : HolderOnWith K α F s)
    (hw : HolderOnWith K α w s)
    (hg : HolderOnWith K α (fderiv ℝ w) s)
    (hi : HolderOnWith K α (fun z : CostaGTPlane => z) s) :
    HolderOnWith K α (fun z => (z,q z,F z,w z,fderiv ℝ w z)) s := by
  have h1 : HolderOnWith K α (fun z => (w z,fderiv ℝ w z)) s := by
    simpa using costaHolderOnWith_prod s α K K _ _ hw hg
  have h2 : HolderOnWith K α (fun z => (F z,w z,fderiv ℝ w z)) s := by
    simpa using costaHolderOnWith_prod s α K K _ _ hF h1
  have h3 : HolderOnWith K α (fun z => (q z,F z,w z,fderiv ℝ w z)) s := by
    simpa using costaHolderOnWith_prod s α K K _ _ hq h2
  simpa using costaHolderOnWith_prod s α K K _ _ hi h3

theorem costaHeightCutoff_input_bound (q : CostaGTPlane → ℝ × ℝ × ℝ)
    (F w : CostaGTPlane → ℝ) (z : CostaGTPlane) (M : ℝ)
    (hz : ‖z‖ ≤ M) (hq : ‖q z‖ ≤ M) (hF : ‖F z‖ ≤ M)
    (hw : ‖w z‖ ≤ M) (hg : ‖fderiv ℝ w z‖ ≤ M) :
    ‖(z,q z,F z,w z,fderiv ℝ w z)‖ ≤ M := by
  simp only [Prod.norm_def]
  exact max_le hz (max_le hq (max_le hF (max_le hw hg)))

theorem costaHeightCutoff_uniform_of_component_bounds (M K α : ℝ≥0) :
    ∃ B C : ℝ≥0, ∀ (q : CostaGTPlane → ℝ × ℝ × ℝ)
      (w F : CostaGTPlane → ℝ),
      let S := costaGTOuterHalfSquare
      let P := costaGTFlatOperator (fun y => (q y).1) (fun y => (q y).2.1)
        (fun y => (q y).2.2) 0 0 0
      (∀ z ∈ S, ContDiffAt ℝ 2 w z ∧ P w z = F z) →
      (∀ z ∈ S, ‖z‖ ≤ M ∧ ‖q z‖ ≤ M ∧ ‖F z‖ ≤ M ∧
        ‖w z‖ ≤ M ∧ ‖fderiv ℝ w z‖ ≤ M) →
      HolderOnWith K α (fun z : CostaGTPlane => z) S →
      HolderOnWith K α q S → HolderOnWith K α F S → HolderOnWith K α w S →
      HolderOnWith K α (fderiv ℝ w) S →
      let v := fun z => costaHeightCutoff z * w z
      (∀ z ∈ S, ‖P v z‖ ≤ B) ∧ HolderOnWith C α (P v) S ∧
      ∀ t : ℝ, fderiv ℝ v (t,0) (0,1) + v (t,0) = 0 := by
  obtain ⟨B,C,h⟩ := costaHeightCutoff_uniform_operator M K α
  refine ⟨B,C,?_⟩
  intro q w F S P he hb hi hq hF hw hg v
  apply h q w F he
  · intro z hz
    obtain ⟨h1,h2,h3,h4,h5⟩ := hb z hz
    exact costaHeightCutoff_input_bound q F w z M h1 h2 h3 h4 h5
  · exact costaHeightCutoff_input_holder S α K q F w hq hF hw hg hi

end SteklovLean.Costa
