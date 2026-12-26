module

public import SteklovLean.Costa.FlowHeightFlat
public import SteklovLean.Costa.FlowLinearDifference

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000

theorem costaLinearFlatChart_difference_equation (q : ℂ → ℝ × ℝ × ℝ) (F w : ℂ → ℝ)
    (p a : ℂ) (r h : ℝ) (hr : r ≠ 0) (z : CostaGTPlane)
    (he : ∀ y ∈ ({costaHeightFlatChart p r z,costaHeightFlatChart p r z+a} : Set ℂ),
      ContDiffAt ℝ 2 w y ∧
      costaLinearOperator q F y (fderiv ℝ (fderiv ℝ w) y) = 0) :
    let φ := costaHeightFlatChart p r
    let Q := fun y => q (φ y + a)
    let d := h⁻¹ • ((fun y => w (y+a)) - w)
    costaGTFlatOperator (fun y => (Q y).1) (fun y => (Q y).2.1) (fun y => (Q y).2.2)
      0 0 0 (d ∘ φ) z = r^2 * costaLinearDifferenceForcing q F w a h (φ z) := by
  intro φ Q d
  have hd : costaLinearPrincipal (q (φ z+a)) (fderiv ℝ (fderiv ℝ d) (φ z)) =
      costaLinearDifferenceForcing q F w a h (φ z) :=
    costaLinear_difference_equation q F w (φ z) a h he
  have h1 : equivRealProdCLM.symm (1,0) = 1 := by rfl
  have hi : equivRealProdCLM.symm (0,1) = I := by rfl
  rw [← hd]
  simp only [costaGTFlatOperator,Q,φ,costaLinearPrincipal,
    costaHeightFlatChart_hessian p r hr,h1,hi,Pi.zero_apply,zero_mul,add_zero]
  ring


end SteklovLean.Costa
