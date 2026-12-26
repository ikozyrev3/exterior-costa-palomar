module

public import SteklovLean.Costa.FlowHeightForcing

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Metric
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 800000

theorem costaHeightQuotient_first_derivative (u : ℂ → ℝ) (x a : ℂ) (h : ℝ)
    (hx : DifferentiableAt ℝ u x) (hy : DifferentiableAt ℝ u (x+a)) :
    fderiv ℝ (h⁻¹ • ((fun y => u (y+a)) - u)) x =
      h⁻¹ • (fderiv ℝ u (x+a) - fderiv ℝ u x) := by
  rw [fderiv_const_smul_field, Pi.smul_apply]
  congr 1
  rw [fderiv_sub (show DifferentiableAt ℝ (fun y => u (y+a)) x from
    hy.comp x (differentiableAt_id.add (differentiableAt_const a))) hx, fderiv_comp_add_right]

theorem costaHeightQuotient_value_bound (u : ℂ → ℝ) (x : ℂ) (r M : ℝ)
    (hr : 0 ≤ r) (hd : ∀ b ∈ closedBall (0:ℂ) r, DifferentiableAt ℝ u (x+b))
    (hm : ∀ b ∈ closedBall (0:ℂ) r, ‖fderiv ℝ u (x+b)‖ ≤ M)
    (a : ℂ) (h : ℝ) (ha : ‖a‖ ≤ r) (hh : ‖a‖ = |h|) (hn : h ≠ 0) :
    ‖(h⁻¹ • ((fun y => u (y+a)) - u)) x‖ ≤ M := by
  have hh' := (costaFrozenQuotient_bound (fun (_ : Unit) => u) (fun _ => ())
    {x} r M 0 1 hr (by simpa using hd) (by simpa using hm)
    (by simp) a h ha hh hn).1 x (by simp)
  simpa [costaFrozenQuotient, div_eq_mul_inv, mul_comm, abs_sub_comm] using hh'

end SteklovLean.Costa
