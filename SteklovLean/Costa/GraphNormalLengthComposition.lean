module

public import SteklovLean.Costa.GraphNormalLengthSmooth

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped ContDiff
set_option maxHeartbeats 2000000

/-- First-order Hölder bounds for the graph normal-length factor composed
with a differentiable slope, with all input bounds explicit. -/
theorem costaGraphNormalLengthInverse_comp_first_order
    (C : ℝ) (hC : 0 < C)
    (hboundF : ∀ r ∈ Icc (-(1:ℝ)) 1,
      ‖costaGraphNormalLengthInverse r‖ ≤ C ∧ ‖deriv costaGraphNormalLengthInverse r‖ ≤ C)
    (hLip : ∀ r ∈ Icc (-(1:ℝ)) 1, ∀ s ∈ Icc (-(1:ℝ)) 1,
      ‖deriv costaGraphNormalLengthInverse r - deriv costaGraphNormalLengthInverse s‖ ≤ C*‖r-s‖)
    (S : Set ℝ) (α M L H : ℝ) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (p dp : ℝ → ℝ)
    (hrange : ∀ x ∈ S, p x ∈ Icc (-(1:ℝ)) 1)
    (hderiv : ∀ x ∈ S, HasDerivAt p (dp x) x)
    (hbound : ∀ x ∈ S, |dp x| ≤ M)
    (hpHolder : ∀ x ∈ S, ∀ y ∈ S, |p x-p y| ≤ L*|x-y|^α)
    (hdHolder : ∀ x ∈ S, ∀ y ∈ S, |dp x-dp y| ≤ H*|x-y|^α) :
    (∀ x ∈ S, HasDerivAt (fun x => costaGraphNormalLengthInverse (p x))
        (deriv costaGraphNormalLengthInverse (p x)*dp x) x) ∧
      (∀ x ∈ S, |deriv costaGraphNormalLengthInverse (p x)*dp x| ≤ C*M) ∧
      ∀ x ∈ S, ∀ y ∈ S,
        |deriv costaGraphNormalLengthInverse (p x)*dp x -
          deriv costaGraphNormalLengthInverse (p y)*dp y| ≤
            (C*H+M*C*L)*|x-y|^α := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact ((costaGraphNormalLengthInverse_smooth.differentiable (by norm_num))
      (p x)).hasDerivAt.comp x (hderiv x hx)
  · intro x hx
    rw [abs_mul]
    have hh := (hboundF (p x) (hrange x hx)).2
    rw [Real.norm_eq_abs] at hh
    exact mul_le_mul hh (hbound x hx) (abs_nonneg _) hC.le
  · intro x hx y hy
    let a := deriv costaGraphNormalLengthInverse (p x)
    let b := deriv costaGraphNormalLengthInverse (p y)
    let d := |x-y|^α
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hb : |b| ≤ C := by
      have hh := (hboundF (p y) (hrange y hy)).2
      simpa [b,Real.norm_eq_abs] using hh
    have hab : |a-b| ≤ C*L*d := by
      have hh := hLip (p x) (hrange x hx) (p y) (hrange y hy)
      rw [Real.norm_eq_abs,Real.norm_eq_abs] at hh
      calc
        |a-b| ≤ C*|p x-p y| := by simpa [a,b] using hh
        _ ≤ C*(L*d) := mul_le_mul_of_nonneg_left (hpHolder x hx y hy) hC.le
        _ = C*L*d := by ring
    have hid : a*dp x - b*dp y = (a-b)*dp x + b*(dp x-dp y) := by ring
    change |a*dp x-b*dp y| ≤ (C*H+M*C*L)*d
    rw [hid]
    calc
      _ ≤ |(a-b)*dp x|+|b*(dp x-dp y)| := abs_add_le _ _
      _ = |a-b| * |dp x| + |b| * |dp x-dp y| := by rw [abs_mul,abs_mul]
      _ ≤ (C*L*d)*M+C*(H*d) := by
        have hleft := mul_le_mul hab (hbound x hx) (abs_nonneg (dp x))
          (show 0 ≤ C*L*d by positivity)
        have hright := mul_le_mul hb (hdHolder x hx y hy) (abs_nonneg (dp x-dp y)) hC.le
        exact add_le_add hleft hright
      _ = (C*H+M*C*L)*d := by ring

end SteklovLean.Costa
