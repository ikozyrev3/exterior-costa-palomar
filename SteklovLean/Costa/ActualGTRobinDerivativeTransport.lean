module

public import SteklovLean.Costa.CanonicalArclengthDerivative

@[expose] public section

/-! Exact scale cancellation for pulling a physical arclength derivative back
to the flat article coordinate on a Costa boundary chart. The hypotheses keep
the curve speed and its Holder modulus separate from the global Z data so the
geometric chart adapter must prove both. -/

noncomputable section
namespace SteklovLean.Costa

open Set Manifold Bundle
open scoped NNReal ContDiff Manifold Bundle

/-- If a boundary datum is read along a curve whose physical speed is
`O(epsilon)`, then the global epsilon-scaled arclength derivative controls
the flat-coordinate derivative. A Holder bound for the speed and the
epsilon-scaled Holder bound for the pulled-back arclength derivative give the
corresponding Holder bound for the flat-coordinate derivative. This is the
product-rule scale cancellation needed for the Robin part of the local GT
problem; the hypotheses are stated for the actual boundary curve explicitly. -/
theorem costaScaledBoundaryDerivative_product_bound
    {X : Type*} (I : Set ℝ) (α : ℝ≥0) (ε N A L H : ℝ)
    (hε : 0 < ε) (hN : 0 ≤ N) (hA : 0 ≤ A)
    (D : X → ℝ) (q : ℝ → X) (speed : ℝ → ℝ) (b : ℝ → ℝ)
    (hDsup : ∀ x ∈ I, ε * |D (q x)| ≤ N)
    (hDholder : ∀ x ∈ I, ∀ y ∈ I,
      ε * |D (q x) - D (q y)| ≤ A * |x - y| ^ (α : ℝ))
    (hspeed : ∀ x ∈ I, |speed x| ≤ L * ε)
    (hspeedHolder : ∀ x ∈ I, ∀ y ∈ I,
      |speed x - speed y| ≤ H * ε * |x - y| ^ (α : ℝ))
    (hchain : ∀ x ∈ I, deriv b x = D (q x) * speed x) :
    (∀ x ∈ I, |deriv b x| ≤ L * N) ∧
    (∀ x ∈ I, ∀ y ∈ I,
      |deriv b x - deriv b y| ≤ (L * A + N * H) *
        |x - y| ^ (α : ℝ)) := by
  constructor
  · intro x hx
    have hprod : ε * (|D (q x)| * |speed x|) ≤ ε * (N * L) := by
      calc
        ε * (|D (q x)| * |speed x|) =
            (ε * |D (q x)|) * |speed x| := by ring
        _ ≤ N * |speed x| := mul_le_mul_of_nonneg_right (hDsup x hx)
          (abs_nonneg _)
        _ ≤ N * (L * ε) := mul_le_mul_of_nonneg_left (hspeed x hx) hN
        _ = ε * (N * L) := by ring
    have habs : |deriv b x| = |D (q x)| * |speed x| := by
      rw [hchain x hx, abs_mul]
    rw [habs]
    have := le_of_mul_le_mul_left hprod hε
    simpa [mul_comm] using this
  · intro x hx y hy
    let d : ℝ := |x - y| ^ (α : ℝ)
    have hd : 0 ≤ d := by
      dsimp [d]
      exact Real.rpow_nonneg (abs_nonneg _) _
    have hfirst : |D (q x) - D (q y)| * |speed x| ≤ A * L * d := by
      have hprod : ε * (|D (q x) - D (q y)| * |speed x|) ≤
          ε * (A * L * d) := by
        calc
          ε * (|D (q x) - D (q y)| * |speed x|) =
              (ε * |D (q x) - D (q y)|) * |speed x| := by ring
          _ ≤ (A * d) * |speed x| :=
            mul_le_mul_of_nonneg_right (hDholder x hx y hy) (abs_nonneg _)
          _ ≤ (A * d) * (L * ε) :=
            mul_le_mul_of_nonneg_left (hspeed x hx) (mul_nonneg hA hd)
          _ = ε * (A * L * d) := by ring
      have hcancel := le_of_mul_le_mul_left hprod hε
      simpa [d, mul_assoc, mul_left_comm, mul_comm] using hcancel
    have hsecond : |D (q y)| * |speed x - speed y| ≤ N * H * d := by
      have hprod : ε * (|D (q y)| * |speed x - speed y|) ≤
          ε * (N * H * d) := by
        calc
          ε * (|D (q y)| * |speed x - speed y|) =
              (ε * |D (q y)|) * |speed x - speed y| := by ring
          _ ≤ N * |speed x - speed y| :=
            mul_le_mul_of_nonneg_right (hDsup y hy) (abs_nonneg _)
          _ ≤ N * (H * ε * d) :=
            mul_le_mul_of_nonneg_left (by simpa [d] using hspeedHolder x hx y hy) hN
          _ = ε * (N * H * d) := by ring
      have hcancel := le_of_mul_le_mul_left hprod hε
      simpa [d, mul_assoc, mul_left_comm, mul_comm] using hcancel
    have hfactor : D (q x) * speed x - D (q y) * speed y =
        (D (q x) - D (q y)) * speed x +
          D (q y) * (speed x - speed y) := by ring
    have htriangle :
        |D (q x) * speed x - D (q y) * speed y| ≤
          |D (q x) - D (q y)| * |speed x| +
            |D (q y)| * |speed x - speed y| := by
      calc
        _ = |(D (q x) - D (q y)) * speed x +
            D (q y) * (speed x - speed y)| := congrArg abs hfactor
        _ ≤ |(D (q x) - D (q y)) * speed x| +
            |D (q y) * (speed x - speed y)| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul]
    have hchainx := hchain x hx
    have hchainy := hchain y hy
    rw [hchainx, hchainy]
    calc
      |D (q x) * speed x - D (q y) * speed y| ≤ A * L * d + N * H * d :=
        htriangle.trans (add_le_add hfirst hsecond)
      _ = (L * A + N * H) * |x - y| ^ (α : ℝ) := by
        dsimp [d]
        ring

/-- Costa specialization of the scaled product estimate. Here `D` is the
actual signed derivative in the induced flat boundary metric, while `q` is a
curve in the true physical-hole frontier. The chain identity and the uniform
speed bounds are premises here. -/
theorem costaActualRobinBoundaryData_derivative_transport
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hερ : ε < costaBoundaryNormalRadius hHM)
    (I : Set ℝ) (α : ℝ≥0) (N A L H : ℝ)
    (hN : 0 ≤ N) (hA : 0 ≤ A)
    (f : CostaPhysicalHoleBoundary ε → ℝ)
    (q : ℝ → CostaPhysicalHoleBoundary ε)
    (speed : ℝ → ℝ) (b : ℝ → ℝ)
    (hDsup : ∀ x ∈ I, ε * abs
      (costaBoundaryArclengthDerivative hHM ε hε hερ f (q x)) ≤ N)
    (hDholder : ∀ x ∈ I, ∀ y ∈ I,
      ε * abs (costaBoundaryArclengthDerivative hHM ε hε hερ f (q x) -
        costaBoundaryArclengthDerivative hHM ε hε hερ f (q y)) ≤
        A * |x - y| ^ (α : ℝ))
    (hspeed : ∀ x ∈ I, |speed x| ≤ L * ε)
    (hspeedHolder : ∀ x ∈ I, ∀ y ∈ I,
      |speed x - speed y| ≤ H * ε * |x - y| ^ (α : ℝ))
    (hchain : ∀ x ∈ I,
      deriv b x = costaBoundaryArclengthDerivative hHM ε hε hερ f (q x) * speed x) :
    (∀ x ∈ I, |deriv b x| ≤ L * N) ∧
    (∀ x ∈ I, ∀ y ∈ I,
      |deriv b x - deriv b y| ≤ (L * A + N * H) *
        |x - y| ^ (α : ℝ)) := by
  exact costaScaledBoundaryDerivative_product_bound
    (X := CostaPhysicalHoleBoundary ε) I α ε N A L H hε hN hA
    (D := fun q => costaBoundaryArclengthDerivative hHM ε hε hερ f q)
    q speed b
    hDsup hDholder hspeed hspeedHolder hchain

end SteklovLean.Costa
