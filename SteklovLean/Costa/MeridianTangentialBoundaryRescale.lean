module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import SteklovLean.Costa.BoundaryDifferenceSourceHolder
public import SteklovLean.Costa.BoundedWeightedRobinTrace
public import SteklovLean.Costa.ExternalObliqueSchauder

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

/-- The twice-pulled-back Robin datum has its exact derivative and retains
C¹,α bounds on the closed standard boundary interval. -/
theorem costaGTTwiceRescaledBoundaryData_C1Holder
    (α M L : ℝ) (hα : 0 ≤ α) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (g : ℝ → ℝ)
    (hD : ∀ x ∈ Icc (-(1/128:ℝ)) (1/128), DifferentiableAt ℝ g x)
    (hholder : costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) α M L (deriv g)) :
    ∃ A : ℝ, 0 ≤ A ∧
      (∀ x ∈ costaGTBoundaryInterval,
        ‖(1/4:ℝ) * g ((1/16:ℝ)*x)‖ ≤ A ∧
        HasDerivAt (fun t => (1/4:ℝ) * g ((1/16:ℝ)*t))
          ((1/64:ℝ) * deriv g ((1/16:ℝ)*x)) x) ∧
      costaGTRealHolderBound costaGTBoundaryInterval α M L
        (fun x => (1/64:ℝ) * deriv g ((1/16:ℝ)*x)) := by
  have hmap (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) :
      (1/16:ℝ)*x ∈ Icc (-(1/128:ℝ)) (1/128) := by
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hder (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) :
      HasDerivAt (fun t => (1/4:ℝ) * g ((1/16:ℝ)*t))
        ((1/64:ℝ) * deriv g ((1/16:ℝ)*x)) x := by
    have ht : HasDerivAt (fun t : ℝ => (1/16:ℝ)*t) (1/16:ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (1/16:ℝ)
    have hh := ((hD _ (hmap x hx)).hasDerivAt.comp x ht).const_mul (1/4:ℝ)
    convert hh using 1 <;> simp [Function.comp_def] <;> ring
  have hcont : ContinuousOn (fun t => (1/4:ℝ)*g ((1/16:ℝ)*t)) costaGTBoundaryInterval := by
    intro x hx
    exact (hder x hx).continuousAt.continuousWithinAt
  have hcompact : IsCompact costaGTBoundaryInterval := isCompact_Icc
  obtain ⟨A,hA⟩ := hcompact.exists_bound_of_continuousOn hcont
  refine ⟨max A 0,le_max_right _ _,?_,?_⟩
  · intro x hx
    exact ⟨(hA x hx).trans (le_max_left _ _),hder x hx⟩
  · have hdist (x y : ℝ) : dist ((1/16:ℝ)*x) ((1/16:ℝ)*y) ≤ dist x y := by
      simp only [Real.dist_eq,← mul_sub,abs_mul]
      norm_num
      nlinarith [abs_nonneg (x-y)]
    constructor
    · intro x hx
      have hb := hholder.1 _ (hmap x hx)
      rw [norm_mul]
      norm_num
      simp only [Real.norm_eq_abs] at hb
      nlinarith [abs_nonneg (deriv g ((1/16:ℝ)*x))]
    · intro x hx y hy
      have hpow : dist ((1/16:ℝ)*x) ((1/16:ℝ)*y) ^ α ≤ dist x y ^ α :=
        Real.rpow_le_rpow dist_nonneg (hdist x y) hα
      have hh := hholder.2 _ (hmap x hx) _ (hmap y hy)
      have hmul : dist ((1/64:ℝ)*deriv g ((1/16:ℝ)*x))
          ((1/64:ℝ)*deriv g ((1/16:ℝ)*y)) ≤
          dist (deriv g ((1/16:ℝ)*x)) (deriv g ((1/16:ℝ)*y)) := by
        simp only [Real.dist_eq,← mul_sub,abs_mul]
        norm_num
        nlinarith [abs_nonneg (deriv g ((1/16:ℝ)*x)-deriv g ((1/16:ℝ)*y))]
      exact hmul.trans (hh.trans (mul_le_mul_of_nonneg_left hpow hL))

end SteklovLean.Costa
