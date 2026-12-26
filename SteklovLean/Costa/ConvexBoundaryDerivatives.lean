module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Extend

@[expose] public section

/-! Extending continuous derivative data from an open convex collar to its
closed face. These are within derivatives, not extensions across the face. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Set
open scoped Topology

section Generic
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma hasFDerivWithinAt_closure_of_continuous_derivative
    {S : Set E} (hS : IsOpen S) (hconv : Convex ℝ S)
    {f : E → F} {D : E → E →L[ℝ] F}
    (hf : ContinuousOn f (closure S)) (hD : ContinuousOn D (closure S))
    (hd : ∀ x ∈ S, HasFDerivAt f (D x) x) {x : E} (hx : x ∈ closure S) :
    HasFDerivWithinAt f (D x) (closure S) x := by
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) hconv hS
    (fun y hy => (hf y hy).mono subset_closure)
  have heq : (fun y => fderiv ℝ f y) =ᶠ[𝓝[S] x] D := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hd y hy).fderiv
  exact ((hD x hx).mono subset_closure).congr' heq.symm


end Generic
end SteklovLean.Costa
