module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import SteklovLean.Costa.HalfSpaceReflectionWeights

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Termwise differentiation up to the boundary of a convex open set.
The derivative is taken within its closure, also at boundary points. -/
theorem costa_hasFDerivWithinAt_tsum_closure
    {s : Set E} (ho : IsOpen s) (hc : Convex ℝ s)
    {f : ℕ → E → F} {g : ℕ → E → E →L[ℝ] F}
    (hd : ∀ n, ∀ x ∈ closure s, HasFDerivWithinAt (f n) (g n x) (closure s) x)
    (hg : ∀ n, ContinuousOn (g n) (closure s))
    {u v : ℕ → ℝ} (hu : Summable u) (hv : Summable v)
    (hfbound : ∀ n, ∀ x ∈ closure s, ‖f n x‖ ≤ u n)
    (hgbound : ∀ n, ∀ x ∈ closure s, ‖g n x‖ ≤ v n)
    {x : E} (hx : x ∈ closure s) :
    HasFDerivWithinAt (fun y => ∑' n, f n y) (∑' n, g n x) (closure s) x := by
  have hF := continuousOn_tsum (f := f) (fun n y hy => (hd n y hy).continuousWithinAt) hu hfbound
  have hG := continuousOn_tsum hg hv hgbound
  have hi (y : E) (hy : y ∈ s) :
      HasFDerivAt (fun z => ∑' n, f n z) (∑' n, g n y) y :=
    hasFDerivAt_tsum_of_isPreconnected hv ho hc.isPreconnected
      (fun n z hz => (hd n z (subset_closure hz)).hasFDerivAt
        (mem_of_superset (ho.mem_nhds hz) subset_closure))
      (fun n z hz => hgbound n z (subset_closure hz)) hy
      (Summable.of_norm_bounded hu (fun n => hfbound n y (subset_closure hy))) hy
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hi y hy).differentiableAt.differentiableWithinAt) hc ho
    (fun y hy => (hF y hy).mono subset_closure)
  exact ((hG x hx).mono subset_closure).congr'
    (eventually_mem_nhdsWithin.mono fun y hy => (hi y hy).fderiv.symm)

omit [CompleteSpace F] in
/-- The reflected series fixes the boundary trace at every normal order. -/
theorem costaReflectionWeight_trace (k : ℕ) (v : F) :
    HasSum (fun n => (costaReflectionWeight n * (-(8:ℝ)^n)^k) • v) v := by
  simpa only [one_smul] using (costaReflectionWeight_moment k).smul_const v

end SteklovLean.Costa
