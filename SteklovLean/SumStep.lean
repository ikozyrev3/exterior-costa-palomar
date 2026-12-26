module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import SteklovLean.SobolevObstruction

/-
Scratch file (round 4): the FINITE-SUM ASSEMBLY of Meyers-Serrin on a manifold.

The local half (chart reading -> Euclidean Meyers-Serrin -> push back) is taken as a
HYPOTHESIS `hlocal`, in exactly the shape the chart route delivers it.  What is proved here is
the gluing: the partition identity turns `f` into a finite sum of pieces, the pieces are
approximated one by one, and the approximants are added up.
-/

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ContGrad
end SteklovLean.ContGrad
namespace SteklovLean.MS
end SteklovLean.MS

@[expose] public section

open MeasureTheory Set Filter Bundle
open scoped Topology ENNReal Manifold ContDiff

noncomputable section

namespace SteklovLean.SumStep

open SteklovLean SteklovLean.Pointwise SteklovLean.MS SteklovLean.ContGrad

/-! ## 1. The partition decomposition (`(1)` of the task) -/

section Decomp

variable {M : Type*} [TopologicalSpace M]


end Decomp

/-! ## 2. The `Finset` triangle inequality in `ℝ≥0∞` (`(2)` of the task)

Everything is stated in `ℝ≥0∞`; no `toReal` appears, since `ENNReal.toReal ⊤ = 0` would let an
INFINITE norm satisfy the bound. -/

section Lp

variable {M : Type*} [MeasurableSpace M]


end Lp

/-! ## 3. The manifold side: smoothness and the pointwise gradient bound -/

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
  (rho : M → ℝ) (δ : ℝ)

set_option linter.unusedSectionVars false in
/-- `MDifferentiable` is stable under a `Finset` sum.  Mathlib's `MDifferentiable.sum` is stated
for an index in `Type 0` only, and the index here is the manifold itself. -/
theorem mdifferentiable_finset_sum {κ : Type*} {h : κ → M → ℝ}
    (hd : ∀ j, MDifferentiable I 𝓘(ℝ, ℝ) (h j)) (J : Finset κ) :
    MDifferentiable I 𝓘(ℝ, ℝ) (∑ j ∈ J, h j) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
      have hz : (∑ j ∈ (∅ : Finset κ), h j) = fun _ : M ↦ (0 : ℝ) := by
        funext y; simp
      rw [hz]
      exact mdifferentiable_const
  | insert a s ha IH =>
      rw [Finset.sum_insert ha]
      exact (hd a).add IH

set_option linter.unusedSectionVars false in
theorem dfNorm_zero_fun : dfNorm I (0 : M → ℝ) = fun _ ↦ 0 := dfNorm_const I 0

set_option linter.unusedSectionVars false in
/-- **Subadditivity of the pointwise gradient norm over a `Finset` sum.**  This is what
`PartGlue.w12Norm_finset_sum_le` does NOT give: that lemma is about the integrated seminorm of a
carrier element, whereas the gluing needs the POINTWISE bound before integrating. -/
theorem dfNorm_finset_sum_le {κ : Type*} {h : κ → M → ℝ}
    (hd : ∀ j, MDifferentiable I 𝓘(ℝ, ℝ) (h j)) (J : Finset κ) (x : M) :
    dfNorm I (∑ j ∈ J, h j) x ≤ ∑ j ∈ J, dfNorm I (h j) x := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [dfNorm_zero_fun I]
  | insert a s ha IH =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine le_trans (dfNorm_add_le I (hd a x) (mdifferentiable_finset_sum I hd s x)) ?_
      exact add_le_add le_rfl IH


/-! ## 4. The assembly -/


/-! ## 5. Two certificates -/


end Manifold

end SteklovLean.SumStep

section AxiomCheck
open SteklovLean.SumStep


end AxiomCheck
