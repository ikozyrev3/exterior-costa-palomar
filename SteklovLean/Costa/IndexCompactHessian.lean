module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import SteklovLean.Costa.CostaPotentialIntegrability

@[expose] public section

/-! The normal-graph density Hessian on the compact support of a Costa test. -/
noncomputable section
set_option linter.style.haveILetI false
namespace SteklovLean.Costa
open Set Filter MeasureTheory Manifold Bundle
open scoped ContDiff Topology

set_option backward.isDefEq.respectTransparency false
/-- Outside its support both a test and its intrinsic gradient vanish. -/
theorem costaSecondVariationDensity_zero_off_support
    (u : costaRegularTorusOpen → ℝ) {q : costaRegularTorusOpen} (hq : q ∉ tsupport u) :
    costaSecondVariationDensity u q = 0 := by
  letI := costaIntrinsicRiemannianBundle
  letI := costaIntrinsicContinuousRiemannianBundle
  have hu := image_eq_zero_of_notMem_tsupport hq
  have hd := SteklovLean.ContGrad.grad_eq_zero_of_notMem_tsupport 𝓘(ℝ, ℂ) hq
  have hz : ‖SteklovLean.ContGrad.grad 𝓘(ℝ, ℂ) u q‖ = 0 := by
    rw [hd]
    exact norm_zero
  unfold costaSecondVariationDensity
  rw [costaDirichletDensity_eq_gradient_norm_sq, hz, hu]
  norm_num


end SteklovLean.Costa
