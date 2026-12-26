module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import SteklovLean.Costa.UniformBoundaryHessianTrace

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Manifold
open scoped ContDiff Manifold NNReal Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000


theorem costaScaledHolderSize_add_complex {X : Type*} [MetricSpace X] [CompactSpace X]
    (s : ℝ) (hs : 0 < s) (α : ℝ≥0) (f g : C(X,ℂ))
    (hf : MemHolder α f) (hg : MemHolder α g) :
    costaScaledHolderSize s α (f+g) ≤ costaScaledHolderSize s α f + costaScaledHolderSize s α g := by
  have h : (nnHolderNorm α (f+g) : ℝ) ≤ (nnHolderNorm α f : ℝ) + (nnHolderNorm α g : ℝ) := by
    exact_mod_cast hf.nnHolderNorm_add_le hg
  unfold costaScaledHolderSize
  linarith [norm_add_le f g,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ s ^ (α : ℝ))]


end SteklovLean.Costa
