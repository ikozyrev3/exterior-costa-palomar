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
open Manifold
open scoped NNReal ContDiff Manifold
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

theorem costaScaledHolderSize_const_smul {X F : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ε : ℝ) (α : ℝ≥0)
    (f : C(X,F)) (hf : MemHolder α f) (c : ℝ) :
    costaScaledHolderSize ε α (c • f) = ‖c‖ * costaScaledHolderSize ε α f := by
  unfold costaScaledHolderSize
  rw [norm_smul,ContinuousMap.coe_smul,hf.nnHolderNorm_smul,NNReal.coe_mul,coe_nnnorm]
  ring


end SteklovLean.Costa
