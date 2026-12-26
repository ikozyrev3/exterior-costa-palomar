module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.ActualGTBoundaryScaleBound

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- Exact cancellation of the hole scale in the weighted collar estimate. -/
theorem costaMeridian_weightedCollar_scale_cancellation (ε ρ θ w B d : ℝ) (α : ℝ≥0)
  (hε : 0 < ε) (hρ : 0 < ρ) (hθ : 0 ≤ θ) (hw : 0 ≤ w)
  (hwupper : w ≤ (1+θ)*ε) (hB : 0 ≤ B) (hd : 0 ≤ d) :
    (‖(ε*ρ^2)⁻¹‖ * (B*d*(4*Real.pi/(ε*ρ))^(α:ℝ))) * w^(1+(α:ℝ)) ≤
      (B*d) * ((1+θ)^(1+(α:ℝ))*(4*Real.pi/ρ)^(α:ℝ)/ρ^2) := by
  have hpow : w^(1+(α:ℝ)) ≤ ((1+θ)*ε)^(1+(α:ℝ)) :=
    Real.rpow_le_rpow hw hwupper (by positivity)
  have hsplit : ((1+θ)*ε)^(1+(α:ℝ)) = (1+θ)^(1+(α:ℝ))*ε^(1+(α:ℝ)) := by
    rw [Real.mul_rpow (by positivity) hε.le]
  have hcancel := costaActualGT_epsilon_rpow_cancellation ε ρ (α:ℝ) hε hρ
  have ht : 0 < ε*ρ^2 := mul_pos hε (sq_pos_of_pos hρ)
  have hn : ‖(ε*ρ^2)⁻¹‖ = (ε*ρ^2)⁻¹ := Real.norm_of_nonneg (inv_nonneg.mpr ht.le)
  calc
    _ ≤ (‖(ε*ρ^2)⁻¹‖ * (B*d*(4*Real.pi/(ε*ρ))^(α:ℝ))) *
        ((1+θ)*ε)^(1+(α:ℝ)) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by
      rw [hn,hsplit]
      calc
        (ε*ρ^2)⁻¹ * (B*d*(4*Real.pi/(ε*ρ))^(α:ℝ)) *
            ((1+θ)^(1+(α:ℝ))*ε^(1+(α:ℝ))) =
          (B*d)*(1+θ)^(1+(α:ℝ))*
            (ε^(1+(α:ℝ))*(4*Real.pi/(ε*ρ))^(α:ℝ))/(ε*ρ^2) := by ring
        _ = _ := by rw [hcancel]; field_simp


end SteklovLean.Costa
