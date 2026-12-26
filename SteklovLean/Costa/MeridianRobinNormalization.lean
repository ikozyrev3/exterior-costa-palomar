module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Extend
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
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.ExternalObliqueSchauder

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge
set_option maxHeartbeats 4000000

/-- Exact algebraic normalization of the true flow-time boundary equation.
The zero-order coefficient must be nonzero before the equation can be put
in the unit-Robin form required by `CostaGTFlatObliqueProblem`. -/
theorem costaGTMeridian_normalize_robin_equation
    (s ρ θ b U : ℝ) (J T : CostaGTPlane →L[ℝ] ℝ) (V : CostaGTPlane)
    (hs : s ≠ 0) (hθ : θ ≠ 0)
    (h : s*J V - ((s*U)/θ)*T V - s*U = b) :
    let β : CostaGTPlane := -(ρ • V)
    let κ : ℝ := ρ-T β/θ
    κ ≠ 0 →
      let β' : CostaGTPlane := κ⁻¹ • β
      β'.1*J (1,0)+β'.2*J (0,1)+U = -(ρ*b)/(s*κ) := by
  intro β κ hκ β'
  have hβ : β = -(ρ • V) := rfl
  have hJ : J β = -ρ*J V := by rw [hβ,map_neg,map_smul]; simp [smul_eq_mul]
  have hT : T β = -ρ*T V := by rw [hβ,map_neg,map_smul]; simp [smul_eq_mul]
  have hlinear (w : CostaGTPlane) : J w = w.1*J (1,0)+w.2*J (0,1) := by
    have hw : w = w.1 • ((1,0):CostaGTPlane)+w.2 • ((0,1):CostaGTPlane) := by
      ext <;> simp
    calc
      J w = J (w.1 • ((1,0):CostaGTPlane)+w.2 • ((0,1):CostaGTPlane)) := congrArg J hw
      _ = _ := by rw [map_add,map_smul,map_smul]; rfl
  have hbase : s*θ*J V-s*U*T V-s*θ*U = b*θ := by
    have hh := congrArg (fun x : ℝ => x*θ) h
    field_simp [hθ] at hh
    nlinarith [hh]
  have hnormal : J β + κ*U = -(ρ*b)/s := by
    change J β + (ρ-T β/θ)*U = _
    rw [hJ,hT]
    field_simp [hs,hθ]
    have hh := congrArg (fun x : ℝ => (-ρ)*x) hbase
    nlinarith [hh]
  have hsum : J β' + U = -(ρ*b)/(s*κ) := by
    dsimp [β']
    rw [map_smul]
    change κ⁻¹ * J β + U = _
    have hh := congrArg (fun x : ℝ => s*x) hnormal
    field_simp [hs] at hh
    field_simp [hs,hκ]
    nlinarith [hh]
  rw [hlinear] at hsum
  exact hsum

end SteklovLean.Costa
