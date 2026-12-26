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
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1200000

def costaPlaneHessianCurry :
    (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ) ≃L[ℝ]
      (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ).toContinuousLinearEquiv.trans
    ((ContinuousLinearEquiv.refl ℝ CostaGTPlane).arrowCongr
      (continuousMultilinearCurryFin1 ℝ CostaGTPlane ℝ).toContinuousLinearEquiv)

theorem costaPlaneHessianCurry_apply (T : ContinuousMultilinearMap ℝ
    (fun _ : Fin 2 => CostaGTPlane) ℝ) (v w : CostaGTPlane) :
    costaPlaneHessianCurry T v w = T ![v,w] := by
  simp [costaPlaneHessianCurry,continuousMultilinearCurryFin1_apply]

theorem costaPlaneHessianCurry_iterated (u : CostaGTPlane → ℝ) (z : CostaGTPlane) :
    costaPlaneHessianCurry (iteratedFDeriv ℝ 2 u z) = fderiv ℝ (fderiv ℝ u) z := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [costaPlaneHessianCurry_apply,iteratedFDeriv_two_apply]
  simp


end SteklovLean.Costa
