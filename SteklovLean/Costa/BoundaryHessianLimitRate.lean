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
public import SteklovLean.Costa.BoundaryDifferenceHolderDomain

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric Filter
open scoped NNReal Topology

/-- A geometric increment estimate bounds the distance from the initial
quotient to its dyadic limit by a constant times the initial step to α. -/
theorem costaGTHessianDifference_dyadic_limit_rate
    (H : CostaGTPlane → CostaGTPlane [×2]→L[ℝ] ℝ) (α C : ℝ≥0) (hα : 0 < α)
    (h₀ : ℝ) (h₀ne : h₀ ≠ 0) (h₀small : |h₀| ≤ 1/256)
    (hbound : ∀ h : ℝ, h ≠ 0 → |h| ≤ 1/256 → ∀ z ∈ costaGTQuarterHalfSquare,
      ‖costaGTTangentialDifferenceHessian h H (costaGTSpatialDilation (1/4) z) -
        costaGTTangentialDifferenceHessian (h/2) H (costaGTSpatialDilation (1/4) z)‖ ≤
          (C:ℝ) * |2*h| ^ (α:ℝ))
    (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare)
    (T : CostaGTPlane [×2]→L[ℝ] ℝ)
    (hT : Tendsto (fun n : ℕ => costaGTTangentialDifferenceHessian (h₀*(1/2:ℝ)^n) H
      (costaGTSpatialDilation (1/4) z)) atTop (𝓝 T)) :
    dist (costaGTTangentialDifferenceHessian h₀ H (costaGTSpatialDilation (1/4) z)) T ≤
      ((C:ℝ) * |2*h₀| ^ (α:ℝ)) / (1-(1/2:ℝ)^(α:ℝ)) := by
  let q : ℕ → ℝ := fun n => h₀*(1/2:ℝ)^n
  have hqne (n : ℕ) : q n ≠ 0 := mul_ne_zero h₀ne (pow_ne_zero n (by norm_num))
  have hqsmall (n : ℕ) : |q n| ≤ 1/256 := by
    have hp : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hp0 : 0 ≤ (1/2:ℝ)^n := pow_nonneg (by norm_num) _
    change |h₀*(1/2:ℝ)^n| ≤ _
    rw [abs_mul,abs_of_nonneg hp0]
    nlinarith [abs_nonneg h₀]
  have hqnext (n : ℕ) : q (n+1) = q n / 2 := by
    simp only [q,pow_succ]
    ring
  have hr : (1/2:ℝ) ^ (α:ℝ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by exact_mod_cast hα)
  have hu (n : ℕ) : dist
      (costaGTTangentialDifferenceHessian (q n) H (costaGTSpatialDilation (1/4) z))
      (costaGTTangentialDifferenceHessian (q (n+1)) H (costaGTSpatialDilation (1/4) z)) ≤
      ((C:ℝ)*|2*h₀|^(α:ℝ))*((1/2:ℝ)^(α:ℝ))^n := by
    have hb := hbound (q n) (hqne n) (hqsmall n) z hz
    rw [← hqnext n] at hb
    have hbase : |2*q n| = |2*h₀| * (1/2:ℝ)^n := by
      change |2*(h₀*(1/2:ℝ)^n)| = _
      rw [show 2*(h₀*(1/2:ℝ)^n) = (2*h₀)*(1/2:ℝ)^n by ring,abs_mul,
        abs_of_nonneg (show 0 ≤ (1/2:ℝ)^n from pow_nonneg (by norm_num) n)]
    rw [hbase,Real.mul_rpow (abs_nonneg _) (show 0 ≤ (1/2:ℝ)^n from pow_nonneg (by norm_num) n),
      ← Real.rpow_pow_comm (by norm_num) (α:ℝ) n] at hb
    rw [dist_eq_norm]
    calc
      _ ≤ (C:ℝ)*(|2*h₀|^(α:ℝ)*((1/2:ℝ)^(α:ℝ))^n) := hb
      _ = ((C:ℝ)*|2*h₀|^(α:ℝ))*((1/2:ℝ)^(α:ℝ))^n := by ring
  have he := dist_le_of_le_geometric_of_tendsto₀ ((1/2:ℝ)^(α:ℝ))
    ((C:ℝ)*|2*h₀|^(α:ℝ)) hr hu hT
  simpa [q] using he


end SteklovLean.Costa
