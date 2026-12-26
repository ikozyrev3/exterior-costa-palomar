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

/-- Wherever the one-sided Hessian happens to be differentiable in the
ambient plane, any dyadic difference-quotient limit is its true tangential
derivative. -/
theorem costaGTHessianDifference_dyadic_limit_eq_derivative
    (H : CostaGTPlane → CostaGTPlane [×2]→L[ℝ] ℝ) (y : CostaGTPlane)
    (hH : DifferentiableAt ℝ H y) (h₀ : ℝ) (h₀ne : h₀ ≠ 0)
    (T : CostaGTPlane [×2]→L[ℝ] ℝ)
    (hT : Tendsto (fun n : ℕ => costaGTTangentialDifferenceHessian (h₀ * (1/2:ℝ)^n) H y)
      atTop (𝓝 T)) : T = fderiv ℝ H y (1,0) := by
  have hline : HasDerivAt (fun t : ℝ => y+(t,0)) ((1,0):CostaGTPlane) 0 := by
    have he := (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
    simpa using he.const_add y
  have hder : HasDerivAt (fun t : ℝ => H (y+(t,0))) (fderiv ℝ H y (1,0)) 0 := by
    have hH' : HasFDerivAt H (fderiv ℝ H y) (y+(0,0)) := by
      rw [show (0,0) = (0:CostaGTPlane) from rfl,add_zero]
      exact hH.hasFDerivAt
    change HasDerivAt (H ∘ fun t : ℝ => y+(t,0)) _ 0
    exact hH'.comp_hasDerivAt (0:ℝ) hline
  have hpow : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hseq : Tendsto (fun n : ℕ => h₀*(1/2:ℝ)^n) atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using tendsto_const_nhds.mul hpow
    · exact Filter.Eventually.of_forall (fun n => mul_ne_zero h₀ne (pow_ne_zero n (by norm_num)))
  have he := hder.tendsto_slope_zero.comp hseq
  have he' : Tendsto (fun n : ℕ => costaGTTangentialDifferenceHessian (h₀ * (1/2:ℝ)^n) H y)
      atTop (𝓝 (fderiv ℝ H y (1,0))) := by
    simpa only [Function.comp_def,zero_add,Prod.mk_zero_zero,add_zero,
      costaGTTangentialDifferenceHessian,costaGTTangentialShift] using he
  exact tendsto_nhds_unique hT he'


/-- If the Hessian is differentiable on the interior, two continuous dyadic
limit fields agree on the entire closed square, including its boundary. -/
theorem costaGTHessianDifference_dyadic_limits_unique_of_interior_differentiable
    (H : CostaGTPlane → CostaGTPlane [×2]→L[ℝ] ℝ)
    (hreg : ∀ z ∈ interior costaGTQuarterHalfSquare,
      DifferentiableAt ℝ H (costaGTSpatialDilation (1/4) z))
    (h₀ h₁ : ℝ) (h₀ne : h₀ ≠ 0) (h₁ne : h₁ ≠ 0)
    (T₀ T₁ : CostaGTPlane → (CostaGTPlane [×2]→L[ℝ] ℝ))
    (hT₀ : ContinuousOn T₀ costaGTQuarterHalfSquare)
    (hT₁ : ContinuousOn T₁ costaGTQuarterHalfSquare)
    (hlim₀ : ∀ z ∈ costaGTQuarterHalfSquare,
      Tendsto (fun n : ℕ => costaGTTangentialDifferenceHessian (h₀*(1/2:ℝ)^n) H
        (costaGTSpatialDilation (1/4) z)) atTop (𝓝 (T₀ z)))
    (hlim₁ : ∀ z ∈ costaGTQuarterHalfSquare,
      Tendsto (fun n : ℕ => costaGTTangentialDifferenceHessian (h₁*(1/2:ℝ)^n) H
        (costaGTSpatialDilation (1/4) z)) atTop (𝓝 (T₁ z))) :
    EqOn T₀ T₁ costaGTQuarterHalfSquare := by
  have hclosure : closure (interior costaGTQuarterHalfSquare) = costaGTQuarterHalfSquare := by
    unfold costaGTQuarterHalfSquare
    rw [interior_prod_eq,closure_prod_eq,
      closure_interior_Icc (by norm_num : (-(1/128:ℝ)) ≠ (1/128:ℝ)),
      closure_interior_Icc (by norm_num : (-(1/128:ℝ)) ≠ (0:ℝ))]
  have hi : EqOn T₀ T₁ (interior costaGTQuarterHalfSquare) := by
    intro z hz
    have hz' : z ∈ costaGTQuarterHalfSquare := interior_subset hz
    rw [costaGTHessianDifference_dyadic_limit_eq_derivative H _ (hreg z hz) h₀ h₀ne (T₀ z) (hlim₀ z hz'),
      costaGTHessianDifference_dyadic_limit_eq_derivative H _ (hreg z hz) h₁ h₁ne (T₁ z) (hlim₁ z hz')]
  apply hi.of_subset_closure hT₀ hT₁ interior_subset
  rw [hclosure]


end SteklovLean.Costa
