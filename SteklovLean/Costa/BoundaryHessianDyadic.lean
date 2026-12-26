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
open Set Metric
open scoped NNReal

/-- The difference between a quotient and its half-step quotient is exactly
half the spatial increment of that half-step quotient. -/
theorem costaGTHessianDifference_dyadic_identity
    (H : CostaGTPlane → CostaGTPlane [×2]→L[ℝ] ℝ) (h : ℝ) (hh : h ≠ 0) (z : CostaGTPlane) :
    costaGTTangentialDifferenceHessian h H z - costaGTTangentialDifferenceHessian (h/2) H z =
      (1/2:ℝ) • (costaGTTangentialDifferenceHessian (h/2) H (costaGTTangentialShift (h/2) z) -
        costaGTTangentialDifferenceHessian (h/2) H z) := by
  have hi : (h/2)⁻¹ = 2*h⁻¹ := by field_simp
  have hz : costaGTTangentialShift (h/2) (costaGTTangentialShift (h/2) z) = costaGTTangentialShift h z := by
    apply Prod.ext <;> simp [costaGTTangentialShift] <;> ring
  simp only [costaGTTangentialDifferenceHessian,hi,hz]
  module

/-- A Hölder bound for the half-step quotient controls successive dyadic
quotients on a smaller square. -/
theorem costaGTHessianDifference_dyadic_holder
    (H : CostaGTPlane → CostaGTPlane [×2]→L[ℝ] ℝ) (α C : ℝ≥0) (h : ℝ)
    (hh : h ≠ 0) (hs : |h| ≤ 1/256)
    (hholder : HolderOnWith C α
      (fun z => costaGTTangentialDifferenceHessian (h/2) H (costaGTSpatialDilation (1/4) z))
      costaGTInnerHalfSquare) :
    ∀ z ∈ costaGTQuarterHalfSquare,
      ‖costaGTTangentialDifferenceHessian h H (costaGTSpatialDilation (1/4) z) -
        costaGTTangentialDifferenceHessian (h/2) H (costaGTSpatialDilation (1/4) z)‖ ≤
        (C:ℝ) * |2*h| ^ (α:ℝ) := by
  intro z hz
  have hs' := abs_le.mp hs
  let z' := costaGTTangentialShift (2*h) z
  have hz' : z' ∈ costaGTInnerHalfSquare := by
    rcases hz with ⟨⟨hl,hr⟩,hb,ht⟩
    change z + (2*h,0) ∈ costaGTInnerHalfSquare
    simp only [costaGTInnerHalfSquare,mem_prod,mem_Icc,Prod.fst_add,Prod.snd_add,add_zero]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,ht⟩⟩
  have hz0 : z ∈ costaGTInnerHalfSquare := costaGTQuarterHalfSquare_subset_inner hz
  have he : costaGTSpatialDilation (1/4) z' = costaGTTangentialShift (h/2) (costaGTSpatialDilation (1/4) z) := by
    apply Prod.ext <;> simp [z',costaGTSpatialDilation,costaGTTangentialShift,Prod.smul_mk] <;> ring
  have hd : dist z' z = |2*h| := by
    simp [z',costaGTTangentialShift,dist_eq_norm,Prod.norm_def,Real.norm_eq_abs]
  have hb := hholder.dist_le hz' hz0
  rw [he,hd,dist_eq_norm] at hb
  rw [costaGTHessianDifference_dyadic_identity H h hh, norm_smul]
  norm_num
  have hb0 : 0 ≤ (C:ℝ)*|2*h|^(α:ℝ) := mul_nonneg C.coe_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
  norm_num at hb hb0 ⊢
  nlinarith [norm_nonneg (costaGTTangentialDifferenceHessian (h/2) H
    (costaGTTangentialShift (h/2) (costaGTSpatialDilation (1/4) z)) -
    costaGTTangentialDifferenceHessian (h/2) H (costaGTSpatialDilation (1/4) z))]


end SteklovLean.Costa
