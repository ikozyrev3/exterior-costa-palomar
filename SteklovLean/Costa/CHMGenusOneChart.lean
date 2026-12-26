module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.CHMConformalImmersion
public import SteklovLean.Costa.CHMGenusOnePeriod
public import SteklovLean.Costa.CHMGenusOnePullback
public import SteklovLean.Costa.CHMKillingExtension
public import SteklovLean.Costa.GaussNormal

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Costa.CHMManifold
end SteklovLean.Costa.CHMManifold

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Topology Manifold Complex CHMManifold
open scoped Manifold ContDiff

def chmGenusOneLift (z : ℂ) : CHMCompact (1+1) := by
  classical
  exact if h : z ∉ squareLattice then
    ↑(⟨chmGenusOnePoint z,chmGenusOnePoint_curve h⟩ : CHMAffine 2) else OnePoint.infty

theorem chmGenusOneLift_coe {z : ℂ} (hz : z ∉ squareLattice) :
    chmGenusOneLift z = ↑(⟨chmGenusOnePoint z,chmGenusOnePoint_curve hz⟩ : CHMAffine 2) := by
  simp [chmGenusOneLift,hz]


theorem chmGenusOne_normal {z : ℂ} (hz : z ∉ squareLattice) :
    chmAmbient (chmCompactNormal 1 (chmGenusOneLift z)) = costaGaussNormal z := by
  rw [chmGenusOneLift_coe hz]
  change chmAmbient (chmNormal ((chmGenusOnePoint z).2 / (chmPeriodConstant 1 : ℂ))) = _
  have he := congrArg Inv.inv (chmGenusOnePoint_gauss z chmPeriodConstant_one)
  simp only [inv_div] at he
  have ha : costaA = (costaA.re : ℂ) := by apply Complex.ext <;> simp [costaA_im]
  rw [he,ha,costaGaussNormal]
  generalize wpPrime z = p
  have hh := costaA_re_pos
  have hd := stereographicNormal_den_pos hh p
  have hn := chmNormal_den_pos (p / (costaA.re : ℂ))
  simp only [map_div₀,normSq_ofReal] at hn
  ext i
  fin_cases i
  · change (chmNormal (p / (costaA.re : ℂ))).1.re = 2*costaA.re*p.re / _
    simp only [chmNormal,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,conj_re,div_ofReal_re,conj_ofReal,map_div₀,normSq_ofReal]
    field_simp
  · change (chmNormal (p / (costaA.re : ℂ))).1.im = -2*costaA.re*p.im / _
    simp only [chmNormal,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,conj_im,div_ofReal_im,conj_ofReal,map_div₀,normSq_ofReal]
    field_simp
  · change (chmNormal (p / (costaA.re : ℂ))).2 = (costaA.re^2-p.normSq) / _
    simp [chmNormal]
    field_simp

end SteklovLean.Costa
