module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Costa.SourceChartDifferential

@[expose] public section

/-! Exact flat coordinate reading of the actual boundary-to-regular inclusion. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Set Manifold Bundle
open scoped Topology ContDiff Manifold Bundle

set_option backward.isDefEq.respectTransparency false in
lemma costaRegularSubtype_mfderiv_readout
    (q : costaRegularTorusOpen) (v : TangentSpace 𝓘(ℝ, ℂ) q) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (Subtype.val : costaRegularTorusOpen → CostaParameterTorus) q v) = (show ℂ from v) := by
  have hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (Subtype.val : costaRegularTorusOpen → CostaParameterTorus) := contMDiff_subtype_val
  have hd := (hs q).mdifferentiableAt (by simp)
  let z := Quotient.out (q : CostaParameterTorus)
  have ht := (chartAt ℂ q).map_source (mem_chart_source ℂ q)
  rw [costa_source_chart_center] at ht
  have hz : costaTorusProjection z ∈ (costaTorusChart (q : CostaParameterTorus)).source := by
    have hproj : costaTorusProjection z = (q : CostaParameterTorus) := Quotient.out_eq _
    rw [hproj]
    exact mem_costaTorusChart_source _
  have hf := hasFDerivAt_costa_torus_inverse_readout z z hz
  have he : (fun w : ℂ => (chartAt ℂ (q : CostaParameterTorus))
      (((chartAt ℂ q).symm w : costaRegularTorusOpen) : CostaParameterTorus)) =ᶠ[𝓝 z]
      (fun w : ℂ => costaTorusChart (q : CostaParameterTorus) (costaTorusProjection w)) := by
    filter_upwards [(chartAt ℂ q).open_target.mem_nhds ht] with w hw
    change costaTorusChart (q : CostaParameterTorus)
      (((chartAt ℂ q).symm w : costaRegularTorusOpen) : CostaParameterTorus) = _
    rw [costa_source_chart_inverse_projection q hw]
  have hread := hf.congr_of_eventuallyEq he
  rw [mfderiv, ite_eq_left hd]
  simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
  change fderiv ℝ (fun w : ℂ => (chartAt ℂ (q : CostaParameterTorus))
    (((chartAt ℂ q).symm w : costaRegularTorusOpen) : CostaParameterTorus)) (chartAt ℂ q q) v = v
  rw [costa_source_chart_center, hread.fderiv]
  rfl


end SteklovLean.Costa
