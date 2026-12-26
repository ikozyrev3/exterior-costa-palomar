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
public import SteklovLean.Costa.ActualGTUniformProblemFamily

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology
set_option maxHeartbeats 10000000

/-- The explicit normalized forcing is smooth at every boundary point, provided
its actual normalizing factor is nonzero there. -/
theorem costaMeridian_assembledChart_normalizedProfile_smooth
    (P Q : ℝ × ℂ → ℝ) (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (K : CostaGTFlatObliqueControls) (ε : ℝ) (hε : 0 < ε)
    (u : CostaPhysicalHoleWeightedSource H ε hε α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H ε hε α u t₀ K)
    (x : ℝ) (hx : x ∈ costaGTBoundaryInterval)
    (hne : 1+ε^2*Q (ε,Real.pi⁻¹ • W.gamma (W.chart.parameterChart.symm (W.rho*x))) ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => -ε*(P (ε,Real.pi⁻¹ • W.gamma (W.chart.parameterChart.symm (W.rho*x)))*
      (1+ε^2*Q (ε,Real.pi⁻¹ • W.gamma (W.chart.parameterChart.symm (W.rho*x))))⁻¹)) x := by
  have htarget : W.rho*x ∈ W.chart.parameterChart.target := by
    apply W.chart.target_uniform_radius
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_of_pos W.rho_pos]
    change -(1/32:ℝ) ≤ x ∧ x ≤ 1/32 at hx
    have hxa : |x| ≤ 1/32 := abs_le.mpr hx
    have hr : W.rho ≤ 1 := W.rho_le.trans (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hr (abs_nonneg x)]
  have hinv : ContDiffAt ℝ ∞ W.chart.parameterChart.symm (W.rho*x) :=
    (W.chart.parameter_inverse_smooth _ htarget).contDiffAt
      (W.chart.parameterChart.open_target.mem_nhds htarget)
  have hz : ContDiffAt ℝ ∞
      (fun x : ℝ => Real.pi⁻¹ • W.gamma (W.chart.parameterChart.symm (W.rho*x))) x := by
    exact (contDiffAt_const (c := (Real.pi⁻¹ : ℝ))).smul (W.gamma_smooth.contDiffAt.comp x
      (hinv.comp x (contDiffAt_const.mul contDiffAt_id)))
  have hp : ContDiffAt ℝ ∞ (fun x : ℝ => P (ε,Real.pi⁻¹ • W.gamma (W.chart.parameterChart.symm (W.rho*x)))) x :=
    hP.contDiffAt.comp x (contDiffAt_const.prodMk hz)
  have hq : ContDiffAt ℝ ∞ (fun x : ℝ => Q (ε,Real.pi⁻¹ • W.gamma (W.chart.parameterChart.symm (W.rho*x)))) x :=
    hQ.contDiffAt.comp x (contDiffAt_const.prodMk hz)
  exact contDiffAt_const.mul (hp.mul ((contDiffAt_const.add (contDiffAt_const.mul hq)).inv hne))

/-- The positive quadratic Robin normalizer has a smooth reciprocal on each
actual flattened boundary chart. -/
theorem costaMeridian_assembledChart_quadraticFactor_inverse_smooth
    (Q : ℝ × ℂ → ℝ) (hQ : ContDiff ℝ ∞ Q)
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (K : CostaGTFlatObliqueControls) (ε : ℝ) (hε : 0 < ε)
    (u : CostaPhysicalHoleWeightedSource H ε hε α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H ε hε α u t₀ K)
    (x : ℝ) (hx : x ∈ costaGTBoundaryInterval)
    (hne : 1+ε^2*Q (ε,Real.pi⁻¹ • W.gamma (W.chart.parameterChart.symm (W.rho*x))) ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => (1+ε^2*Q (ε,Real.pi⁻¹ • W.gamma
      (W.chart.parameterChart.symm (W.rho*x))))⁻¹) x := by
  have h := costaMeridian_assembledChart_normalizedProfile_smooth (fun _ => 1) Q
    contDiff_const hQ H α K ε hε u t₀ W x hx hne
  have hh := (contDiffAt_const (c := (-ε)⁻¹)).mul h
  convert hh using 1
  funext t
  simp only [one_mul, ← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hε.ne'), one_mul]

end SteklovLean.Costa
