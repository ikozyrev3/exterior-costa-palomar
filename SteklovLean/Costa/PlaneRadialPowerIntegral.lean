module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! Exact radial power integrals in the genuine complex Euclidean plane. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set

lemma costaPlane_integral_ball_radial (f : ℝ → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    (∫ z : ℂ in Metric.ball 0 R, f ‖z‖) = 2 * Real.pi * ∫ r in 0..R, r * f r := by
  have h := integral_fun_norm_addHaar (volume : Measure ℂ) ((Iio R).indicator f)
  have he : (fun z : ℂ ↦ (Iio R).indicator f ‖z‖) =
      (Metric.ball (0 : ℂ) R).indicator (fun z ↦ f ‖z‖) := by
    funext z
    simp [Set.indicator, Metric.mem_ball, dist_zero_right]
  rw [he, integral_indicator measurableSet_ball] at h
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul] at h
  have he' : (fun r : ℝ ↦ r * (Iio R).indicator f r) = (Iio R).indicator (fun r ↦ r * f r) := by
    funext r
    by_cases hr : r ∈ Iio R <;> simp [hr]
  rw [he', setIntegral_indicator measurableSet_Iio] at h
  have hset : Ioi 0 ∩ Iio R = Ioo 0 R := by ext r; simp [and_comm]
  rw [hset] at h
  have hi : (∫ r : ℝ in Ioo 0 R, r * f r) = ∫ r in 0..R, r * f r := by
    rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo]
  rw [hi] at h
  simpa [Measure.real, Complex.volume_ball, smul_eq_mul, mul_assoc] using h

lemma costaPlane_ball_rpow_integrable (α R : ℝ) (hα : 0 < α) :
    IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (α - 2)) (Metric.ball 0 R) volume := by
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2 - α) (by norm_num)
    (by norm_num; linarith)
  · exact Filter.Eventually.of_forall (fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), neg_sub, one_mul])
  · have hc : ContinuousOn (fun z : ℂ ↦ ‖z‖ ^ (α - 2)) ({(0 : ℂ)}ᶜ : Set ℂ) := by
      intro z hz
      have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa only [mem_compl_iff, mem_singleton_iff] using hz)
      exact ((continuous_norm.continuousAt).rpow_const (Or.inl hn)).continuousWithinAt
    exact (hc.stronglyMeasurable_of_countable_compl (by simp)).aestronglyMeasurable

lemma costaPlane_integral_ball_rpow (α R : ℝ) (hα : 0 < α) (hR : 0 < R) :
    (∫ z : ℂ in Metric.ball 0 R, ‖z‖ ^ (α - 2)) = 2 * Real.pi * (R ^ α / α) := by
  change (∫ z : ℂ in Metric.ball 0 R, (fun r : ℝ ↦ r ^ (α - 2)) ‖z‖) = _
  rw [costaPlane_integral_ball_radial (fun r : ℝ ↦ r ^ (α - 2)) R hR.le]
  have he : (∫ r in 0..R, r * r ^ (α - 2)) = ∫ r in 0..R, r ^ (α - 1) := by
    apply intervalIntegral.integral_congr_uIoo
    intro r hr
    rw [uIoo_of_lt hR] at hr
    have hr' : 0 < r := hr.1
    dsimp only
    calc
      r * r ^ (α - 2) = r ^ (1 : ℝ) * r ^ (α - 2) := by rw [Real.rpow_one]
      _ = r ^ (α - 1) := by
        rw [← Real.rpow_add hr']
        congr 1
        ring
  rw [he, integral_rpow (Or.inl (by linarith : -1 < α - 1))]
  have ha : α - 1 + 1 = α := by ring
  rw [ha, Real.zero_rpow hα.ne', sub_zero]

end SteklovLean.Costa
