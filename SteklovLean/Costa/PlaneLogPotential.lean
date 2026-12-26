module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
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
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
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
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! Actual Euclidean logarithmic potential and derivatives off zero.
The identification with the singular part of the periodic Green kernel is not made here. -/
noncomputable section
namespace SteklovLean.Costa
open InnerProductSpace Laplacian
open scoped RealInnerProductSpace

def costaPlaneLogPotential (z : ℂ) : ℝ := (4 * Real.pi)⁻¹ * Real.log (‖z‖ ^ 2)

def costaPlaneLogGradient (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (2 * Real.pi)⁻¹ • ((‖z‖ ^ 2)⁻¹ • innerSL ℝ z)

lemma costaPlaneLogPotential_hasFDerivAt {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt costaPlaneLogPotential (costaPlaneLogGradient z) z := by
  have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).const_smul ((4 * Real.pi)⁻¹)
  convert! h using 1
  ext v
  simp [costaPlaneLogGradient, smul_eq_mul, innerSL_apply_apply]
  field_simp <;> ring

lemma costaPlaneLogPotential_fderiv {z : ℂ} (hz : z ≠ 0) :
    fderiv ℝ costaPlaneLogPotential z = costaPlaneLogGradient z :=
  (costaPlaneLogPotential_hasFDerivAt hz).fderiv

lemma costaPlaneLogGradient_differentiableAt {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℝ costaPlaneLogGradient z := by
  have h : DifferentiableAt ℝ (fun w : ℂ ↦ (‖w‖ ^ 2)⁻¹) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.differentiableAt.inv
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  exact (h.smul (innerSL ℝ).differentiableAt).const_smul ((2 * Real.pi)⁻¹)

def costaPlaneLogHessian (z : ℂ) : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  fderiv ℝ costaPlaneLogGradient z


set_option synthInstance.maxHeartbeats 120000 in
lemma costaPlaneLogHessian_apply {z : ℂ} (hz : z ≠ 0) (v w : ℂ) :
    costaPlaneLogHessian z v w = (2 * Real.pi)⁻¹ *
      ((‖z‖ ^ 2)⁻¹ * inner ℝ v w -
        2 * (‖z‖ ^ 2)⁻¹ ^ 2 * inner ℝ z v * inner ℝ z w) := by
  have hg := (hasDerivAt_inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).comp_hasFDerivAt z
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h := (hg.smul (innerSL ℝ).hasFDerivAt).const_smul ((2 * Real.pi)⁻¹)
  have he := congrArg (fun D : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) ↦ D v w) h.fderiv
  change costaPlaneLogHessian z v w = _ at he
  rw [he]
  simp [innerSL, ContinuousLinearMap.smulRight_apply, smul_eq_mul, inv_pow]
  ring

lemma costaPlaneLog_innerSL_norm_le (z : ℂ) : ‖innerSL ℝ z‖ ≤ ‖z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z)
  intro v
  exact norm_inner_le_norm z v

lemma costaPlaneLogGradient_norm_le {z : ℂ} (hz : z ≠ 0) :
    ‖costaPlaneLogGradient z‖ ≤ (2 * Real.pi)⁻¹ * ‖z‖⁻¹ := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hc : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (by positivity)
  change ‖(2 * Real.pi)⁻¹ • ((‖z‖ ^ 2)⁻¹ • innerSL ℝ z)‖ ≤ _
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hc, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hp))]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * ((‖z‖ ^ 2)⁻¹ * ‖z‖) := by
      gcongr
      exact costaPlaneLog_innerSL_norm_le z
    _ = _ := by field_simp <;> ring


lemma costaPlaneLogPotential_eq_log_norm (z : ℂ) :
    costaPlaneLogPotential z = (2 * Real.pi)⁻¹ * Real.log ‖z‖ := by
  rw [costaPlaneLogPotential, Real.log_pow]
  field_simp <;> ring


set_option synthInstance.maxHeartbeats 120000 in
lemma costaPlaneLogHessian_apply_norm_le {z : ℂ} (hz : z ≠ 0) (v w : ℂ) :
    ‖costaPlaneLogHessian z v w‖ ≤
      3 * (2 * Real.pi)⁻¹ * (‖z‖ ^ 2)⁻¹ * ‖v‖ * ‖w‖ := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hc : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (by positivity)
  have hg : 0 < (‖z‖ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hr)
  calc
    _ = (2 * Real.pi)⁻¹ * ‖(‖z‖ ^ 2)⁻¹ * inner ℝ v w -
        2 * (‖z‖ ^ 2)⁻¹ ^ 2 * inner ℝ z v * inner ℝ z w‖ := by
      rw [costaPlaneLogHessian_apply hz, norm_mul, Real.norm_eq_abs, abs_of_pos hc]
    _ ≤ (2 * Real.pi)⁻¹ * (‖(‖z‖ ^ 2)⁻¹ * inner ℝ v w‖ +
        ‖2 * (‖z‖ ^ 2)⁻¹ ^ 2 * inner ℝ z v * inner ℝ z w‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hc.le
    _ = (2 * Real.pi)⁻¹ * ((‖z‖ ^ 2)⁻¹ * ‖inner ℝ v w‖ +
        2 * (‖z‖ ^ 2)⁻¹ ^ 2 * ‖inner ℝ z v‖ * ‖inner ℝ z w‖) := by
      simp [norm_mul, Real.norm_eq_abs, abs_of_pos hg]
    _ ≤ (2 * Real.pi)⁻¹ * ((‖z‖ ^ 2)⁻¹ * (‖v‖ * ‖w‖) +
        2 * (‖z‖ ^ 2)⁻¹ ^ 2 * (‖z‖ * ‖v‖) * (‖z‖ * ‖w‖)) := by
      gcongr
      · exact norm_inner_le_norm v w
      · exact norm_inner_le_norm z v
      · exact norm_inner_le_norm z w
    _ = _ := by field_simp [hr.ne'] <;> ring

lemma costaPlaneLogHessian_norm_le {z : ℂ} (hz : z ≠ 0) :
    ‖costaPlaneLogHessian z‖ ≤ 3 * (2 * Real.pi)⁻¹ * (‖z‖ ^ 2)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  exact costaPlaneLogHessian_apply_norm_le hz v w


end SteklovLean.Costa
