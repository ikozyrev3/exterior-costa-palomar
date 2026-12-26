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

/-! Integrability and exact tails of radial powers on the actual complex plane. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set

def costaPlaneExterior (ρ : ℝ) : Set ℂ := {z | ρ < ‖z‖}

lemma costaPlaneExterior_measurable (ρ : ℝ) : MeasurableSet (costaPlaneExterior ρ) :=
  measurableSet_lt measurable_const measurable_norm

lemma costaPlane_integral_exterior_radial (f : ℝ → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (∫ z : ℂ in costaPlaneExterior ρ, f ‖z‖) = 2 * Real.pi * ∫ r : ℝ in Ioi ρ, r * f r := by
  have h := integral_fun_norm_addHaar (volume : Measure ℂ) ((Ioi ρ).indicator f)
  have he : (fun z : ℂ ↦ (Ioi ρ).indicator f ‖z‖) =
      (costaPlaneExterior ρ).indicator (fun z ↦ f ‖z‖) := by
    funext z
    simp [Set.indicator, costaPlaneExterior] <;> rfl
  rw [he, integral_indicator (costaPlaneExterior_measurable ρ)] at h
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul] at h
  have he' : (fun r : ℝ ↦ r * (Ioi ρ).indicator f r) = (Ioi ρ).indicator (fun r ↦ r * f r) := by
    funext r
    by_cases hr : r ∈ Ioi ρ <;> simp [hr]
  rw [he', setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hρ] at h
  simpa [Measure.real, Complex.volume_ball, smul_eq_mul, mul_assoc] using h

lemma costaReal_radial_tail_product (α r : ℝ) (hr : 0 < r) :
    r * r ^ (α - 3) = r ^ (α - 2) := by
  calc
    _ = r ^ (1 : ℝ) * r ^ (α - 3) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hr]; congr 1; ring

lemma costaPlane_exterior_rpow_integrable (α ρ : ℝ) (hα : α < 1) (hρ : 0 < ρ) :
    IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (α - 3)) (costaPlaneExterior ρ) volume := by
  rw [← integrable_indicator_iff (costaPlaneExterior_measurable ρ)]
  have he : (costaPlaneExterior ρ).indicator (fun z : ℂ ↦ ‖z‖ ^ (α - 3)) =
      fun z : ℂ ↦ (Ioi ρ).indicator (fun r : ℝ ↦ r ^ (α - 3)) ‖z‖ := by
    funext z
    simp [Set.indicator, costaPlaneExterior] <;> rfl
  rw [he, integrable_fun_norm_addHaar (volume : Measure ℂ)]
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
  have hi := integrableOn_Ioi_rpow_of_lt (by linarith : α - 2 < -1) hρ
  have hg : Integrable ((Ioi ρ).indicator (fun r : ℝ ↦ r ^ (α - 2))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hi
  apply hg.integrableOn.congr_fun _ measurableSet_Ioi
  intro r hr
  by_cases hrρ : r ∈ Ioi ρ
  · simp only [indicator_of_mem hrρ]
    exact (costaReal_radial_tail_product α r hr).symm
  · simp [hrρ]

lemma costaPlane_integral_exterior_rpow (α ρ : ℝ) (hα : α < 1) (hρ : 0 < ρ) :
    (∫ z : ℂ in costaPlaneExterior ρ, ‖z‖ ^ (α - 3)) =
      2 * Real.pi * (ρ ^ (α - 1) / (1 - α)) := by
  change (∫ z : ℂ in costaPlaneExterior ρ, (fun r : ℝ ↦ r ^ (α - 3)) ‖z‖) = _
  rw [costaPlane_integral_exterior_radial (fun r : ℝ ↦ r ^ (α - 3)) ρ hρ.le]
  have he : (∫ r : ℝ in Ioi ρ, r * r ^ (α - 3)) = ∫ r : ℝ in Ioi ρ, r ^ (α - 2) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    exact costaReal_radial_tail_product α r (hρ.trans hr)
  rw [he, integral_Ioi_rpow_of_lt (by linarith : α - 2 < -1) hρ]
  have ha : α - 2 + 1 = α - 1 := by ring
  rw [ha]
  congr 1
  rw [show 1 - α = -(α - 1) by ring, div_neg]
  ring

end SteklovLean.Costa
