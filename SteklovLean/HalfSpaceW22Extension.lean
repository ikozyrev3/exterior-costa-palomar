module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean
end SteklovLean
namespace SteklovLean.AllDirections
end SteklovLean.AllDirections
namespace SteklovLean.HalfSpaceBoundaryChartGeometry
end SteklovLean.HalfSpaceBoundaryChartGeometry
namespace SteklovLean.WeakDeriv
end SteklovLean.WeakDeriv

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# Explicit second-order reflection at a flat boundary

Plain even reflection is not a `W²,²` extension unless the normal derivative has zero trace.  This
module instead uses the classical three-scale lower branch
`6 f(-t) - 32 f(-t/2) + 27 f(-t/3)`.  Its coefficients match the value and the first two normal
jets at the seam.  The determinant and restricted pushforward of every rescaling are proved, giving
explicit `L²` bounds for the value, both first slots, and all four ordered second slots.  The finite
extended jet is then passed to `AllDirections.exists_bump_all_second`, so one scalar bump controls
all seven slots.

The module proves the bounded extension and common mollification of the entire displayed `L²` jet.  That the extended slots are
weak derivatives of the extended value needs the Green identities at the boundary; this is `HalfSpaceW22SeamClosure`.
-/

open MeasureTheory Set Function
open scoped Convolution ENNReal Topology ContDiff BigOperators

noncomputable section

namespace SteklovLean.HalfSpaceW22Extension

open SteklovLean
open SteklovLean.WeakDeriv
open SteklovLean.AllDirections
open SteklovLean.HalfSpaceBoundaryChartGeometry

abbrev CoordinatePlane := Fin 2 → ℝ


def upperHalfPlane : Set CoordinatePlane := {x | 0 ≤ x 0}

def openUpperHalfPlane : Set CoordinatePlane := {x | 0 < x 0}

def openLowerHalfPlane : Set CoordinatePlane := {x | x 0 < 0}

theorem measurableSet_upperHalfPlane : MeasurableSet upperHalfPlane := by
  exact measurableSet_le measurable_const (continuous_apply 0).measurable

noncomputable def normalRescale (r : ℝ) : CoordinatePlane →ₗ[ℝ] CoordinatePlane :=
  Matrix.toLin' !![-r⁻¹, 0; 0, 1]

@[simp] theorem normalRescale_apply_zero (r : ℝ) (x : CoordinatePlane) :
    normalRescale r x 0 = -r⁻¹ * x 0 := by
  simp [normalRescale, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

@[simp] theorem normalRescale_apply_one (r : ℝ) (x : CoordinatePlane) :
    normalRescale r x 1 = x 1 := by
  simp [normalRescale, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

theorem det_normalRescale (r : ℝ) :
    LinearMap.det (normalRescale r) = -r⁻¹ := by
  rw [← LinearMap.det_toMatrix']
  simp [normalRescale, Matrix.det_fin_two]

theorem measurableSet_openUpperHalfPlane : MeasurableSet openUpperHalfPlane := by
  exact measurableSet_lt (measurable_const) (continuous_apply 0).measurable

theorem measurableSet_openLowerHalfPlane : MeasurableSet openLowerHalfPlane := by
  exact measurableSet_lt (continuous_apply 0).measurable measurable_const

theorem preimage_openUpperHalfPlane_normalRescale {r : ℝ} (hr : 0 < r) :
    normalRescale r ⁻¹' openUpperHalfPlane = openLowerHalfPlane := by
  ext x
  simp only [Set.mem_preimage, openUpperHalfPlane, openLowerHalfPlane, Set.mem_ofPred_eq,
    normalRescale_apply_zero]
  rw [neg_mul, neg_pos]
  constructor <;> intro h <;> nlinarith [inv_pos.mpr hr]

theorem map_normalRescale_volume {r : ℝ} (hr : 0 < r) :
    Measure.map (normalRescale r) volume = ENNReal.ofReal r • volume := by
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume]
  · rw [det_normalRescale, inv_neg, inv_inv, abs_neg, abs_of_pos hr]
  · rw [det_normalRescale]
    exact neg_ne_zero.mpr (inv_ne_zero hr.ne')

theorem map_normalRescale_restrict_openLower {r : ℝ} (hr : 0 < r) :
    Measure.map (normalRescale r) (volume.restrict openLowerHalfPlane) =
      ENNReal.ofReal r • volume.restrict openUpperHalfPlane := by
  have hrestrict := Measure.restrict_map
    (μ := (volume : Measure CoordinatePlane))
    (LinearMap.continuous_of_finiteDimensional (normalRescale r)).measurable
    measurableSet_openUpperHalfPlane
  rw [map_normalRescale_volume hr, preimage_openUpperHalfPlane_normalRescale hr] at hrestrict
  simpa using hrestrict.symm

theorem eLpNorm_comp_normalRescale_restrict_openLower_le {r : ℝ} (hr : 0 < r)
    {q : CoordinatePlane → ℝ} (hq : MemLp q 2 (volume.restrict upperHalfPlane)) :
    eLpNorm (q ∘ normalRescale r) 2 (volume.restrict openLowerHalfPlane) ≤
      ENNReal.ofReal r ^ (1 / (2 : ℝ≥0∞)).toReal •
        eLpNorm q 2 (volume.restrict upperHalfPlane) := by
  let qUpper : CoordinatePlane → ℝ := upperHalfPlane.indicator q
  have hqUpper : MemLp qUpper 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_upperHalfPlane.nullMeasurableSet).2 hq
  have hqMap : AEStronglyMeasurable qUpper (Measure.map (normalRescale r) volume) := by
    rw [map_normalRescale_volume hr]
    exact hqUpper.aestronglyMeasurable.smul_measure (ENNReal.ofReal r)
  have hmapNorm : eLpNorm (qUpper ∘ normalRescale r) 2 volume =
      ENNReal.ofReal r ^ (1 / (2 : ℝ≥0∞)).toReal • eLpNorm qUpper 2 volume := by
    rw [← eLpNorm_map_measure hqMap
      (LinearMap.continuous_of_finiteDimensional (normalRescale r)).aemeasurable,
      map_normalRescale_volume hr,
      eLpNorm_smul_measure_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))
        _ _ hqUpper.aestronglyMeasurable]
  have heq : (q ∘ normalRescale r) =ᵐ[volume.restrict openLowerHalfPlane]
      (qUpper ∘ normalRescale r) := by
    filter_upwards [ae_restrict_mem measurableSet_openLowerHalfPlane] with x hx
    have hupper : normalRescale r x ∈ upperHalfPlane := by
      simp only [upperHalfPlane, Set.mem_ofPred_eq, normalRescale_apply_zero]
      have hinv : 0 < r⁻¹ := inv_pos.mpr hr
      have hxneg : x 0 < 0 := hx
      nlinarith [mul_neg_of_pos_of_neg hinv hxneg]
    simp [qUpper, hupper]
  calc
    eLpNorm (q ∘ normalRescale r) 2 (volume.restrict openLowerHalfPlane) =
        eLpNorm (qUpper ∘ normalRescale r) 2 (volume.restrict openLowerHalfPlane) :=
      eLpNorm_congr_ae heq
    _ ≤ eLpNorm (qUpper ∘ normalRescale r) 2 volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = ENNReal.ofReal r ^ (1 / (2 : ℝ≥0∞)).toReal • eLpNorm qUpper 2 volume := hmapNorm
    _ = _ := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_upperHalfPlane.nullMeasurableSet]

theorem memLp_comp_normalRescale_restrict_openLower {r : ℝ} (hr : 0 < r)
    {q : CoordinatePlane → ℝ} (hq : MemLp q 2 (volume.restrict upperHalfPlane)) :
    MemLp (q ∘ normalRescale r) 2 (volume.restrict openLowerHalfPlane) := by
  let qUpper : CoordinatePlane → ℝ := upperHalfPlane.indicator q
  have hqUpper : MemLp qUpper 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_upperHalfPlane.nullMeasurableSet).2 hq
  have hqMap : MemLp qUpper 2 (Measure.map (normalRescale r) volume) := by
    rw [map_normalRescale_volume hr]
    exact hqUpper.smul_measure (by finiteness)
  have hcomp : MemLp (qUpper ∘ normalRescale r) 2 volume :=
    hqMap.comp_of_map
      (LinearMap.continuous_of_finiteDimensional (normalRescale r)).aemeasurable
  have hcompLower : MemLp (qUpper ∘ normalRescale r) 2
      (volume.restrict openLowerHalfPlane) :=
    hcomp.mono_measure Measure.restrict_le_self
  apply hcompLower.ae_eq
  filter_upwards [ae_restrict_mem measurableSet_openLowerHalfPlane] with x hx
  have hupper : normalRescale r x ∈ upperHalfPlane := by
    simp only [upperHalfPlane, Set.mem_ofPred_eq, normalRescale_apply_zero]
    have hinv : 0 < r⁻¹ := inv_pos.mpr hr
    have hxneg : x 0 < 0 := hx
    nlinarith [mul_neg_of_pos_of_neg hinv hxneg]
  simp [qUpper, hupper]


/-- Number of normal differentiations in one coordinate slot. -/
def normalMultiplicity₁ (i : Fin 2) : ℕ := if i = 0 then 1 else 0


end SteklovLean.HalfSpaceW22Extension

section AxiomCheck


end AxiomCheck
