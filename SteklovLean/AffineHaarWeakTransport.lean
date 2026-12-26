module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.WeakDeriv

@[expose] public section

/-!
# Affine transport with the actual Haar measure

A linear change of basis followed by translation determines a positive finite
Haar scaling factor. We construct the resulting bounded L² pullback and transport
local weak derivatives to the exact affine image of their test domain. No
volume-preserving hypothesis or boundary trace is supplied.
-/

noncomputable section

open MeasureTheory Set Filter Function
open scoped ContDiff Topology ENNReal

namespace SteklovLean.AffineHaarWeakTransport

open WeakDeriv

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
  (L : E ≃L[ℝ] F) (a : F)

/-- The actual coordinate change, including its affine displacement. -/
def affine : E ≃ₜ F := L.toHomeomorph.trans (Homeomorph.addRight a)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem affine_apply (x : E) : affine L a x = L x + a := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem affine_symm_apply (y : F) : (affine L a).symm y = L.symm (y - a) := by
  apply (affine L a).injective
  simp only [Homeomorph.apply_symm_apply, affine_apply, L.apply_symm_apply, sub_add_cancel]

/-- The factor is determined by the two actual Haar measures and the
chosen linear map. It is independent of the subsequent translation. -/
def haarFactor : ℝ≥0∞ := (Measure.map L μ).addHaarScalarFactor ν

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem haarFactor_pos : 0 < haarFactor μ ν L := by
  let _ := L.isAddHaarMeasure_map μ
  change (0 : ℝ≥0∞) < ((Measure.map L μ).addHaarScalarFactor ν : ℝ≥0∞)
  exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (Measure.map L μ) ν

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem haarFactor_ne_top : haarFactor μ ν L ≠ (⊤ : ℝ≥0∞) := ENNReal.coe_ne_top

omit [FiniteDimensional ℝ E] in
/-- Haar uniqueness derives the true Jacobian factor; translation
preserves it. In particular the factor is not assumed to be one. -/
theorem map_affine : Measure.map (affine L a) μ = haarFactor μ ν L • ν := by
  let _ := L.isAddHaarMeasure_map μ
  have hlin : Measure.map L μ = haarFactor μ ν L • ν :=
    Measure.isAddLeftInvariant_eq_smul (Measure.map L μ) ν
  change Measure.map ((fun y ↦ y + a) ∘ L) μ = _
  have hm : Measurable (fun y : F ↦ y + a) := by fun_prop
  rw [← Measure.map_map hm L.continuous.measurable,
    hlin, Measure.map_smul, map_add_right_eq_self]
  exact hm.aemeasurable

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem inverse_factor_ne_top : (haarFactor μ ν L)⁻¹ ≠ (⊤ : ℝ≥0∞) := by
  simp only [ENNReal.inv_ne_top]
  exact (haarFactor_pos μ ν L).ne'

omit [FiniteDimensional ℝ E] in
theorem target_le_scaled_map : ν ≤ (haarFactor μ ν L)⁻¹ • Measure.map (affine L a) μ := by
  rw [map_affine μ ν L a, smul_smul, ENNReal.inv_mul_cancel (haarFactor_pos μ ν L).ne'
    (haarFactor_ne_top μ ν L), one_smul]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [μ.IsAddHaarMeasure] in
theorem symm_measurePreserving :
    MeasurePreserving (affine L a).symm (Measure.map (affine L a) μ) μ := by
  exact MeasurePreserving.symm (affine L a).toMeasurableEquiv
    ⟨(affine L a).continuous.measurable, rfl⟩

/-- Coordinate pullback of an L² class into the prescribed target Haar
measure, with the measure comparison derived from the affine map. -/
def transportL2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν :=
  (Lp.LpToLpOfMeasureLeSMul (inverse_factor_ne_top μ ν L)
    (target_le_scaled_map μ ν L a)).comp
      (Lp.compMeasurePreservingₗᵢ ℝ (affine L a).symm
        (symm_measurePreserving μ L a)).toContinuousLinearMap

omit [FiniteDimensional ℝ E] in
/-- The map represents the actual inverse-coordinate composition of any
a.e. representative, without pointwise regularity assumptions. -/
theorem transportL2_coe_ae (f : Lp ℝ 2 μ) {g : E → ℝ} (hfg : (f : E → ℝ) =ᵐ[μ] g) :
    (transportL2 μ ν L a f : F → ℝ) =ᵐ[ν] g ∘ (affine L a).symm := by
  have hdom := target_le_scaled_map μ ν L a
  have hp := symm_measurePreserving μ L a
  have hfirst := Lp.coeFn_LpToLpOfMeasureLeSMul (inverse_factor_ne_top μ ν L) hdom
    (Lp.compMeasurePreserving (affine L a).symm hp f)
  have hsecond := (Measure.absolutelyContinuous_of_le_smul hdom).ae_eq
    ((Lp.coeFn_compMeasurePreserving f hp).trans (hp.quasiMeasurePreserving.ae_eq_comp hfg))
  exact hfirst.trans hsecond

/-- Transporting back by the inverse affine coordinates recovers the original L² class. -/
theorem transportL2_inverse (f : Lp ℝ 2 μ) :
    transportL2 ν μ L.symm (-L.symm a) (transportL2 μ ν L a f) = f := by
  apply Lp.ext
  have hf := transportL2_coe_ae μ ν L a f
    (.rfl : (f : E → ℝ) =ᵐ[μ] f)
  have hb := transportL2_coe_ae ν μ L.symm (-L.symm a)
    (transportL2 μ ν L a f) hf
  filter_upwards [hb] with x hx
  rw [hx]
  simp [affine_symm_apply]


omit [FiniteDimensional ℝ F] [BorelSpace F] [ν.IsAddHaarMeasure] in
theorem weakLine_of_smul_measure {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ (⊤ : ℝ≥0∞))
    {f g : F → ℝ} {v : F} {U : Set F} (H : HasWeakLineDerivAtOn (c • ν) f g v U) :
    HasWeakLineDerivAtOn ν f g v U := by
  intro φ hφ hφc hφU
  have h := H φ hφ hφc hφU
  simp only [integral_smul_measure, smul_eq_mul] at h
  apply mul_left_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hc, hct⟩)
  simpa only [mul_neg] using h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [μ.IsAddHaarMeasure] in
theorem weakLine_affine_map {f g : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOn μ f g v U) :
    HasWeakLineDerivAtOn (Measure.map (affine L a) μ)
      (f ∘ (affine L a).symm) (g ∘ (affine L a).symm) (L v) (affine L a '' U) := by
  intro φ hφ hφc hφU
  let T := affine L a
  have hT : ContDiff ℝ ∞ (T : E → F) := L.contDiff.add contDiff_const
  have ht : tsupport (φ ∘ T) ⊆ U := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hφU (tsupport_comp_subset_preimage φ T.continuous hx)
    exact T.injective hyx ▸ hy
  have hdT (x : E) : HasFDerivAt (T : E → F) L.toContinuousLinearMap x :=
    L.hasFDerivAt.add_const a
  have hchain (x : E) : fderiv ℝ (φ ∘ T) x v = fderiv ℝ φ (T x) (L v) := by
    rw [fderiv_comp x (hφ.differentiable (by simp) (T x)) (hdT x).differentiableAt,
      (hdT x).fderiv, ContinuousLinearMap.comp_apply]
    rfl
  have Ht := H (φ ∘ T) (hφ.comp hT)
    (hφc.comp_isClosedEmbedding T.isClosedEmbedding) ht
  rw [T.measurableEmbedding.integral_map, T.measurableEmbedding.integral_map]
  simp only [hchain] at Ht
  simpa only [comp_apply, T, Homeomorph.symm_apply_apply] using Ht

omit [FiniteDimensional ℝ E] in
/-- Local weak derivatives transport to the affine image of their exact
test domain with the chosen target Haar measure. The scale cancels in both
integration-by-parts terms, after being derived from Haar uniqueness. -/
theorem weakLine_affine {f g : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOn μ f g v U) :
    HasWeakLineDerivAtOn ν (f ∘ (affine L a).symm) (g ∘ (affine L a).symm)
      (L v) (affine L a '' U) := by
  apply weakLine_of_smul_measure ν (haarFactor_pos μ ν L).ne' (haarFactor_ne_top μ ν L)
  rw [← map_affine μ ν L a]
  exact weakLine_affine_map μ L a H


end SteklovLean.AffineHaarWeakTransport
