module

public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import SteklovLean.Costa.CatenoidEndEstimates
public import SteklovLean.Costa.EndInversionDifferential

@[expose] public section

/-! The actual Costa catenoidal graph written in its Euclidean inverted chart. -/

noncomputable section
namespace SteklovLean.Costa

open Complex Filter Bornology
open scoped Topology ContDiff ComplexConjugate

/-- The actual lower catenoidal height correction in the unscaled Euclidean
inversion coordinate `y = x / |x|^2`. -/
def costaHalfInvertedGraphCorrection (y : ℂ) : ℝ :=
  costaHalfCompactRadialRemainder (costaCatenoidHorizontalScale * conj y)

/-- The upper catenoidal correction is the negative quarter-turn of the same
actual compactified half-end correction. -/
def costaUpperInvertedGraphCorrection (y : ℂ) : ℝ :=
  -costaHalfCompactRadialRemainder
    (costaCatenoidHorizontalScale * conj (-Complex.I * y))

theorem contDiffAt_costaHalfInvertedGraphCorrection :
    ContDiffAt ℝ ∞ costaHalfInvertedGraphCorrection 0 := by
  have harg : ContDiffAt ℝ ∞
      (fun y : ℂ => costaCatenoidHorizontalScale * conj y) 0 := by
    exact contDiffAt_const.mul Complex.conjCLE.contDiff.contDiffAt
  have harg0 : costaCatenoidHorizontalScale * conj (0 : ℂ) = 0 := by simp
  have houter : ContDiffAt ℝ ∞ costaHalfCompactRadialRemainder
      (costaCatenoidHorizontalScale * conj (0 : ℂ)) := by
    rw [harg0]
    exact contDiffAt_costaHalfCompactRadialRemainder
  exact houter.comp 0 harg

theorem contDiffAt_costaUpperInvertedGraphCorrection :
    ContDiffAt ℝ ∞ costaUpperInvertedGraphCorrection 0 := by
  have hrot : ContDiffAt ℝ ∞ (fun y : ℂ => -Complex.I * y) 0 := by
    fun_prop
  have hconj : ContDiffAt ℝ ∞ (fun y : ℂ => conj (-Complex.I * y)) 0 :=
    Complex.conjCLE.contDiff.contDiffAt.comp 0 hrot
  have harg : ContDiffAt ℝ ∞ (fun y : ℂ =>
      costaCatenoidHorizontalScale * conj (-Complex.I * y)) 0 :=
    contDiffAt_const.mul hconj
  have harg0 : costaCatenoidHorizontalScale *
      conj (-Complex.I * (0 : ℂ)) = 0 := by simp
  have houter : ContDiffAt ℝ ∞ costaHalfCompactRadialRemainder
      (costaCatenoidHorizontalScale * conj (-Complex.I * (0 : ℂ))) := by
    rw [harg0]
    exact contDiffAt_costaHalfCompactRadialRemainder
  exact (houter.comp 0 harg).neg

theorem conj_endInversion_eq_inv (u : ℂ) :
    conj (endInversion u) = u⁻¹ := by
  have hnorm : (‖u‖ ^ 2 : ℝ) = u.normSq :=
    (Complex.normSq_eq_norm_sq u).symm
  have hmap : conj ((‖u‖ ^ 2)⁻¹ • u) = (‖u‖ ^ 2)⁻¹ • conj u := by
    change (Complex.conjCLE : ℂ →L[ℝ] ℂ) ((‖u‖ ^ 2)⁻¹ • u) = _
    exact map_smul _ _ _
  rw [endInversion, hmap]
  change (((‖u‖ ^ 2)⁻¹ : ℝ) : ℂ) * conj u = u⁻¹
  calc
    _ = (((u.normSq)⁻¹ : ℝ) : ℂ) * conj u := by
      congr 1
      rw [hnorm]
    _ = conj u * (((u.normSq)⁻¹ : ℝ) : ℂ) := by ring
    _ = u⁻¹ := by rw [Complex.inv_def]

/-- The logarithm-subtracted actual Costa graph is exactly the general
logarithmic graph model outside a compact set, with its nonzero Costa slope
and the actual inverted height correction. -/
theorem costaHalfGraphHeight_eventually_eq_endInversionGraphHeight :
    costaHalfGraphHeight =ᶠ[cobounded ℂ]
      endInversionGraphHeight (-costaCatenoidLogCoefficient) 0
        costaHalfInvertedGraphCorrection := by
  filter_upwards [costaHalfGraphHeight_radial_eventuallyEq,
    eventually_cobounded_le_norm (E := ℂ) 1] with u hradial hnorm
  have hu : u ≠ 0 := by
    intro h
    norm_num [h] at hnorm
  have hinv : costaCatenoidHorizontalInversion u =
      costaCatenoidHorizontalScale * conj (endInversion u) := by
    rw [costaCatenoidHorizontalInversion, conj_endInversion_eq_inv]
    simp [div_eq_mul_inv]
  rw [endInversionGraphHeight_eq_article]
  simp only [add_zero]
  change costaHalfGraphHeight u =
      -costaCatenoidLogCoefficient * Real.log ‖u‖ +
      costaHalfCompactRadialRemainder
        (costaCatenoidHorizontalScale * conj (endInversion u))
  rw [← hinv]
  linear_combination hradial

theorem endInversion_neg_I_mul (u : ℂ) :
    endInversion (-Complex.I * u) = -Complex.I * endInversion u := by
  have hnorm : ‖-Complex.I * u‖ = ‖u‖ := by simp
  rw [endInversion, endInversion, hnorm]
  change (((‖u‖ ^ 2)⁻¹ : ℝ) : ℂ) * (-Complex.I * u) =
    -Complex.I * ((((‖u‖ ^ 2)⁻¹ : ℝ) : ℂ) * u)
  ring

theorem endInversionGraphHeight_negI_eq_neg
    (a : ℝ) (hLower hUpper : ℂ → ℝ) (u : ℂ)
    (hUpperDef : ∀ y, hUpper y = -hLower (-Complex.I * y)) :
    endInversionGraphHeight (-a) 0 hLower (-Complex.I * u) =
      -endInversionGraphHeight a 0 hUpper u := by
  rw [endInversionGraphHeight_eq_article, endInversionGraphHeight_eq_article]
  rw [endInversion_neg_I_mul]
  rw [hUpperDef]
  have hnorm : ‖-Complex.I * u‖ = ‖u‖ := by simp
  rw [hnorm]
  ring

/-- The actual upper Costa catenoidal height is the other signed instance of
the inverted logarithmic graph model, outside a compact set. -/
theorem costaUpperGraphHeight_eventually_eq_endInversionGraphHeight :
    costaUpperGraphHeight =ᶠ[cobounded ℂ]
      endInversionGraphHeight costaCatenoidLogCoefficient 0
        costaUpperInvertedGraphCorrection := by
  filter_upwards [tendsto_negative_quarter_turn_cobounded.eventually
    costaHalfGraphHeight_eventually_eq_endInversionGraphHeight] with u hmodel
  change -costaHalfGraphHeight (-Complex.I * u) = _
  calc
    _ = -endInversionGraphHeight (-costaCatenoidLogCoefficient) 0
        costaHalfInvertedGraphCorrection (-Complex.I * u) := by rw [hmodel]
    _ = endInversionGraphHeight costaCatenoidLogCoefficient 0
        costaUpperInvertedGraphCorrection u := by
      have h := endInversionGraphHeight_negI_eq_neg
        costaCatenoidLogCoefficient costaHalfInvertedGraphCorrection
        costaUpperInvertedGraphCorrection u (by intro y; rfl)
      simpa only [neg_neg] using congrArg (fun z : ℝ => -z) h


theorem norm_endInversion {y : ℂ} (hy : y ≠ 0) :
    ‖endInversion y‖ = ‖y‖⁻¹ := by
  rw [endInversion, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (‖y‖ : ℝ)))]
  have hyNorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  field_simp

/-- Euclidean inversion sends a punctured neighborhood of the compactified
point to the cobounded horizontal end. -/
theorem tendsto_endInversion_nhdsWithin_cobounded :
    Tendsto endInversion (𝓝[≠] (0 : ℂ)) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  apply tendsto_atTop.2
  intro R
  have hinv : Tendsto (fun y : ℂ => ‖y‖⁻¹) (𝓝[≠] (0 : ℂ)) atTop :=
    tendsto_norm_nhdsNE_zero.inv_tendsto_nhdsGT_zero
  filter_upwards [hinv.eventually (eventually_gt_atTop R), self_mem_nhdsWithin] with y hy hmem
  have hy0 : y ≠ 0 := by simpa using hmem
  simpa [norm_endInversion hy0] using le_of_lt hy


end SteklovLean.Costa
