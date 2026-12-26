module

public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

/-! Change of variables for a one-dimensional parametrization carrying an
additional target-space density. This is the measure-theoretic step used to
compare the article's boundary-speed measure with a chart-density volume. -/

noncomputable section
namespace SteklovLean.Costa

open MeasureTheory
open scoped ENNReal

/-- Multiplying a source density by a target density pulled back along a
measurable map is equivalent to multiplying the pushed-forward measure by
that target density. -/
theorem map_withDensity_mul_comp_density
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (μ : Measure α) (w : α → ℝ≥0∞) (ρ : β → ℝ≥0∞)
    (hf : Measurable f) (hw : Measurable w) (hρ : Measurable ρ) :
    Measure.map f (μ.withDensity (fun x => w x * ρ (f x))) =
      (Measure.map f (μ.withDensity w)).withDensity ρ := by
  ext s hs
  rw [Measure.map_apply hf hs,
    withDensity_apply _ (hs.preimage hf),
    withDensity_apply ρ hs]
  rw [← lintegral_indicator (hs.preimage hf), ← lintegral_indicator hs]
  rw [lintegral_map (Measurable.indicator hρ hs) hf]
  calc
    _ = ∫⁻ x, w x * s.indicator ρ (f x) ∂μ := by
      apply lintegral_congr
      intro x
      by_cases hx : f x ∈ s <;>
        simp [hx]
    _ = _ := (lintegral_withDensity_eq_lintegral_mul μ hw
      ((Measurable.indicator hρ hs).comp hf)).symm

/-- One-dimensional change of variables with an additional density on the
target. If `f` is injective on a measurable parameter set, then pushing
forward speed times a target density gives Lebesgue measure on the image
weighted by that same target density. -/
theorem map_abs_deriv_withDensity_eq_withDensity_image
    {s : Set ℝ} (f f' : ℝ → ℝ) (ρ : ℝ → ℝ≥0∞)
    (hs : MeasurableSet s) (hf : Measurable f)
    (hf' : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x)
    (hinj : Set.InjOn f s)
    (hderiv : Measurable (fun x => ENNReal.ofReal |f' x|))
    (hρ : Measurable ρ) :
    Measure.map f ((volume.restrict s).withDensity
      (fun x => ENNReal.ofReal |f' x| * ρ (f x))) =
        (volume.restrict (f '' s)).withDensity ρ := by
  have hbase : Measure.map f ((volume.restrict s).withDensity
      (fun x => ENNReal.ofReal |f' x|)) = volume.restrict (f '' s) := by
    simpa only [ContinuousLinearMap.det_toSpanSingleton] using
      (MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar
        (μ := volume) hs.nullMeasurableSet
        (fun x hx => (hf' x hx).hasFDerivWithinAt) hinj)
  rw [map_withDensity_mul_comp_density f (volume.restrict s)
    (fun x => ENNReal.ofReal |f' x|) ρ hf hderiv hρ, hbase]

end SteklovLean.Costa
