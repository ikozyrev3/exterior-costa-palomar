module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.RealBoundaryNormalForm

@[expose] public section

/-! The actual article curve induces a boundary arclength measure by pushing
forward Lebesgue measure weighted by its speed.  The full-period
homeomorphism makes this a measure on the whole geometric frontier, rather
than a measure on a chart fragment. -/

noncomputable section
set_option linter.style.haveILetI false
namespace SteklovLean.Costa

open MeasureTheory Set
open scoped ContDiff Topology

/-- Arclength measure induced by a parametrized curve on a parameter interval.
The density is the speed in the chosen parameter. -/
def costaParametricArclengthMeasure {β : Type*} [MeasurableSpace β]
    (a b : ℝ) (γ : ℝ → β) (speed : ℝ → ENNReal) : Measure β :=
  Measure.map γ ((volume.restrict (Ioc a b)).withDensity speed)

/-- Integration against the pushed-forward arclength measure is exactly the
parameter integral with the speed density. -/
theorem costaParametricArclengthMeasure_lintegral {β : Type*}
    [MeasurableSpace β] (a b : ℝ) (γ : ℝ → β) (speed : ℝ → ENNReal)
    (f : β → ENNReal) (hf : Measurable f) (hγ : Measurable γ)
    (hspeed : Measurable speed) :
    ∫⁻ q, f q ∂costaParametricArclengthMeasure a b γ speed =
      ∫⁻ t in Ioc a b, speed t * f (γ t) ∂volume := by
  calc
    ∫⁻ q, f q ∂costaParametricArclengthMeasure a b γ speed =
        ∫⁻ t, f (γ t) ∂(volume.restrict (Ioc a b)).withDensity speed := by
      rw [costaParametricArclengthMeasure]
      exact MeasureTheory.lintegral_map hf hγ
    _ = ∫⁻ t, speed t * f (γ t) ∂volume.restrict (Ioc a b) :=
      MeasureTheory.lintegral_withDensity_eq_lintegral_mul
        (volume.restrict (Ioc a b)) hspeed (hf.comp hγ)
    _ = ∫⁻ t in Ioc a b, speed t * f (γ t) ∂volume := rfl

/-- Bochner integration against parametric arclength is the signed
parameter integral with the real speed. Integrability of the boundary
function is stated against the pushed-forward measure, so no boundedness or
sign restriction is hidden in the change of variables. -/
theorem costaParametricArclengthMeasure_integral {β : Type*}
    [MeasurableSpace β] (a b : ℝ) (γ : ℝ → β) (speed : ℝ → ENNReal)
    (f : β → ℝ) (hf : Integrable f (costaParametricArclengthMeasure a b γ speed))
    (hγ : Measurable γ) (hspeed : Measurable speed)
    (hfinite : ∀ᵐ t ∂(volume.restrict (Ioc a b)), speed t < (⊤ : ENNReal)) :
    ∫ q, f q ∂costaParametricArclengthMeasure a b γ speed =
      ∫ t in Ioc a b, (speed t).toReal * f (γ t) ∂volume := by
  rw [costaParametricArclengthMeasure]
  rw [MeasureTheory.integral_map hγ.aemeasurable hf.aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul hspeed hfinite]
  simp only [smul_eq_mul]

/-- The interval representatives in one full period cover the additive circle.
Thus the article's global parameter represents every point of the actual
frontier on the half-open period. -/
theorem costaAddCircleIoc_parameter_bijective {β : Type*}
    [TopologicalSpace β] (p : ℝ) (hp : 0 < p)
    (e : AddCircle p ≃ₜ β) :
    Function.Bijective (fun t : Ioc 0 p => e (t.1 : AddCircle p)) := by
  letI : Fact (0 < p) := ⟨hp⟩
  constructor
  · intro s t hst
    have hs : s.1 ∈ Ioc 0 (0 + p) := by simpa only [zero_add] using s.2
    have ht : t.1 ∈ Ioc 0 (0 + p) := by simpa only [zero_add] using t.2
    apply Subtype.ext
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc hs ht).mp (e.injective hst)
  · intro q
    let s' : Ioc 0 (0 + p) := (AddCircle.equivIoc p 0) (e.symm q)
    let s : Ioc 0 p := ⟨s'.1, by simpa only [zero_add] using s'.2⟩
    refine ⟨s, ?_⟩
    have hrepr : (s.1 : AddCircle p) = e.symm q := by
      dsimp [s, s']
      exact AddCircle.coe_equivIoc (p := p) (a := 0) (y := e.symm q)
    change e (s.1 : AddCircle p) = q
    rw [hrepr]
    exact e.apply_symm_apply q


/-- A concrete measure on the whole Costa hole frontier obtained from the
article's global angular curve.  The density is the norm of the derivative of
the complex lift, which is the speed in the induced flat boundary metric. -/
def costaPhysicalHoleBoundaryArticleArclengthMeasure
    (ε : ℝ) (e : AddCircle (2 * Real.pi) ≃ₜ CostaPhysicalHoleBoundary ε)
    (z : ℝ → ℂ) : Measure (CostaPhysicalHoleBoundary ε) :=
  costaParametricArclengthMeasure 0 (2 * Real.pi)
    (fun t => e (t : AddCircle (2 * Real.pi)))
    (fun t => ENNReal.ofReal ‖deriv z t‖)

/-- The integral of any measurable nonnegative boundary density with respect
to the induced article arclength measure equals its full-period parameter
integral.  The measure is supported on the entire physical frontier because
the additive-circle map is a homeomorphism. -/
theorem costaPhysicalHoleBoundaryArticleArclengthMeasure_lintegral
    (ε : ℝ) (e : AddCircle (2 * Real.pi) ≃ₜ CostaPhysicalHoleBoundary ε)
    (z : ℝ → ℂ)
    (hz : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) z)
    (f : CostaPhysicalHoleBoundary ε → ENNReal)
    (hf : Measurable f) :
    ∫⁻ q, f q ∂costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z =
      ∫⁻ t in Ioc 0 (2 * Real.pi),
        ENNReal.ofReal ‖deriv z t‖ * f (e (t : AddCircle (2 * Real.pi))) ∂volume := by
  exact costaParametricArclengthMeasure_lintegral
    0 (2 * Real.pi) (fun t => e (t : AddCircle (2 * Real.pi)))
    (fun t => ENNReal.ofReal ‖deriv z t‖) f hf
    ((e.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))).measurable)
    (ENNReal.measurable_ofReal.comp
      ((hz.continuous_deriv (by simp)).norm.measurable))

/-- Full-boundary signed integration against the article arclength measure.
For an integrable real boundary datum, its integral is the ordinary
full-period integral of the pulled-back datum times the actual lift speed. -/
theorem costaPhysicalHoleBoundaryArticleArclengthMeasure_integral
    (ε : ℝ) (e : AddCircle (2 * Real.pi) ≃ₜ CostaPhysicalHoleBoundary ε)
    (z : ℝ → ℂ)
    (hz : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) z)
    (f : CostaPhysicalHoleBoundary ε → ℝ)
    (hf : Integrable f (costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z)) :
    ∫ q, f q ∂costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z =
      ∫ t in Ioc 0 (2 * Real.pi),
        ‖deriv z t‖ * f (e (t : AddCircle (2 * Real.pi))) ∂volume := by
  have h := costaParametricArclengthMeasure_integral
    0 (2 * Real.pi) (fun t => e (t : AddCircle (2 * Real.pi)))
    (fun t => ENNReal.ofReal ‖deriv z t‖) f hf
    ((e.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))).measurable)
    (ENNReal.measurable_ofReal.comp
      ((hz.continuous_deriv (by simp)).norm.measurable)
    ) (by
      filter_upwards with t
      exact ENNReal.ofReal_lt_top)
  simpa [costaPhysicalHoleBoundaryArticleArclengthMeasure,
    costaParametricArclengthMeasure] using h

/-- For this arclength measure, the total mass is the article curve's
full-period speed integral. -/
theorem costaPhysicalHoleBoundaryArticleArclengthMeasure_mass
    (ε : ℝ) (e : AddCircle (2 * Real.pi) ≃ₜ CostaPhysicalHoleBoundary ε)
    (z : ℝ → ℂ)
    (hz : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) z) :
    costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z univ =
      ∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal ‖deriv z t‖ ∂volume := by
  calc
    costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z univ =
        ∫⁻ q, (1 : ENNReal) ∂
          costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z :=
      (MeasureTheory.lintegral_one).symm
    _ = ∫⁻ t in Ioc 0 (2 * Real.pi),
          ENNReal.ofReal ‖deriv z t‖ * 1 ∂volume :=
      costaPhysicalHoleBoundaryArticleArclengthMeasure_lintegral
        ε e z hz (fun _ => 1) measurable_const
    _ = ∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal ‖deriv z t‖ ∂volume := by
      simp


end SteklovLean.Costa
