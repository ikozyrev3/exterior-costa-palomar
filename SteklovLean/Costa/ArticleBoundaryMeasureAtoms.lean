module

public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import SteklovLean.Costa.ArticleRobinBoundaryArclengthMeasure
public import SteklovLean.Costa.ArticleRobinBoundaryRiemannianMeasure

@[expose] public section

/-! Point masses of the two competing Costa boundary measures vanish.  This
is the measure-theoretic seam fact needed when a full period is covered by
open chart patches. -/

noncomputable section
set_option linter.style.haveILetI false
namespace SteklovLean.Costa

open MeasureTheory Set Manifold
open scoped Topology ContDiff ENNReal

/-- Article arclength has no point masses: the full-period circle parameter
is injective on its half-open fundamental interval, and its speed-weighted
Lebesgue measure assigns zero mass to a singleton parameter. -/
theorem costaPhysicalHoleBoundaryArticleArclengthMeasure_singleton_eq_zero
    (e : AddCircle (2 * Real.pi) ≃ₜ CostaPhysicalHoleBoundary ε)
    (z : ℝ → ℂ)
    (q : CostaPhysicalHoleBoundary ε) :
    costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z {q} = 0 := by
  let p : ℝ := 2 * Real.pi
  have hp : 0 < p := by dsimp [p]; positivity
  let γ : ℝ → CostaPhysicalHoleBoundary ε :=
    fun t => e (t : AddCircle p)
  let γIoc : Ioc 0 p → CostaPhysicalHoleBoundary ε := fun t => γ t
  have hγmeas : Measurable γ := by
    change Measurable (fun t : ℝ => e (t : AddCircle p))
    exact (e.continuous.comp (AddCircle.continuous_mk' p)).measurable
  have hγIocBij : Function.Bijective γIoc := by
    dsimp [γIoc, γ, p]
    exact costaAddCircleIoc_parameter_bijective _ (by positivity) e
  obtain ⟨t₀, ht₀⟩ := hγIocBij.2 q
  have hpre : (γ ⁻¹' ({q} : Set (CostaPhysicalHoleBoundary ε))) ∩ Ioc 0 p =
      {t₀.1} := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨hγt, ht⟩
      have heq : γIoc ⟨t, ht⟩ = γIoc t₀ := by
        simpa [γIoc, γ] using hγt.trans ht₀.symm
      exact congrArg Subtype.val (hγIocBij.1 heq)
    · intro h
      subst t
      exact ⟨by simpa [γIoc, γ] using ht₀, t₀.2⟩
  have hbasePre : (volume.restrict (Ioc 0 p)) (γ ⁻¹' ({q} : Set _)) = 0 := by
    rw [Measure.restrict_apply (hγmeas (measurableSet_singleton q)), hpre]
    simp
  have hparamPre : ((volume.restrict (Ioc 0 p)).withDensity
      (fun t => ENNReal.ofReal ‖deriv z t‖)) (γ ⁻¹' ({q} : Set _)) = 0 :=
    (withDensity_absolutelyContinuous _ _) hbasePre
  change Measure.map γ ((volume.restrict (Ioc 0 p)).withDensity
      (fun t => ENNReal.ofReal ‖deriv z t‖)) {q} = 0
  rw [Measure.map_apply hγmeas (measurableSet_singleton q)]
  exact hparamPre

/-- The article's half-open full-period arclength measure is unchanged when
the period seam is omitted.  Lebesgue measure assigns the seam zero mass, and
the speed-weighted parameter measure is absolutely continuous with respect
to it. -/
theorem costaPhysicalHoleBoundaryArticleArclengthMeasure_eq_openPeriod
    (e : AddCircle (2 * Real.pi) ≃ₜ CostaPhysicalHoleBoundary ε)
    (z : ℝ → ℂ) :
    costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z =
      Measure.map (fun t : ℝ => e (t : AddCircle (2 * Real.pi)))
        ((volume.restrict (Ioo 0 (2 * Real.pi))).withDensity
          (fun t => ENNReal.ofReal ‖deriv z t‖)) := by
  have hbase : volume.restrict (Ioc 0 (2 * Real.pi)) =
      volume.restrict (Ioo 0 (2 * Real.pi)) :=
    Measure.restrict_congr_set
      (MeasureTheory.Ioo_ae_eq_Ioc (μ := volume) (a := 0) (b := 2 * Real.pi)).symm
  have hweight := congrArg (fun μ : Measure ℝ =>
    μ.withDensity (fun t => ENNReal.ofReal ‖deriv z t‖)) hbase
  change Measure.map (fun t : ℝ => e (t : AddCircle (2 * Real.pi)))
      ((volume.restrict (Ioc 0 (2 * Real.pi))).withDensity
        (fun t => ENNReal.ofReal ‖deriv z t‖)) = _
  rw [hweight]


/-- The canonical Riemannian volume of the actual Costa frontier has no point
masses. In a genuine chart, each singleton is the image of a Lebesgue-null
singleton under the chart density formula. -/
theorem costaPhysicalHoleBoundaryRiemannianMeasure_singleton_eq_zero
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (q : CostaPhysicalHoleBoundary ε) :
    costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas {q} = 0 := by
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  letI := costaBoundaryFlatContinuousRiemannianBundle hHM ε hε hεatlas
  let ν : Measure ℝ := volume.withDensity
    (SteklovLean.riemannianChartDensity 𝓘(ℝ, ℝ)
      costaPhysicalHoleBoundaryVolumeBasis q)
  have hchart := costaPhysicalHoleBoundaryRiemannianMeasure_restrict_chart
    hHM ε hε hεatlas q
  rw [← SteklovLean.chartPullback_eq (I := 𝓘(ℝ, ℝ)) q ν] at hchart
  rw [RefIcc.chartPullback_restrict_self] at hchart
  have hqsource : q ∈ (chartAt ℝ q).source := mem_chart_source ℝ q
  have hsingle :
      costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas {q} =
        (SteklovLean.chartPullback 𝓘(ℝ, ℝ) q ν) {q} := by
    calc
      costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas {q} =
          (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas).restrict
            (chartAt ℝ q).source {q} := by
        rw [Measure.restrict_apply (measurableSet_singleton q)]
        simp [hqsource]
      _ = (SteklovLean.chartPullback 𝓘(ℝ, ℝ) q ν) {q} := by
        exact congrArg (fun μ : Measure (CostaPhysicalHoleBoundary ε) => μ {q}) hchart
  rw [SteklovLean.chartPullback_apply q ν (measurableSet_singleton q)
      (by intro x hx; simp only [mem_singleton_iff] at hx; rw [hx]; exact hqsource)] at hsingle
  have hnull : ν (extChartAt 𝓘(ℝ, ℝ) q '' ({q} : Set (CostaPhysicalHoleBoundary ε))) = 0 := by
    rw [image_singleton]
    exact (withDensity_absolutelyContinuous volume _ ) (by simp)
  rw [hnull] at hsingle
  exact hsingle

end SteklovLean.Costa
