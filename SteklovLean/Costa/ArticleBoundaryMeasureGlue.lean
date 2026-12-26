module

public import SteklovLean.Costa.ArticleBoundaryChartSpeed
public import SteklovLean.Costa.ArticleBoundaryMeasureAtoms
public import SteklovLean.Costa.ArticleBoundaryMeasureGlobal
public import SteklovLean.Costa.ArticleRobinBoundaryCoverage

@[expose] public section

/-! Local comparison of the article arclength measure with the canonical
Riemannian volume on the actual Costa boundary. -/

noncomputable section
set_option linter.style.haveILetI false
namespace SteklovLean.Costa

open MeasureTheory Set Manifold
open scoped ContDiff Topology ENNReal

/-- On every genuine chart source, article arclength agrees with the
independently constructed Riemannian boundary volume. The only omitted
parameter is the period seam; both measures are atomless there. -/
theorem costaPhysicalHoleBoundaryArticleArclengthMeasure_restrict_chart_eq_rie
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z)
    (hfront : ∀ t : ℝ,
      costaTorusProjection (z t) ∈ frontier (costaPhysicalHoleDomain ε))
    (e : AddCircle (2 * Real.pi) ≃ₜ CostaPhysicalHoleBoundary ε)
    (heval : ∀ t : ℝ, t ∈ Ico 0 (2 * Real.pi) →
      (e (t : AddCircle (2 * Real.pi))).val = costaTorusProjection (z t))
    (x : CostaPhysicalHoleBoundary ε) :
    letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
    letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundary_isManifold hHM ε hε hεatlas
    letI := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
    letI := costaBoundaryFlatContinuousRiemannianBundle hHM ε hε hεatlas
    (costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z).restrict
        (chartAt ℝ x).source =
    (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas).restrict
        (chartAt ℝ x).source := by
  classical
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  letI := costaBoundaryFlatContinuousRiemannianBundle hHM ε hε hεatlas
  let p : ℝ := 2 * Real.pi
  let q : ℝ → CostaPhysicalHoleBoundary ε :=
    costaPhysicalHoleFrontierCurve ε z hfront
  let w : ℝ → ENNReal := fun t => ENNReal.ofReal ‖deriv z t‖
  let μp : Measure ℝ := (volume.restrict (Ioo 0 p)).withDensity w
  let v : Set (CostaPhysicalHoleBoundary ε) := (chartAt ℝ x).source
  let s : Set ℝ := q ⁻¹' v ∩ Ioo 0 p
  let μs : Measure ℝ := (volume.restrict s).withDensity w
  let f : ℝ → ℝ := fun t => (chartAt ℝ x) (q t)
  let ρ : ℝ → ENNReal := SteklovLean.riemannianChartDensity
    𝓘(ℝ, ℝ) costaPhysicalHoleBoundaryVolumeBasis x
  have hp : 0 < p := by dsimp [p]; positivity
  have hqcont : Continuous q := by
    have hprojected : Continuous (fun t : ℝ => costaTorusProjection (z t)) :=
      contMDiff_costaTorusProjection.continuous.comp hz.continuous
    exact hprojected.subtype_mk hfront
  have hqmeas : Measurable q := hqcont.measurable
  have hv : MeasurableSet v := (chartAt ℝ x).open_source.measurableSet
  have hqperiod : ∀ t ∈ Ico 0 p, q t = e (t : AddCircle p) := by
    intro t ht
    apply Subtype.ext
    exact (heval t (by simpa [p] using ht)).symm
  have harticleOpen :
      costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z = Measure.map q μp := by
    have hperiodAE : ∀ᵐ t ∂μp, t ∈ Ioo 0 p :=
      (withDensity_absolutelyContinuous _ _).ae_le
        (ae_restrict_mem measurableSet_Ioo)
    have hmaps : (fun t : ℝ => e (t : AddCircle p)) =ᵐ[μp] q := by
      filter_upwards [hperiodAE] with t ht
      exact (hqperiod t ⟨le_of_lt ht.1, ht.2⟩).symm
    calc
      costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z =
          Measure.map (fun t : ℝ => e (t : AddCircle p)) μp := by
        simpa [μp, w, p] using
          costaPhysicalHoleBoundaryArticleArclengthMeasure_eq_openPeriod e z
      _ = Measure.map q μp := Measure.map_congr hmaps
  have hparamRestrict : μp.restrict (q ⁻¹' v) = μs := by
    dsimp [μp, μs, w, s]
    rw [restrict_withDensity (hqmeas hv)]
    rw [Measure.restrict_restrict' measurableSet_Ioo]
  have harticleChart :
      (costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z).restrict v =
        Measure.map q μs := by
    rw [harticleOpen, Measure.restrict_map hqmeas hv, hparamRestrict]
  have hlocal := costaPhysicalHoleFrontierCurve_chart_map_speedMeasure_on_chart
    hHM ε p hε hεatlas hp z hz hfront e (by
      intro t ht
      simpa [p] using heval t ht) x
  have hsOpen : IsOpen s := by simpa [q, s, p] using hlocal.1
  have hcoordMap :
      Measure.map f μs =
        (volume.restrict (f '' s)).withDensity ρ := by
    simpa [q, s, μs, w, f, ρ, costaPhysicalHoleBoundaryVolumeBasis] using hlocal.2
  let fpatch : ℝ → ℝ := s.piecewise f (fun _ => 0)
  have hfAt : ∀ t ∈ s, ContDiffAt ℝ ∞ f t := by
    intro t ht
    have hcurve : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ q t :=
      contMDiffAt_costaPhysicalHoleFrontierCurve
        hHM ε hε hεatlas z hz hfront t
    have hchart : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (chartAt ℝ x) (q t) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, ℝ)) (H := ℝ) (x := x)).contMDiffAt
        ((chartAt ℝ x).open_source.mem_nhds ht.1)
    exact contMDiffAt_iff_contDiffAt.mp (hchart.comp t hcurve)
  have hfCont : ContinuousOn f s := by
    intro t ht
    exact (hfAt t ht).continuousAt.continuousWithinAt
  have hfpatch : Measurable fpatch := by
    dsimp [fpatch]
    exact hfCont.measurable_piecewise continuousOn_const hsOpen.measurableSet
  have hsAE : ∀ᵐ t ∂μs, t ∈ s :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem hsOpen.measurableSet)
  have hsSupport : μs.restrict s = μs :=
    Measure.restrict_eq_self_of_ae_mem hsAE
  have hmapPatch : Measure.map f μs = Measure.map fpatch μs := by
    apply Measure.map_congr
    filter_upwards [hsAE] with t ht
    simp [fpatch, ht]
  have himagePeriod := costaPhysicalHoleFrontierCurve_image_openPeriod_eq_univ_diff_seam
    p hp z hfront e (by
      intro t ht
      simpa [p] using heval t ht)
  have hchartCoord (a : CostaPhysicalHoleBoundary ε) (ha : a ∈ v) :
      (chartAt ℝ x) a = extChartAt 𝓘(ℝ, ℝ) x a := by
    rw [extChartAt_coe]
    simp only [modelWithCornersSelf_coe, Function.comp_apply, id_eq]
  have hchartImage (A : Set (CostaPhysicalHoleBoundary ε)) (hA : A ⊆ v) :
      (chartAt ℝ x) '' A = extChartAt 𝓘(ℝ, ℝ) x '' A := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, hchartCoord a (hA ha)⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, (hchartCoord a (hA ha)).symm⟩
  have hchartMeasure := costaPhysicalHoleBoundaryRiemannianMeasure_restrict_chart
    hHM ε hε hεatlas x
  let ν : Measure ℝ := volume.withDensity ρ
  rw [← SteklovLean.chartPullback_eq (I := 𝓘(ℝ, ℝ)) x ν] at hchartMeasure
  rw [RefIcc.chartPullback_restrict_self] at hchartMeasure
  have hcoordApply (A : Set (CostaPhysicalHoleBoundary ε))
      (hA : MeasurableSet A) (hAsub : A ⊆ v) :
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas) A =
        ν (extChartAt 𝓘(ℝ, ℝ) x '' A) := by
    calc
      _ = (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas).restrict v A := by
        rw [Measure.restrict_apply hA, inter_eq_left.mpr hAsub]
      _ = SteklovLean.chartPullback 𝓘(ℝ, ℝ) x ν A := by
        exact congrArg (fun μ : Measure (CostaPhysicalHoleBoundary ε) => μ A) hchartMeasure
      _ = ν (extChartAt 𝓘(ℝ, ℝ) x '' A) :=
        SteklovLean.chartPullback_apply x ν hA hAsub
  ext A hA
  let B := A ∩ v
  let A₀ := B \ ({q 0} : Set (CostaPhysicalHoleBoundary ε))
  have hB : MeasurableSet B := hA.inter hv
  have hBsub : B ⊆ v := inter_subset_right
  have hA₀ : MeasurableSet A₀ := hB.diff (measurableSet_singleton (q 0))
  have hA₀sub : A₀ ⊆ v := sdiff_subset.trans hBsub
  have hA₀seam : q 0 ∉ A₀ := by simp [A₀]
  have hCoordSet : MeasurableSet ((chartAt ℝ x) '' A₀) := by
    rw [hchartImage A₀ hA₀sub]
    exact SteklovLean.measurableSet_extChartAt_image x hA₀ hA₀sub
  have hCoordSubset : (chartAt ℝ x) '' A₀ ⊆ f '' s := by
    rintro y ⟨a, ha, rfl⟩
    have haNot : a ∉ ({q 0} : Set (CostaPhysicalHoleBoundary ε)) := by
      intro heq
      exact hA₀seam (heq ▸ ha)
    have haPeriod : a ∈ q '' Ioo 0 p := by
      rw [himagePeriod]
      exact ⟨mem_univ a, haNot⟩
    obtain ⟨t, ht, hqt⟩ := haPeriod
    refine ⟨t, ⟨by simpa [hqt] using hA₀sub ha, ht⟩, ?_⟩
    simp [f, hqt]
  have hfullImage : f '' s = (chartAt ℝ x) '' (v \ {q 0}) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hqtNot : q t ∉ ({q 0} : Set (CostaPhysicalHoleBoundary ε)) := by
        have hmem : q t ∈ q '' Ioo 0 p := ⟨t, ht.2, rfl⟩
        rw [himagePeriod] at hmem
        intro heq
        exact hmem.2 (by simpa [heq])
      exact ⟨q t, ⟨ht.1, hqtNot⟩, rfl⟩
    · rintro ⟨a, ⟨haV, haNot⟩, rfl⟩
      have haPeriod : a ∈ q '' Ioo 0 p := by
        rw [himagePeriod]
        exact ⟨mem_univ a, haNot⟩
      obtain ⟨t, ht, hqt⟩ := haPeriod
      refine ⟨t, ⟨by simpa [hqt] using haV, ht⟩, ?_⟩
      simp [f, hqt]
  have hVdiffOpen : IsOpen (v \ {q 0}) :=
    (chartAt ℝ x).open_source.sdiff isClosed_singleton
  have hFOpen : IsOpen (f '' s) := by
    rw [hfullImage]
    exact (chartAt ℝ x).isOpen_image_of_subset_source hVdiffOpen
      (by intro a ha; exact ha.1)
  have hFMeas : MeasurableSet (f '' s) := hFOpen.measurableSet
  have hpreimage :
      fpatch ⁻¹' ((chartAt ℝ x) '' A₀) ∩ s =
        q ⁻¹' A₀ ∩ Ioo 0 p := by
    ext t
    constructor
    · rintro ⟨⟨a, ha, hfa⟩, ht⟩
      have hcoord : (chartAt ℝ x) a = (chartAt ℝ x) (q t) := by
        simpa [fpatch, f, ht] using hfa
      have hqt : q t = a :=
        (chartAt ℝ x).injOn ht.1 (hA₀sub ha) hcoord.symm
      exact ⟨by simpa [hqt] using ha, ht.2⟩
    · rintro ⟨hqtA, htperiod⟩
      have ht : t ∈ s := ⟨hA₀sub hqtA, htperiod⟩
      refine ⟨?_, ht⟩
      refine ⟨q t, hqtA, ?_⟩
      simp [fpatch, f, ht]
  have hpreA : q ⁻¹' A₀ ∩ s = q ⁻¹' A₀ ∩ Ioo 0 p := by
    ext t
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨htA, _, ht⟩
      exact ⟨htA, ht⟩
    · rintro ⟨htA, ht⟩
      exact ⟨htA, hA₀sub htA, ht⟩
  have hμA₀ :
      (costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z) A₀ =
        μs (q ⁻¹' A₀ ∩ Ioo 0 p) := by
    have hqpre : MeasurableSet (q ⁻¹' A₀) := hqmeas hA₀
    calc
      _ = ((costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z).restrict v) A₀ := by
        rw [Measure.restrict_apply hA₀, inter_eq_left.mpr hA₀sub]
      _ = (Measure.map q μs) A₀ := by
        exact congrArg (fun μ : Measure (CostaPhysicalHoleBoundary ε) => μ A₀) harticleChart
      _ = μs (q ⁻¹' A₀) := Measure.map_apply hqmeas hA₀
      _ = μs (q ⁻¹' A₀ ∩ s) := by
        calc
          _ = (μs.restrict s) (q ⁻¹' A₀) := by
            exact congrArg (fun μ : Measure ℝ => μ (q ⁻¹' A₀)) hsSupport.symm
          _ = μs (q ⁻¹' A₀ ∩ s) := Measure.restrict_apply hqpre
      _ = μs (q ⁻¹' A₀ ∩ Ioo 0 p) := by rw [hpreA]
  have hμCoord :
      μs (q ⁻¹' A₀ ∩ Ioo 0 p) = ν ((chartAt ℝ x) '' A₀) := by
    calc
      _ = (Measure.map fpatch μs) ((chartAt ℝ x) '' A₀) := by
        have hpreMeasure :
            μs (fpatch ⁻¹' ((chartAt ℝ x) '' A₀)) =
              μs (q ⁻¹' A₀ ∩ Ioo 0 p) := by
          calc
            _ = μs (fpatch ⁻¹' ((chartAt ℝ x) '' A₀) ∩ s) := by
              calc
                _ = (μs.restrict s) (fpatch ⁻¹' ((chartAt ℝ x) '' A₀)) := by
                  exact congrArg (fun μ : Measure ℝ =>
                    μ (fpatch ⁻¹' ((chartAt ℝ x) '' A₀))) hsSupport.symm
                _ = _ := Measure.restrict_apply (hfpatch hCoordSet)
            _ = _ := by rw [hpreimage]
        rw [Measure.map_apply hfpatch hCoordSet]
        exact hpreMeasure.symm
      _ = (Measure.map f μs) ((chartAt ℝ x) '' A₀) := by
        exact congrArg (fun μ : Measure ℝ => μ ((chartAt ℝ x) '' A₀)) hmapPatch.symm
      _ = ((volume.restrict (f '' s)).withDensity ρ) ((chartAt ℝ x) '' A₀) := by
        exact congrArg (fun μ : Measure ℝ => μ ((chartAt ℝ x) '' A₀)) hcoordMap
      _ = (volume.withDensity ρ) ((chartAt ℝ x) '' A₀) := by
        have hrestr :
            ((volume.restrict (f '' s)).withDensity ρ).restrict
                ((chartAt ℝ x) '' A₀) =
              (volume.withDensity ρ).restrict ((chartAt ℝ x) '' A₀) := by
          calc
            _ = (((volume.restrict (f '' s)).restrict
                ((chartAt ℝ x) '' A₀)).withDensity ρ) :=
              restrict_withDensity hCoordSet ρ
            _ = ((volume.restrict ((chartAt ℝ x) '' A₀)).withDensity ρ) := by
              rw [Measure.restrict_restrict_of_subset hCoordSubset]
            _ = (volume.withDensity ρ).restrict ((chartAt ℝ x) '' A₀) :=
              (restrict_withDensity hCoordSet ρ).symm
        have hval := congrArg (fun μ : Measure ℝ => μ ((chartAt ℝ x) '' A₀)) hrestr
        simpa only [Measure.restrict_apply hCoordSet, inter_self] using hval
      _ = ν ((chartAt ℝ x) '' A₀) := rfl
  have hμA₀Rie :
      (costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z) A₀ =
        (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas) A₀ := by
    calc
      _ = ν ((chartAt ℝ x) '' A₀) := hμA₀.trans hμCoord
      _ = ν (extChartAt 𝓘(ℝ, ℝ) x '' A₀) := by rw [hchartImage A₀ hA₀sub]
      _ = _ := (hcoordApply A₀ hA₀ hA₀sub).symm
  have hseamArt :
      costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z {q 0} = 0 :=
    costaPhysicalHoleBoundaryArticleArclengthMeasure_singleton_eq_zero e z (q 0)
  have hseamRie :
      costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas {q 0} = 0 :=
    costaPhysicalHoleBoundaryRiemannianMeasure_singleton_eq_zero
      hHM ε hε hεatlas (q 0)
  have hseamArtB :
      (costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z) (B ∩ {q 0}) = 0 :=
    measure_mono_null inter_subset_right hseamArt
  have hseamRieB :
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas) (B ∩ {q 0}) = 0 :=
    measure_mono_null inter_subset_right hseamRie
  calc
    (costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z).restrict v A =
        (costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z) B := by
          rw [Measure.restrict_apply hA]
    _ = (costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z) A₀ := by
      dsimp [A₀]
      rw [measure_sdiff_null' hseamArtB]
    _ = (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas) A₀ := hμA₀Rie
    _ = (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas) B := by
      dsimp [A₀]
      rw [measure_sdiff_null' hseamRieB]
    _ = (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas).restrict v A := by
      rw [Measure.restrict_apply hA]

end SteklovLean.Costa

namespace SteklovLean.Costa

open MeasureTheory Set Manifold
open scoped ContDiff Topology ENNReal

/-! The chartwise identity above has exactly the chart restriction property
characterizing the independently constructed Riemannian measure. Uniqueness
of that measure glues the local transport over the full manifold atlas. -/

theorem costaPhysicalHoleBoundaryArticleArclengthMeasure_eq_rie
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z)
    (hfront : ∀ t : ℝ,
      costaTorusProjection (z t) ∈ frontier (costaPhysicalHoleDomain ε))
    (e : AddCircle (2 * Real.pi) ≃ₜ CostaPhysicalHoleBoundary ε)
    (heval : ∀ t : ℝ, t ∈ Ico 0 (2 * Real.pi) →
      (e (t : AddCircle (2 * Real.pi))).val = costaTorusProjection (z t)) :
    costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z =
      costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas := by
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  letI := costaBoundaryFlatContinuousRiemannianBundle hHM ε hε hεatlas
  have huniq := SteklovLean.existsUnique_riemannianMeasure
    (M := CostaPhysicalHoleBoundary ε) 𝓘(ℝ, ℝ) (volume : Measure ℝ)
    costaPhysicalHoleBoundaryVolumeBasis
  have harticle : ∀ x : CostaPhysicalHoleBoundary ε,
      (costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z).restrict
          (chartAt ℝ x).source =
        (Measure.map (extChartAt 𝓘(ℝ, ℝ) x).symm
          ((volume.withDensity (SteklovLean.riemannianChartDensity
            𝓘(ℝ, ℝ) costaPhysicalHoleBoundaryVolumeBasis x)).restrict
              (extChartAt 𝓘(ℝ, ℝ) x).target)).restrict (chartAt ℝ x).source := by
    intro x
    calc
      _ = (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas).restrict
          (chartAt ℝ x).source :=
        costaPhysicalHoleBoundaryArticleArclengthMeasure_restrict_chart_eq_rie
          hHM ε hε hεatlas z hz hfront e heval x
      _ = _ := costaPhysicalHoleBoundaryRiemannianMeasure_restrict_chart
        hHM ε hε hεatlas x
  have hrie : ∀ x : CostaPhysicalHoleBoundary ε,
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas).restrict
          (chartAt ℝ x).source =
        (Measure.map (extChartAt 𝓘(ℝ, ℝ) x).symm
          ((volume.withDensity (SteklovLean.riemannianChartDensity
            𝓘(ℝ, ℝ) costaPhysicalHoleBoundaryVolumeBasis x)).restrict
              (extChartAt 𝓘(ℝ, ℝ) x).target)).restrict (chartAt ℝ x).source := by
    intro x
    exact costaPhysicalHoleBoundaryRiemannianMeasure_restrict_chart
      hHM ε hε hεatlas x
  exact huniq.unique harticle hrie

/-- For every sufficiently small Costa hole inside the explicit boundary-chart
radius, the article's constructed circle parametrization induces exactly the
canonical Riemannian boundary volume. -/
theorem costaPhysicalHoleBoundary_global_article_arclength_measure_eq_rie
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (_ : ε < ε₀)
        (hεatlas : ε < costaBoundaryAtlasRadius hHM),
      ∃ z : ℝ → ℂ,
        ContDiff ℝ ∞ z ∧
        ∃ (_hfront : ∀ t : ℝ,
          costaTorusProjection (z t) ∈ frontier (costaPhysicalHoleDomain ε)),
        ∃ e : AddCircle (2 * Real.pi) ≃ₜ CostaPhysicalHoleBoundary ε,
          (∀ t : ℝ, t ∈ Ico 0 (2 * Real.pi) →
            (e (t : AddCircle (2 * Real.pi))).val = costaTorusProjection (z t)) ∧
          costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z =
            costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas := by
  obtain ⟨ε₀, hε₀, hglobal⟩ :=
    costaPhysicalHoleBoundary_global_article_circle_homeomorph hHM
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε _ hεatlas
  obtain ⟨radius, _hradius, _hperiod, hfront, hcoord, _hcoordperiod,
      e, heval⟩ := hglobal ε hε (by assumption)
  let z : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) *
    saddleRescaledBoundaryArticleCoordinate ε radius 1 t
  have hz : ContDiff ℝ ∞ z := by
    dsimp [z]
    exact contDiff_const.add (contDiff_const.mul hcoord)
  refine ⟨z, hz, hfront, e, heval, ?_⟩
  exact costaPhysicalHoleBoundaryArticleArclengthMeasure_eq_rie
    hHM ε hε hεatlas z hz hfront e heval

end SteklovLean.Costa
