module

public import SteklovLean.Costa.ArticleBesselH1MeasureSobolev
public import SteklovLean.Costa.ArticleLocalRellich
public import SteklovLean.Costa.ArticleLocalWeakSobolev

@[expose] public section

/-! Exact Fourier-side representative of the completed energy value after a
compact cutoff in an actual interior lift chart. -/

noncomputable section

open MeasureTheory TemperedDistribution
open scoped ContDiff NNReal SchwartzMap Topology
set_option linter.style.haveILetI false

namespace SteklovLean.Costa

noncomputable def costaInteriorChartZeroExtendLinear
    (U : Set ℂ) (hU : MeasurableSet U) :
    Lp ℝ 2 (volume.restrict U) →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℂ) where
  toFun f :=
    let hmem : MemLp (U.indicator (f : ℂ → ℝ)) 2 (volume : Measure ℂ) :=
      (memLp_indicator_iff_restrict hU.nullMeasurableSet).2 (Lp.memLp f)
    hmem.toLp (U.indicator (f : ℂ → ℝ))
  map_add' f g := by
    let hmem (f : Lp ℝ 2 (volume.restrict U)) :
        MemLp (U.indicator (f : ℂ → ℝ)) 2 (volume : Measure ℂ) :=
      (memLp_indicator_iff_restrict hU.nullMeasurableSet).2 (Lp.memLp f)
    have hind : U.indicator (fun z : ℂ ↦ (f + g) z) =ᵐ[volume]
        U.indicator (f : ℂ → ℝ) + U.indicator (g : ℂ → ℝ) := by
      have hlocal := (Lp.coeFn_add f g)
      have hlocal' : ∀ᵐ z ∂(volume.restrict U), (f + g) z = f z + g z := by
        exact hlocal
      have hinside := (ae_restrict_iff' hU).1 hlocal'
      filter_upwards [hinside] with z hz
      by_cases hzU : z ∈ U
      · simpa [Set.indicator_of_mem hzU] using hz hzU
      · simp [Set.indicator_of_notMem hzU]
    change (hmem (f + g)).toLp (U.indicator (fun z : ℂ ↦ (f + g) z) : ℂ → ℝ) = _
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr (hmem (f + g)) ((hmem f).add (hmem g)) hind
  map_smul' a f := by
    let hmem (f : Lp ℝ 2 (volume.restrict U)) :
        MemLp (U.indicator (f : ℂ → ℝ)) 2 (volume : Measure ℂ) :=
      (memLp_indicator_iff_restrict hU.nullMeasurableSet).2 (Lp.memLp f)
    have hind : U.indicator (fun z : ℂ ↦ (a • f) z) =ᵐ[volume]
        a • U.indicator (f : ℂ → ℝ) := by
      have hlocal := (Lp.coeFn_smul a f)
      have hlocal' : ∀ᵐ z ∂(volume.restrict U), (a • f) z = a • f z := by
        exact hlocal
      have hinside := (ae_restrict_iff' hU).1 hlocal'
      filter_upwards [hinside] with z hz
      by_cases hzU : z ∈ U
      · simpa [Set.indicator_of_mem hzU] using hz hzU
      · simp [Set.indicator_of_notMem hzU]
    change (hmem (a • f)).toLp (U.indicator (fun z : ℂ ↦ (a • f) z) : ℂ → ℝ) = _
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr (hmem (a • f)) ((hmem f).const_smul a) hind

noncomputable def costaInteriorChartZeroExtend
    (U : Set ℂ) (hU : MeasurableSet U) :
    Lp ℝ 2 (volume.restrict U) →L[ℝ] Lp ℝ 2 (volume : Measure ℂ) := by
  let L := costaInteriorChartZeroExtendLinear U hU
  refine L.mkContinuous 1 ?_
  intro f
  have hnorm : ‖L f‖ = ‖f‖ := by
    change ‖((memLp_indicator_iff_restrict hU.nullMeasurableSet).2 (Lp.memLp f)).toLp
      (U.indicator (f : ℂ → ℝ))‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet]
  rw [hnorm]
  simp

/-- A measurable retraction onto an actual interior lift chart, based at a
point of that chart. -/
noncomputable def costaInteriorChartRetraction
    (ε : ℝ) (c : ℂ) (hc : c ∈ costaPhysicalHoleInteriorLift ε) :
    ℂ → costaPhysicalHoleLocalChartLiftDomain ε c := by
  classical
  intro z
  refine ⟨(costaPhysicalHoleLocalChartLiftDomain ε c).piecewise id (fun _ ↦ c) z, ?_⟩
  by_cases hz : z ∈ costaPhysicalHoleLocalChartLiftDomain ε c
  · simpa [Set.piecewise, hz] using hz
  · have hcU : c ∈ costaPhysicalHoleLocalChartLiftDomain ε c := by
      change dist c c < (1 / 4 : ℝ) ∧ c ∈ costaPhysicalHoleInteriorLift ε
      exact ⟨by simp, hc⟩
    simpa [Set.piecewise, hz] using hcU

theorem costaInteriorChartRetraction_measurePreserving
    (ε : ℝ) (c : ℂ) (hc : c ∈ costaPhysicalHoleInteriorLift ε) :
    MeasurePreserving (costaInteriorChartRetraction ε c hc)
      (volume.restrict (costaPhysicalHoleLocalChartLiftDomain ε c))
      (volume.comap (fun z : costaPhysicalHoleLocalChartLiftDomain ε c => z.val)) := by
  classical
  let U := costaPhysicalHoleLocalChartLiftDomain ε c
  let r := costaInteriorChartRetraction ε c hc
  have hU : MeasurableSet U := by
    dsimp [U, costaPhysicalHoleLocalChartLiftDomain]
    exact measurableSet_ball.inter (costaPhysicalHoleInteriorLift_isOpen ε).measurableSet
  have hsub : MeasurePreserving (fun z : U => z.val)
      (volume.comap (fun z : U => z.val)) (volume.restrict U) :=
    measurePreserving_subtype_coe hU
  have hval : (fun z : ℂ => (r z).val) = U.piecewise (fun z ↦ z) (fun _ ↦ c) := by
    funext z
    rfl
  have hr : Measurable r := by
    dsimp [r, costaInteriorChartRetraction]
    apply Measurable.subtype_mk
    exact Measurable.piecewise hU measurable_id measurable_const
  have hcomp : (r ∘ (fun z : U => z.val)) = id := by
    funext z
    apply Subtype.ext
    change (costaInteriorChartRetraction ε c hc z.val).val = z.val
    dsimp [costaInteriorChartRetraction]
    simp
  refine ⟨hr, ?_⟩
  calc
    (volume.restrict U).map r = ((volume.comap (fun z : U => z.val)).map
      (fun z : U => z.val)).map r := by rw [hsub.map_eq]
    _ = (volume.comap (fun z : U => z.val)).map
        (r ∘ (fun z : U => z.val)) := by
          rw [Measure.map_map hr hsub.measurable]
    _ = volume.comap (fun z : U => z.val) := by rw [hcomp, Measure.map_id]

/-- The physical carrier value, read in an actual interior lift chart and
extended by zero, is a bounded linear map into Euclidean L². -/
theorem costaInteriorChartCarrierPullback_continuousLinear
    (ε : ℝ) (c : ℂ) (hc : c ∈ costaPhysicalHoleLocalChartLiftDomain ε c) :
    ∃ A : Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε) →L[ℝ]
        Lp ℝ 2 (volume : Measure ℂ),
      ∀ f, (A f : ℂ → ℝ) =ᵐ[volume]
        costaPhysicalHoleInteriorChartCarrierPullback ε c f := by
  classical
  let U := costaPhysicalHoleLocalChartLiftDomain ε c
  let C := costaPhysicalHoleLocalChartCarrierDomain ε c
  let μ := costaPhysicalHoleFlatAreaMeasure ε
  have hU : MeasurableSet U := by
    dsimp [U, costaPhysicalHoleLocalChartLiftDomain]
    exact measurableSet_ball.inter (costaPhysicalHoleInteriorLift_isOpen ε).measurableSet
  have hprojOpen : IsOpenMap costaTorusProjection := by
    change IsOpenMap (fun z : ℂ => (z : CostaParameterTorus))
    exact QuotientAddGroup.isOpenMap_coe
  have himage : IsOpen (costaTorusProjection '' Metric.ball c (1 / 4 : ℝ)) :=
    hprojOpen (Metric.ball c (1 / 4 : ℝ)) Metric.isOpen_ball
  have hT : MeasurableSet (costaPhysicalHoleLocalChartTorusDomain ε c) := by
    dsimp [costaPhysicalHoleLocalChartTorusDomain]
    exact himage.measurableSet.inter isOpen_interior.measurableSet
  have hC : MeasurableSet C := by
    change MeasurableSet (Subtype.val ⁻¹'
      costaPhysicalHoleLocalChartTorusDomain ε c)
    exact hT.preimage measurable_subtype_coe
  have hdom : μ.restrict C ≤ ENNReal.ofReal 1 • μ := by
    calc
      μ.restrict C ≤ μ := Measure.restrict_le_self
      _ = ENNReal.ofReal 1 • μ := by simp
  let P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.restrict C) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hdom
  let read := costaPhysicalHoleInteriorChartReading ε c
  let hread := costaPhysicalHoleInteriorChart_reading_measurePreserving ε c
  let Q : Lp ℝ 2 (μ.restrict C) →L[ℝ]
      Lp ℝ 2 (volume.comap (fun z : U => z.val)) :=
    (Lp.compMeasurePreservingₗᵢ ℝ read hread).toContinuousLinearMap
  let hcInterior : c ∈ costaPhysicalHoleInteriorLift ε := hc.2
  let retract := costaInteriorChartRetraction ε c hcInterior
  let hret := costaInteriorChartRetraction_measurePreserving ε c hcInterior
  let R : Lp ℝ 2 (volume.comap (fun z : U => z.val)) →L[ℝ]
      Lp ℝ 2 (volume.restrict U) :=
    (Lp.compMeasurePreservingₗᵢ ℝ retract hret).toContinuousLinearMap
  let Z := costaInteriorChartZeroExtend U hU
  let A := Z.comp (R.comp (Q.comp P))
  refine ⟨A, ?_⟩
  intro f
  have hP : (P f : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[μ.restrict C]
      (f : CostaPhysicalHoleCarrier ε → ℝ) := by
    have hP₀ := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hdom f
    exact hP₀.trans
      ((Measure.absolutelyContinuous_of_le_smul hdom).ae_eq Filter.EventuallyEq.rfl)
  have hQ := Lp.coeFn_compMeasurePreserving (P f) hread
  have hR := Lp.coeFn_compMeasurePreserving (Q (P f)) hret
  have hPread := hread.quasiMeasurePreserving.ae hP
  have hPchart := hret.quasiMeasurePreserving.ae hPread
  have hQchart := hret.quasiMeasurePreserving.ae hQ
  have hchart : (R (Q (P f)) : ℂ → ℝ) =ᵐ[volume.restrict U]
      costaPhysicalHoleInteriorChartCarrierPullback ε c f := by
    calc
      (R (Q (P f)) : ℂ → ℝ) =ᵐ[volume.restrict U]
          fun z => Q (P f) (retract z) := hR
      _ =ᵐ[volume.restrict U] fun z => P f (read (retract z)) := hQchart
      _ =ᵐ[volume.restrict U] fun z => f (read (retract z)) := hPchart
      _ =ᵐ[volume.restrict U]
          costaPhysicalHoleInteriorChartCarrierPullback ε c f := by
        apply (ae_restrict_iff' hU).2
        filter_upwards with z hz
        have hzval : (retract z).val = z := by
          change z ∈ costaPhysicalHoleLocalChartLiftDomain ε c at hz
          change (if z ∈ costaPhysicalHoleLocalChartLiftDomain ε c then z else c) = z
          simp [hz]
        have hreadval : read (retract z) =
            costaPhysicalHoleInteriorChartReading ε c ⟨z, hz⟩ := by
          apply Subtype.ext
          simp [read, costaPhysicalHoleInteriorChartReading, hzval]
        rw [costaPhysicalHoleInteriorChartCarrierPullback, dif_pos hz]
        exact congrArg f hreadval
  have hglobal : U.indicator (R (Q (P f)) : ℂ → ℝ) =ᵐ[volume]
      costaPhysicalHoleInteriorChartCarrierPullback ε c f := by
    have hlocal := (ae_restrict_iff' hU).1 hchart
    filter_upwards [hlocal] with z hz'
    by_cases hz : z ∈ U
    · simpa [Set.indicator_of_mem hz] using hz' hz
    · rw [Set.indicator_of_notMem hz]
      change z ∉ costaPhysicalHoleLocalChartLiftDomain ε c at hz
      simp only [costaPhysicalHoleInteriorChartCarrierPullback, dif_neg hz]
  change (A f : ℂ → ℝ) =ᵐ[volume] _
  exact (((memLp_indicator_iff_restrict hU.nullMeasurableSet).2
    (Lp.memLp (R (Q (P f))))).coeFn_toLp).trans hglobal

noncomputable def costaInteriorChartCutoffMultiply
    (ψ : ℂ → ℝ) (hψtop : MemLp ψ ⊤ (volume : Measure ℂ)) :
    Lp ℝ 2 (volume : Measure ℂ) →L[ℝ] Lp ℝ 2 (volume : Measure ℂ) :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure ℂ) ⊤ 2 2
    (hψtop.toLp ψ)

theorem costaInteriorChartCutoffMultiply_coe_ae
    (ψ : ℂ → ℝ) (hψtop : MemLp ψ ⊤ (volume : Measure ℂ))
    (u : Lp ℝ 2 (volume : Measure ℂ)) :
    (costaInteriorChartCutoffMultiply ψ hψtop u : ℂ → ℝ) =ᵐ[volume]
      fun z ↦ ψ z * u z := by
  have hmul := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder
    (hψtop.toLp ψ) u (r := 2)
  filter_upwards [hmul, hψtop.coeFn_toLp] with z hmulz hψz
  exact hmulz.trans (by simp only [hψz, ContinuousLinearMap.mul_apply'])

/-- For a fixed genuine interior chart and smooth compact cutoff, the completed
physical value operator has a bounded lift into the global Bessel H¹
frequency space. Its spatial representative is the exact cutoff pullback. -/
theorem costaCompleted_interiorChart_cutoff_continuousFrequencyLift
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (c : ℂ) (hc : c ∈ costaPhysicalHoleLocalChartLiftDomain ε c)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ costaPhysicalHoleLocalChartLiftDomain ε c) :
    ∃ P : Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε) →L[ℝ]
        Lp ℝ 2 (volume : Measure ℂ),
      (∀ f, (P f : ℂ → ℝ) =ᵐ[volume]
        costaPhysicalHoleInteriorChartCarrierPullback ε c f) ∧
      ∃ T : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α →L[ℝ]
        Lp ℂ 2 (GlobalH1FrequencyMeasure.measure ℂ),
      ∀ U₀, GlobalH1FrequencyMeasure.toSpatialL2 ℂ (T U₀) =
        ArticleBesselH1MeasureSobolev.realToComplexLp
          ((ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure ℂ) ⊤ 2 2
            ((hψ.continuous.memLp_top_of_hasCompactSupport hψc volume).toLp ψ)
            (P
              (costaArticlePhysicalHoleCompletedValueL2
                hHM ε hε hεatlas hεnormal α U₀))) := by
  let v := costaArticlePhysicalHoleCompletedValueL2 hHM ε hε hεatlas hεnormal α
  obtain ⟨P, hP⟩ := costaInteriorChartCarrierPullback_continuousLinear ε c hc
  let hψtop : MemLp ψ ⊤ (volume : Measure ℂ) :=
    hψ.continuous.memLp_top_of_hasCompactSupport hψc volume
  let M : Lp ℝ 2 (volume : Measure ℂ) →L[ℝ] Lp ℝ 2 (volume : Measure ℂ) :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure ℂ) ⊤ 2 2
      (hψtop.toLp ψ)
  let A : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α →L[ℝ]
      Lp ℝ 2 (volume : Measure ℂ) := M.comp (P.comp v)
  have hA (U₀ : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α) :
      MemSobolev 1 2
        (CompactWeakSchwartz.complexDistribution (Lp.memLp (A U₀))) := by
    let f : ℂ → ℝ := fun z ↦ ψ z * costaPhysicalHoleInteriorChartCarrierPullback ε c
      (v U₀) z
    obtain ⟨hf, hSob⟩ :=
      ArticleLocalWeakSobolev.costaCompleted_localChart_cutoff_memSobolev_one
        hHM ε hε hεatlas hεnormal α c U₀ ψ hψ hψc hψU
    have hAe : A U₀ = hf.toLp f := by
      apply Lp.ext
      have hmul : (A U₀ : ℂ → ℝ) =ᵐ[volume]
          fun z => (hψtop.toLp ψ) z * (P (v U₀) : ℂ → ℝ) z := by
        simpa [A, M, v] using (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
          (hψtop.toLp ψ) (P (v U₀))
      have hchart := hP (v U₀)
      filter_upwards [hmul, hψtop.coeFn_toLp, hchart, hf.coeFn_toLp] with
        z hmulz hψz hchartz hfz
      calc
        (A U₀) z = (hψtop.toLp ψ) z * (P (v U₀)) z := hmulz
        _ = ψ z * (P (v U₀)) z := by rw [hψz]
        _ = ψ z * costaPhysicalHoleInteriorChartCarrierPullback ε c (v U₀) z := by
          rw [hchartz]
        _ = f z := rfl
        _ = (hf.toLp f) z := hfz.symm
    have hAu : (A U₀ : ℂ → ℝ) =ᵐ[volume] f :=
      (Lp.ext_iff.mp hAe).trans hf.coeFn_toLp
    have hcomplex : ArticleBesselH1MeasureSobolev.realToComplexLp (A U₀) =
        hf.ofReal.toLp (fun z ↦ (f z : ℂ)) := by
      rw [ArticleBesselH1MeasureSobolev.realToComplexLp_eq_toLp
        (A U₀) (Lp.memLp (A U₀))]
      exact MemLp.toLp_congr (Lp.memLp (A U₀)).ofReal hf.ofReal
        (hAu.mono fun z hz => congrArg (fun x : ℝ => (x : ℂ)) hz)
    have hdist := congrArg (fun g : Lp ℂ 2 (volume : Measure ℂ) =>
      (g : 𝓢'(ℂ, ℂ))) hcomplex
    have hdist' := ArticleBesselH1MeasureSobolev.realToComplexLp_toTemperedDistribution_eq_complexDistribution
      (A U₀) (Lp.memLp (A U₀))
    have hclasses : CompactWeakSchwartz.complexDistribution hf =
        CompactWeakSchwartz.complexDistribution (Lp.memLp (A U₀)) := by
      calc
        _ = (ArticleBesselH1MeasureSobolev.realToComplexLp (A U₀) : 𝓢'(ℂ, ℂ)) := hdist.symm
        _ = _ := hdist'
    rw [← hclasses]
    exact hSob
  obtain ⟨Freq, hFreq⟩ :=
    ArticleBesselH1MeasureSobolev.exists_continuous_frequencyLift A hA
  refine ⟨P, hP, Freq, ?_⟩
  intro U₀
  simpa [A, v, M] using hFreq U₀

/-- The fixed interior-chart cutoff operator is compact into physical
coordinate L². Its frequency lift retains the exact cutoff pullback
representative from the preceding construction. -/
theorem costaCompleted_interiorChart_cutoff_spatialL2_isCompactOperator
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (c : ℂ) (hc : c ∈ costaPhysicalHoleLocalChartLiftDomain ε c)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ costaPhysicalHoleLocalChartLiftDomain ε c) :
    ∃ P : Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε) →L[ℝ]
        Lp ℝ 2 (volume : Measure ℂ),
      (∀ f, (P f : ℂ → ℝ) =ᵐ[volume]
        costaPhysicalHoleInteriorChartCarrierPullback ε c f) ∧
      ∃ T : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α →L[ℝ]
          Lp ℂ 2 (GlobalH1FrequencyMeasure.measure ℂ),
        (∀ U₀, GlobalH1FrequencyMeasure.toSpatialL2 ℂ (T U₀) =
          ArticleBesselH1MeasureSobolev.realToComplexLp
            ((ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure ℂ) ⊤ 2 2
              ((hψ.continuous.memLp_top_of_hasCompactSupport hψc volume).toLp ψ)
              (P (costaArticlePhysicalHoleCompletedValueL2
                hHM ε hε hεatlas hεnormal α U₀)))) ∧
        IsCompactOperator (((GlobalH1FrequencyMeasure.toSpatialL2 ℂ).restrictScalars ℝ).comp T :
          costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α →
            Lp ℂ 2 (volume : Measure ℂ)) := by
  obtain ⟨P, hP, T, hT⟩ :=
    costaCompleted_interiorChart_cutoff_continuousFrequencyLift
      hHM ε hε hεatlas hεnormal α c hc ψ hψ hψc hψU
  let v := costaArticlePhysicalHoleCompletedValueL2 hHM ε hε hεatlas hεnormal α
  let hψtop : MemLp ψ ⊤ (volume : Measure ℂ) :=
    hψ.continuous.memLp_top_of_hasCompactSupport hψc volume
  let family : Set (Lp ℂ 2 (GlobalH1FrequencyMeasure.measure ℂ)) :=
    T '' Metric.closedBall
      (0 : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α) 1
  have hbound : ∀ F ∈ family, ‖F‖ ≤ ‖T‖ := by
    rintro F ⟨U₀, hU₀, rfl⟩
    have hU₀norm : ‖U₀‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hU₀
    calc
      ‖T U₀‖ ≤ ‖T‖ * ‖U₀‖ := T.le_opNorm U₀
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hU₀norm (norm_nonneg T)
      _ = ‖T‖ := mul_one _
  have hsupport : ∀ F ∈ family, ∀ᵐ z ∂(volume : Measure ℂ),
      z ∉ tsupport ψ → GlobalH1FrequencyMeasure.toSpatialL2 ℂ F z = 0 := by
    rintro F ⟨U₀, hU₀, rfl⟩
    let G := costaInteriorChartCutoffMultiply ψ hψtop (P (v U₀))
    have hsp : (GlobalH1FrequencyMeasure.toSpatialL2 ℂ (T U₀) : ℂ → ℂ) =ᵐ[volume]
        (ArticleBesselH1MeasureSobolev.realToComplexLp G : ℂ → ℂ) :=
      Lp.ext_iff.mp (hT U₀)
    have hreal : (ArticleBesselH1MeasureSobolev.realToComplexLp G : ℂ → ℂ) =ᵐ[volume]
        fun z ↦ (G z : ℂ) := by
      dsimp [ArticleBesselH1MeasureSobolev.realToComplexLp]
      exact ContinuousLinearMap.coeFn_compLpL (@RCLike.ofRealCLM ℂ _) G
    have hmul := costaInteriorChartCutoffMultiply_coe_ae ψ hψtop (P (v U₀))
    have hmul' : (G : ℂ → ℝ) =ᵐ[volume]
        fun z ↦ ψ z * (P (v U₀) : ℂ → ℝ) z := by
      simpa only [G] using hmul
    have hcoeff : (GlobalH1FrequencyMeasure.toSpatialL2 ℂ (T U₀) : ℂ → ℂ) =ᵐ[volume]
        fun z ↦ ((ψ z * (P (v U₀) : ℂ → ℝ) z : ℝ) : ℂ) := by
      filter_upwards [hsp, hreal, hmul'] with z hspz hrealz hmulz
      rw [hspz, hrealz, hmulz]
    filter_upwards [hcoeff] with z hz hnot
    rw [hz]
    have hψzero : ψ z = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [hψzero]
  let K := tsupport ψ
  have hK : IsCompact K := hψc.isCompact
  have hKm : MeasurableSet K := hK.measurableSet
  haveI : IsFiniteMeasure ((volume : Measure ℂ).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let R₀ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  have hKR₀ : ∀ z ∈ K, ‖z‖ ≤ R₀ := by
    intro z hz
    exact (hR z hz).trans (le_max_left R 0)
  have himage :
      (GlobalH1FrequencyMeasure.toSpatialL2 ℂ) '' family =
        (fun U₀ ↦ GlobalH1FrequencyMeasure.toSpatialL2 ℂ (T U₀)) ''
          Metric.closedBall
            (0 : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α) 1 := by
    ext g
    constructor
    · rintro ⟨F, ⟨U₀, hU₀, rfl⟩, rfl⟩
      exact ⟨U₀, hU₀, rfl⟩
    · rintro ⟨U₀, hU₀, rfl⟩
      exact ⟨T U₀, ⟨U₀, hU₀, rfl⟩, rfl⟩
  have hTBfamily : TotallyBounded
      ((GlobalH1FrequencyMeasure.toSpatialL2 ℂ) '' family) :=
    ArticleLocalRellich.totallyBounded_toSpatialL2_of_supportedBounded
      hKm hR₀ hKR₀ family ‖T‖ (norm_nonneg T) hbound hsupport
  have hTB : TotallyBounded
      ((fun U₀ ↦ GlobalH1FrequencyMeasure.toSpatialL2 ℂ (T U₀)) ''
        Metric.closedBall
          (0 : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α) 1) := by
    rw [← himage]
    exact hTBfamily
  let S := ((GlobalH1FrequencyMeasure.toSpatialL2 ℂ).restrictScalars ℝ).comp T
  have himageS : S '' Metric.closedBall
        (0 : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α) 1 =
      (fun U₀ ↦ GlobalH1FrequencyMeasure.toSpatialL2 ℂ (T U₀)) ''
        Metric.closedBall
          (0 : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α) 1 := by
    ext F
    constructor
    · rintro ⟨U₀, hU₀, rfl⟩
      exact ⟨U₀, hU₀, rfl⟩
    · rintro ⟨U₀, hU₀, rfl⟩
      exact ⟨U₀, hU₀, rfl⟩
  have hTB' : TotallyBounded
      (S '' Metric.closedBall
        (0 : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α) 1) :=
    himageS ▸ hTB
  have hcompact : IsCompactOperator (S :
      costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α →
        Lp ℂ 2 (volume : Measure ℂ)) := by
    exact (isCompactOperator_iff_isCompact_closure_image_closedBall
      S.toLinearMap one_pos).2
        (hTB'.closure.isCompact_of_isClosed isClosed_closure)
  refine ⟨P, hP, T, hT, ?_⟩
  exact hcompact

/-- Restricting a compactly supported interior-chart Rellich operator to any
measurable region where its cutoff is one gives compactness of the uncut
physical value pullback on that region. -/
theorem costaCompleted_interiorChart_pullback_isCompactOperator_on_set
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (c : ℂ) (hc : c ∈ costaPhysicalHoleLocalChartLiftDomain ε c)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ costaPhysicalHoleLocalChartLiftDomain ε c)
    (K : Set ℂ) (hK : MeasurableSet K)
    (hψone : ∀ z ∈ K, ψ z = 1) :
    ∃ R : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α →L[ℝ]
        Lp ℝ 2 (volume.restrict K),
      IsCompactOperator R ∧
      ∀ u, (R u : ℂ → ℝ) =ᵐ[volume.restrict K]
        costaPhysicalHoleInteriorChartCarrierPullback ε c
          (costaArticlePhysicalHoleCompletedValueL2 hHM ε hε hεatlas hεnormal α u) := by
  obtain ⟨P, hP, T, hT, hcompact⟩ :=
    costaCompleted_interiorChart_cutoff_spatialL2_isCompactOperator
      hHM ε hε hεatlas hεnormal α c hc ψ hψ hψc hψU
  let v := costaArticlePhysicalHoleCompletedValueL2 hHM ε hε hεatlas hεnormal α
  let hψtop : MemLp ψ ⊤ (volume : Measure ℂ) :=
    hψ.continuous.memLp_top_of_hasCompactSupport hψc volume
  let S : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α →L[ℝ]
      Lp ℂ 2 (volume : Measure ℂ) :=
    ((GlobalH1FrequencyMeasure.toSpatialL2 ℂ).restrictScalars ℝ).comp T
  let reLp : Lp ℂ 2 (volume : Measure ℂ) →L[ℝ] Lp ℝ 2 (volume : Measure ℂ) :=
    Complex.reCLM.compLpL 2 (volume : Measure ℂ)
  let restrict : Lp ℝ 2 (volume : Measure ℂ) →L[ℝ]
      Lp ℝ 2 (volume.restrict K) :=
    LpMeasureRestriction.continuous (𝕜 := ℝ) (E := ℝ) (p := 2)
      (Measure.restrict_le_self : volume.restrict K ≤ (volume : Measure ℂ))
  let R := restrict.comp (reLp.comp S)
  have hcompact' : IsCompactOperator R := by
    exact (hcompact.clm_comp reLp).clm_comp restrict
  have hreOfReal (f : Lp ℝ 2 (volume : Measure ℂ)) :
      reLp (ArticleBesselH1MeasureSobolev.realToComplexLp f) = f := by
    apply Lp.ext
    have hcomp := Complex.reCLM.coeFn_compLpL
      (ArticleBesselH1MeasureSobolev.realToComplexLp f)
    have hto := ContinuousLinearMap.coeFn_compLpL
      (@RCLike.ofRealCLM ℂ _) f
    filter_upwards [hcomp, hto] with z hzcomp hzto
    have hzto' :
        (ArticleBesselH1MeasureSobolev.realToComplexLp f : ℂ → ℂ) z = (f z : ℂ) := by
      simpa [ArticleBesselH1MeasureSobolev.realToComplexLp] using hzto
    rw [hzcomp, hzto']
    rfl
  refine ⟨R, hcompact', ?_⟩
  intro u
  let G := (ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure ℂ) ⊤ 2 2
    ((hψtop.toLp ψ)) (P (v u))
  have hsource : S u = ArticleBesselH1MeasureSobolev.realToComplexLp G := by
    simpa [S, G, v, hψtop] using hT u
  have hreal : reLp (S u) = G := by
    rw [hsource]
    exact hreOfReal G
  have hrealCoe : (reLp (S u) : ℂ → ℝ) =ᵐ[volume] (G : ℂ → ℝ) :=
    Lp.ext_iff.mp hreal
  have hmul : (G : ℂ → ℝ) =ᵐ[volume]
      fun z ↦ ψ z * (P (v u) : ℂ → ℝ) z := by
    have hmul₀ := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder
      (hψtop.toLp ψ) (P (v u)) (r := 2)
    filter_upwards [hmul₀, hψtop.coeFn_toLp] with z hmulz hψz
    exact hmulz.trans (by simp only [hψz, ContinuousLinearMap.mul_apply'])
  have hrealK : (reLp (S u) : ℂ → ℝ) =ᵐ[volume.restrict K]
      (G : ℂ → ℝ) :=
    hrealCoe.filter_mono (ae_mono Measure.restrict_le_self)
  have hmulK : (G : ℂ → ℝ) =ᵐ[volume.restrict K]
      fun z ↦ ψ z * (P (v u) : ℂ → ℝ) z :=
    hmul.filter_mono (ae_mono Measure.restrict_le_self)
  have hPK : (P (v u) : ℂ → ℝ) =ᵐ[volume.restrict K]
      costaPhysicalHoleInteriorChartCarrierPullback ε c (v u) :=
    (hP (v u)).filter_mono (ae_mono Measure.restrict_le_self)
  have hRcoe : (R u : ℂ → ℝ) =ᵐ[volume.restrict K]
      (reLp (S u) : ℂ → ℝ) := by
    simpa [R, restrict, ContinuousLinearMap.comp_apply] using
      (LpMeasureRestriction.continuous_coe_ae
        (𝕜 := ℝ) (E := ℝ) (p := 2)
        (Measure.restrict_le_self : volume.restrict K ≤ (volume : Measure ℂ))
        (reLp (S u)))
  calc
    (R u : ℂ → ℝ) =ᵐ[volume.restrict K] (reLp (S u) : ℂ → ℝ) := hRcoe
    _ =ᵐ[volume.restrict K] (G : ℂ → ℝ) := hrealK
    _ =ᵐ[volume.restrict K]
        (fun z ↦ ψ z * (P (v u) : ℂ → ℝ) z) := hmulK
    _ =ᵐ[volume.restrict K]
        (fun z ↦ ψ z * costaPhysicalHoleInteriorChartCarrierPullback ε c (v u) z) := by
      filter_upwards [hPK] with z hz
      rw [hz]
    _ =ᵐ[volume.restrict K]
        costaPhysicalHoleInteriorChartCarrierPullback ε c (v u) := by
      filter_upwards [ae_restrict_mem hK] with z hz
      rw [hψone z hz]
      simp


end SteklovLean.Costa
