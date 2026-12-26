module

public import SteklovLean.Costa.ArticleInteriorChartFrequency

@[expose] public section

/-! Compactness on actual physical-carrier restrictions, transported through
the article's interior quotient charts. -/

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace SteklovLean.Costa

/-- The portion of an actual interior lift chart lying over a measurable
Euclidean set. -/
def costaPhysicalHoleInteriorChartLiftPatch (ε : ℝ) (c : ℂ) (K : Set ℂ) :
    Set (costaPhysicalHoleLocalChartLiftDomain ε c) :=
  {z | z.val ∈ K}

/-- The corresponding actual physical carrier patch, as a subset of the
article's closed carrier with its flat-area measure. -/
def costaPhysicalHoleInteriorChartCarrierPatch (ε : ℝ) (c : ℂ) (K : Set ℂ) :
    Set (CostaPhysicalHoleCarrier ε) :=
  costaPhysicalHoleInteriorChartReading ε c ''
    costaPhysicalHoleInteriorChartLiftPatch ε c K

/-- Pulling an almost-everywhere statement back along a measure-preserving
map preserves its almost-everywhere validity. -/
theorem costa_ae_comp_of_measurePreserving
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β}
    (hμ : MeasurePreserving f μ ν) {P : β → Prop}
    (hP : ∀ᵐ y ∂ν, P y) : ∀ᵐ x ∂μ, P (f x) := by
  apply ae_iff.mpr
  have hnull : ν {y | ¬ P y} = 0 := ae_iff.mp hP
  simpa only [Set.preimage_ofPred_eq] using hμ.preimage_null hnull

/-- Restricting the actual chart measure equivalence to any measurable lift
subset gives the corresponding measure equivalence on its physical image. -/
theorem costaPhysicalHoleInteriorChart_patchEquiv_measurePreserving
    (ε : ℝ) (c : ℂ) (K : Set ℂ) (hK : MeasurableSet K) :
    MeasurePreserving
      ((costaPhysicalHoleInteriorChartReading_measurableEmbedding ε c).equivImage
        (costaPhysicalHoleInteriorChartLiftPatch ε c K))
      ((volume.comap (fun z : costaPhysicalHoleLocalChartLiftDomain ε c => z.val)).comap
        (fun z : costaPhysicalHoleInteriorChartLiftPatch ε c K => z.val))
      (((costaPhysicalHoleFlatAreaMeasure ε).restrict
        (costaPhysicalHoleLocalChartCarrierDomain ε c)).comap
        (fun q : costaPhysicalHoleInteriorChartCarrierPatch ε c K => q.val)) := by
  let U := costaPhysicalHoleLocalChartLiftDomain ε c
  let C := costaPhysicalHoleLocalChartCarrierDomain ε c
  let A := costaPhysicalHoleInteriorChartLiftPatch ε c K
  let B := costaPhysicalHoleInteriorChartCarrierPatch ε c K
  let μU := volume.comap (fun z : U => z.val)
  let μC := (costaPhysicalHoleFlatAreaMeasure ε).restrict C
  let μA := μU.comap (fun z : A => z.val)
  let μB := μC.comap (fun q : B => q.val)
  let read := costaPhysicalHoleInteriorChartReading ε c
  let hreadEmb := costaPhysicalHoleInteriorChartReading_measurableEmbedding ε c
  let e := hreadEmb.equivImage A
  have hA : MeasurableSet A := by
    dsimp [A, costaPhysicalHoleInteriorChartLiftPatch]
    exact hK.preimage measurable_subtype_coe
  have hB : MeasurableSet B := by
    dsimp [B, costaPhysicalHoleInteriorChartCarrierPatch, A,
      costaPhysicalHoleInteriorChartLiftPatch, read]
    exact hreadEmb.measurableSet_image' hA
  have hvalA : MeasurePreserving (fun z : A => z.val) μA (μU.restrict A) := by
    exact measurePreserving_subtype_coe (μa := μU) hA
  have hvalB : MeasurePreserving (fun q : B => q.val) μB
      (μC.restrict B) := by
    exact measurePreserving_subtype_coe
      (μa := μC) hB
  have hread := costaPhysicalHoleInteriorChart_reading_measurePreserving ε c
  have hreadRestricted : MeasurePreserving read (μU.restrict A)
      (μC.restrict B) := by
    have h := hread.restrict_image_emb hreadEmb A
    have hpre : read ⁻¹' B = A := by
      dsimp [B, costaPhysicalHoleInteriorChartCarrierPatch, A,
        costaPhysicalHoleInteriorChartLiftPatch, read]
      exact Set.preimage_image_eq _ hreadEmb.injective
    refine ⟨h.measurable, ?_⟩
    simpa [μU, μC, B, C, read, A,
      costaPhysicalHoleInteriorChartCarrierPatch,
      costaPhysicalHoleInteriorChartLiftPatch, hpre] using h.map_eq
  have hcomp := hreadRestricted.comp hvalA
  have hmaps :
      (μA.map e).map (fun q : B => q.val) =
        μB.map (fun q : B => q.val) := by
    calc
      _ = μA.map ((fun q : B => q.val) ∘ e) :=
        Measure.map_map hvalB.measurable e.measurable
      _ = μA.map (read ∘ (fun z : A => z.val)) := by
        congr 1
      _ = μC.restrict B := hcomp.map_eq
      _ = μB.map (fun q : B => q.val) := hvalB.map_eq.symm
  have hEmbedding : MeasurableEmbedding (fun q : B => q.val) :=
    MeasurableEmbedding.subtype_coe hB
  refine ⟨e.measurable, ?_⟩
  exact hEmbedding.map_injective hmaps

/-- The physical patch subtype carries exactly the flat-area measure
restricted to its image in the Costa carrier. -/
theorem costaPhysicalHoleInteriorChartCarrierPatch_subtypeVal_measurePreserving
    (ε : ℝ) (c : ℂ) (K : Set ℂ) (hK : MeasurableSet K) :
    MeasurePreserving
      (fun q : costaPhysicalHoleInteriorChartCarrierPatch ε c K => q.val)
      (((costaPhysicalHoleFlatAreaMeasure ε).restrict
        (costaPhysicalHoleLocalChartCarrierDomain ε c)).comap
        (fun q : costaPhysicalHoleInteriorChartCarrierPatch ε c K => q.val))
      ((costaPhysicalHoleFlatAreaMeasure ε).restrict
        (costaPhysicalHoleInteriorChartCarrierPatch ε c K)) := by
  let C := costaPhysicalHoleLocalChartCarrierDomain ε c
  let B := costaPhysicalHoleInteriorChartCarrierPatch ε c K
  let μC := (costaPhysicalHoleFlatAreaMeasure ε).restrict C
  have hA : MeasurableSet (costaPhysicalHoleInteriorChartLiftPatch ε c K) := by
    dsimp [costaPhysicalHoleInteriorChartLiftPatch]
    exact hK.preimage measurable_subtype_coe
  have hB : MeasurableSet B := by
    dsimp [B, costaPhysicalHoleInteriorChartCarrierPatch]
    exact (costaPhysicalHoleInteriorChartReading_measurableEmbedding ε c).measurableSet_image' hA
  have hBC : B ⊆ C := by
    rintro q ⟨z, hz, rfl⟩
    change costaTorusProjection z.val ∈ costaPhysicalHoleLocalChartTorusDomain ε c
    have hzint : costaTorusProjection z.val ∈
        interior (costaPhysicalHoleDomain ε) := by
      simpa [costaPhysicalHoleInteriorLift] using z.property.2
    exact ⟨⟨z.val, z.property.1, rfl⟩, hzint⟩
  have hsubtype : MeasurePreserving (fun q : B => q.val)
      (μC.comap (fun q : B => q.val)) (μC.restrict B) :=
    measurePreserving_subtype_coe (μa := μC) hB
  have htarget : μC.restrict B =
      (costaPhysicalHoleFlatAreaMeasure ε).restrict B := by
    rw [Measure.restrict_restrict hB]
    congr 1
    exact Set.inter_eq_left.mpr hBC
  exact ⟨hsubtype.measurable, by rw [hsubtype.map_eq, htarget]⟩

/-- L² on a physical-patch subtype is isometrically equivalent to L² of the
canonical flat-area restriction on that same patch. -/
noncomputable def costaPhysicalHoleInteriorChartCarrierPatchLpEquiv
    (ε : ℝ) (c : ℂ) (K : Set ℂ) (hK : MeasurableSet K) :
    Lp ℝ 2 ((costaPhysicalHoleFlatAreaMeasure ε).restrict
      (costaPhysicalHoleInteriorChartCarrierPatch ε c K)) ≃ₗᵢ[ℝ]
    Lp ℝ 2
      (((costaPhysicalHoleFlatAreaMeasure ε).restrict
        (costaPhysicalHoleLocalChartCarrierDomain ε c)).comap
        (fun q : costaPhysicalHoleInteriorChartCarrierPatch ε c K => q.val)) := by
  classical
  let B := costaPhysicalHoleInteriorChartCarrierPatch ε c K
  let valB : B → CostaPhysicalHoleCarrier ε := fun q => q.val
  let patchMeasure :=
    ((costaPhysicalHoleFlatAreaMeasure ε).restrict
      (costaPhysicalHoleLocalChartCarrierDomain ε c)).comap valB
  have hA : MeasurableSet (costaPhysicalHoleInteriorChartLiftPatch ε c K) := by
    dsimp [costaPhysicalHoleInteriorChartLiftPatch]
    exact hK.preimage measurable_subtype_coe
  have hB : MeasurableSet B := by
    dsimp [B, costaPhysicalHoleInteriorChartCarrierPatch]
    exact (costaPhysicalHoleInteriorChartReading_measurableEmbedding ε c).measurableSet_image' hA
  have hEmbedding : MeasurableEmbedding valB := MeasurableEmbedding.subtype_coe hB
  have hvalB := costaPhysicalHoleInteriorChartCarrierPatch_subtypeVal_measurePreserving
    ε c K hK
  let pull : Lp ℝ 2 ((costaPhysicalHoleFlatAreaMeasure ε).restrict B) →ₗᵢ[ℝ]
      Lp ℝ 2 patchMeasure :=
    Lp.compMeasurePreservingₗᵢ ℝ valB hvalB
  have hsurj : Function.Surjective pull := by
    intro f
    let extFun : CostaPhysicalHoleCarrier ε → ℝ := fun q =>
      if hq : q ∈ B then f ⟨q, hq⟩ else 0
    have hcomp : extFun ∘ valB = (f : B → ℝ) := by
      funext q
      simp [extFun, valB]
    have hmemMap : MemLp extFun 2 (patchMeasure.map valB) := by
      exact (hEmbedding.memLp_map_measure_iff (μ := patchMeasure)).mpr (by
        simpa only [hcomp] using (Lp.memLp f))
    have hmem : MemLp extFun 2
        ((costaPhysicalHoleFlatAreaMeasure ε).restrict B) := by
      rw [← hvalB.map_eq]
      exact hmemMap
    let F : Lp ℝ 2 ((costaPhysicalHoleFlatAreaMeasure ε).restrict B) := hmem.toLp extFun
    refine ⟨F, ?_⟩
    apply Lp.ext
    have hF : (F : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[
        (costaPhysicalHoleFlatAreaMeasure ε).restrict B] extFun := hmem.coeFn_toLp
    have hFcomp := costa_ae_comp_of_measurePreserving hvalB hF
    have hpull := Lp.coeFn_compMeasurePreserving F hvalB
    calc
      (pull F : B → ℝ) =ᵐ[patchMeasure]
          (F : CostaPhysicalHoleCarrier ε → ℝ) ∘ valB := hpull
      _ =ᵐ[patchMeasure] extFun ∘ valB := hFcomp
      _ =ᵐ[patchMeasure] (f : B → ℝ) := by rw [hcomp]
  exact LinearIsometryEquiv.ofSurjective pull hsurj

/-- Compactness of the completed Costa value on a genuine physical carrier
patch obtained by transporting an interior lift-patch Rellich operator. The
target measure is the comap of the actual flat-area restriction along the
carrier subtype, and the representative is the actual completed physical
value. -/
theorem costaCompleted_interiorChart_pullback_isCompactOperator_on_physicalPatch
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (c : ℂ) (hc : c ∈ costaPhysicalHoleLocalChartLiftDomain ε c)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ costaPhysicalHoleLocalChartLiftDomain ε c)
    (K : Set ℂ) (hK : MeasurableSet K)
    (hKU : K ⊆ costaPhysicalHoleLocalChartLiftDomain ε c)
    (hψone : ∀ z ∈ K, ψ z = 1) :
    ∃ Q : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α →L[ℝ]
        Lp ℝ 2
          (((costaPhysicalHoleFlatAreaMeasure ε).restrict
            (costaPhysicalHoleLocalChartCarrierDomain ε c)).comap
            (fun q : costaPhysicalHoleInteriorChartCarrierPatch ε c K => q.val)),
      IsCompactOperator Q ∧
      ∀ u, (Q u :
          costaPhysicalHoleInteriorChartCarrierPatch ε c K → ℝ) =ᵐ[
          (((costaPhysicalHoleFlatAreaMeasure ε).restrict
            (costaPhysicalHoleLocalChartCarrierDomain ε c)).comap
            (fun q : costaPhysicalHoleInteriorChartCarrierPatch ε c K => q.val))]
        fun q => costaArticlePhysicalHoleCompletedValueL2
          hHM ε hε hεatlas hεnormal α u q.val := by
  let U := costaPhysicalHoleLocalChartLiftDomain ε c
  let A := costaPhysicalHoleInteriorChartLiftPatch ε c K
  let B := costaPhysicalHoleInteriorChartCarrierPatch ε c K
  let valU : U → ℂ := fun z => z.val
  let μU := volume.comap valU
  let μA := μU.restrict A
  let valA : A → U := fun z => z.val
  let liftPatchMeasure := μU.comap valA
  let hreadEmb := costaPhysicalHoleInteriorChartReading_measurableEmbedding ε c
  let e := hreadEmb.equivImage A
  let patchMeasure :=
    ((costaPhysicalHoleFlatAreaMeasure ε).restrict
      (costaPhysicalHoleLocalChartCarrierDomain ε c)).comap
        (fun q : B => q.val)
  have hUset : MeasurableSet U := by
    dsimp [U, costaPhysicalHoleLocalChartLiftDomain]
    exact measurableSet_ball.inter
      (costaPhysicalHoleInteriorLift_isOpen ε).measurableSet
  have hsubU : MeasurePreserving valU μU (volume.restrict U) := by
    exact measurePreserving_subtype_coe hUset
  have hrestricted := hsubU.restrict_preimage hK
  have htarget : (volume.restrict U).restrict K = volume.restrict K := by
    rw [Measure.restrict_restrict hK]
    congr 1
    exact Set.inter_eq_left.mpr hKU
  have hvalUK : MeasurePreserving valU μA (volume.restrict K) := by
    refine ⟨hsubU.measurable, ?_⟩
    rw [← htarget]
    dsimp [μA]
    have hApre : A = valU ⁻¹' K := by
      ext z
      rfl
    rw [hApre]
    exact hrestricted.map_eq
  have hA : MeasurableSet A := by
    dsimp [A, costaPhysicalHoleInteriorChartLiftPatch]
    exact hK.preimage measurable_subtype_coe
  have hvalA : MeasurePreserving valA liftPatchMeasure μA := by
    exact measurePreserving_subtype_coe (μa := μU) hA
  have hpatchMP :
      MeasurePreserving e liftPatchMeasure patchMeasure := by
    change MeasurePreserving
      ((costaPhysicalHoleInteriorChartReading_measurableEmbedding ε c).equivImage A)
      ((volume.comap (fun z : U => z.val)).comap (fun z : A => z.val))
      (((costaPhysicalHoleFlatAreaMeasure ε).restrict
        (costaPhysicalHoleLocalChartCarrierDomain ε c)).comap
        (fun q : B => q.val))
    exact costaPhysicalHoleInteriorChart_patchEquiv_measurePreserving ε c K hK
  obtain ⟨R, hRcompact, hRrep⟩ :=
    costaCompleted_interiorChart_pullback_isCompactOperator_on_set
      hHM ε hε hεatlas hεnormal α c hc ψ hψ hψc hψU K hK hψone
  let pullU : Lp ℝ 2 (volume.restrict K) →ₗᵢ[ℝ] Lp ℝ 2 μA :=
    Lp.compMeasurePreservingₗᵢ ℝ valU hvalUK
  let pullA : Lp ℝ 2 μA →ₗᵢ[ℝ] Lp ℝ 2 liftPatchMeasure :=
    Lp.compMeasurePreservingₗᵢ ℝ valA hvalA
  let pullPatch : Lp ℝ 2 liftPatchMeasure →ₗᵢ[ℝ] Lp ℝ 2 patchMeasure :=
    Lp.compMeasurePreservingₗᵢ ℝ e.symm hpatchMP.symm
  let Q := pullPatch.toContinuousLinearMap.comp
      (pullA.toContinuousLinearMap.comp (pullU.toContinuousLinearMap.comp R))
  have hcompact : IsCompactOperator Q := by
    exact ((hRcompact.clm_comp pullU.toContinuousLinearMap).clm_comp
      pullA.toContinuousLinearMap).clm_comp pullPatch.toContinuousLinearMap
  refine ⟨Q, hcompact, ?_⟩
  intro u
  have hR := hRrep u
  have hU : (pullU (R u) : U → ℝ) =ᵐ[μA]
      fun z : U => (R u) z.val := by
    exact Lp.coeFn_compMeasurePreserving (R u) hvalUK
  have hRcomp := costa_ae_comp_of_measurePreserving hvalUK hR
  have hUactual : (pullU (R u) : U → ℝ) =ᵐ[μA]
      fun z : U => costaPhysicalHoleInteriorChartCarrierPullback ε c
        (costaArticlePhysicalHoleCompletedValueL2
          hHM ε hε hεatlas hεnormal α u) z.val :=
    hU.trans hRcomp
  have hcompA := costa_ae_comp_of_measurePreserving hvalA hUactual
  have hpullA := Lp.coeFn_compMeasurePreserving (pullU (R u)) hvalA
  have hAactual : (pullA (pullU (R u)) : A → ℝ) =ᵐ[liftPatchMeasure]
      fun z : A => costaPhysicalHoleInteriorChartCarrierPullback ε c
        (costaArticlePhysicalHoleCompletedValueL2
          hHM ε hε hεatlas hεnormal α u) z.val.val :=
    hpullA.trans hcompA
  have hphysical := costa_ae_comp_of_measurePreserving hpatchMP.symm hAactual
  have hQ : (Q u : B → ℝ) =ᵐ[patchMeasure]
      fun q : B => (pullA (pullU (R u))) (e.symm q) := by
    change pullPatch (pullA (pullU (R u))) =ᵐ[patchMeasure] _
    exact Lp.coeFn_compMeasurePreserving
      (pullA (pullU (R u))) hpatchMP.symm
  calc
    (Q u : B → ℝ) =ᵐ[patchMeasure]
        fun q : B => (pullA (pullU (R u))) (e.symm q) := hQ
    _ =ᵐ[patchMeasure]
        fun q : B => costaArticlePhysicalHoleCompletedValueL2
          hHM ε hε hεatlas hεnormal α u q.val := by
      filter_upwards [hphysical] with q hq
      have heApply (z : A) :
          (e z).val = costaPhysicalHoleInteriorChartReading ε c z.val := rfl
      have hread : costaPhysicalHoleInteriorChartReading ε c
          ((e.symm q).val) = q.val := by
        rw [← heApply (e.symm q)]
        exact congrArg Subtype.val (e.apply_symm_apply q)
      have hpull : costaPhysicalHoleInteriorChartCarrierPullback ε c
          (costaArticlePhysicalHoleCompletedValueL2
            hHM ε hε hεatlas hεnormal α u) ((e.symm q).val).val =
          costaArticlePhysicalHoleCompletedValueL2
            hHM ε hε hεatlas hεnormal α u
              (costaPhysicalHoleInteriorChartReading ε c ((e.symm q).val)) := by
        simp [costaPhysicalHoleInteriorChartCarrierPullback]
      exact hq.trans (hpull.trans (congrArg
        (fun x : CostaPhysicalHoleCarrier ε =>
          costaArticlePhysicalHoleCompletedValueL2
            hHM ε hε hεatlas hεnormal α u x) hread))

/-- The transported interior operator is compact into the canonical
flat-area restriction on the physical carrier patch, with the article's
completed physical value as its representative. -/
theorem costaCompleted_interiorChart_pullback_isCompactOperator_on_physicalRestriction
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (c : ℂ) (hc : c ∈ costaPhysicalHoleLocalChartLiftDomain ε c)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ costaPhysicalHoleLocalChartLiftDomain ε c)
    (K : Set ℂ) (hK : MeasurableSet K)
    (hKU : K ⊆ costaPhysicalHoleLocalChartLiftDomain ε c)
    (hψone : ∀ z ∈ K, ψ z = 1) :
    ∃ Q : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α →L[ℝ]
        Lp ℝ 2
          ((costaPhysicalHoleFlatAreaMeasure ε).restrict
            (costaPhysicalHoleInteriorChartCarrierPatch ε c K)),
      IsCompactOperator Q ∧
      ∀ u, (Q u : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[
          (costaPhysicalHoleFlatAreaMeasure ε).restrict
            (costaPhysicalHoleInteriorChartCarrierPatch ε c K)]
        fun q => costaArticlePhysicalHoleCompletedValueL2
          hHM ε hε hεatlas hεnormal α u q := by
  let B := costaPhysicalHoleInteriorChartCarrierPatch ε c K
  let patchMeasure :=
    ((costaPhysicalHoleFlatAreaMeasure ε).restrict
      (costaPhysicalHoleLocalChartCarrierDomain ε c)).comap
        (fun q : B => q.val)
  let e := costaPhysicalHoleInteriorChartCarrierPatchLpEquiv ε c K hK
  obtain ⟨Qpatch, hcompact, hrep⟩ :=
    costaCompleted_interiorChart_pullback_isCompactOperator_on_physicalPatch
      hHM ε hε hεatlas hεnormal α c hc ψ hψ hψc hψU K hK hKU hψone
  let extend : Lp ℝ 2 patchMeasure →L[ℝ]
      Lp ℝ 2 ((costaPhysicalHoleFlatAreaMeasure ε).restrict B) :=
    e.toContinuousLinearEquiv.symm.toContinuousLinearMap
  let Q : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α →L[ℝ]
      Lp ℝ 2 ((costaPhysicalHoleFlatAreaMeasure ε).restrict B) := extend.comp Qpatch
  have hcompactQ : IsCompactOperator Q := hcompact.clm_comp extend
  refine ⟨Q, hcompactQ, ?_⟩
  intro u
  let F := costaArticlePhysicalHoleCompletedValueL2 hHM ε hε hεatlas hεnormal α u
  let restrict := LpMeasureRestriction.continuous (𝕜 := ℝ) (E := ℝ) (p := 2)
    (Measure.restrict_le_self : (costaPhysicalHoleFlatAreaMeasure ε).restrict B ≤
      costaPhysicalHoleFlatAreaMeasure ε)
  have hvalB := costaPhysicalHoleInteriorChartCarrierPatch_subtypeVal_measurePreserving
    ε c K hK
  have hrestrict : (restrict F : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[
      (costaPhysicalHoleFlatAreaMeasure ε).restrict B] F :=
    LpMeasureRestriction.continuous_coe_ae
      (𝕜 := ℝ) (E := ℝ) (p := 2)
      (Measure.restrict_le_self : (costaPhysicalHoleFlatAreaMeasure ε).restrict B ≤
        costaPhysicalHoleFlatAreaMeasure ε) F
  have hrestrictComp := costa_ae_comp_of_measurePreserving hvalB hrestrict
  have hcoeff : (e (restrict F) : B → ℝ) =ᵐ[patchMeasure]
      fun q : B => F q.val := by
    change (Lp.compMeasurePreserving (fun q : B => q.val) hvalB (restrict F) : B → ℝ) =ᵐ[
      patchMeasure] fun q : B => F q.val
    exact (Lp.coeFn_compMeasurePreserving (restrict F) hvalB).trans hrestrictComp
  have hQrep : (Qpatch u : B → ℝ) =ᵐ[patchMeasure]
      fun q : B => F q.val := by
    simpa [F, patchMeasure, B] using hrep u
  have hclass : e (restrict F) = Qpatch u := by
    apply Lp.ext
    exact hcoeff.trans hQrep.symm
  have hresult : Q u = restrict F := by
    change e.toContinuousLinearEquiv.symm (Qpatch u) = restrict F
    apply e.injective
    calc
      e (e.symm (Qpatch u)) = Qpatch u := e.apply_symm_apply _
      _ = e (restrict F) := hclass.symm
  exact (Lp.ext_iff.mp hresult).trans hrestrict

end SteklovLean.Costa
