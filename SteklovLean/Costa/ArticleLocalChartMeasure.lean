module

public import SteklovLean.Costa.ArticleEnergyGradientL2
public import SteklovLean.Costa.ArticleMassFactorization
public import SteklovLean.Costa.TorusHaarPairings

@[expose] public section

/-! Local measure transport for the actual physical-hole lift. -/

noncomputable section
namespace SteklovLean.Costa

open MeasureTheory Set
open scoped NNReal

def costaPhysicalHoleLocalChartLiftDomain (ε : ℝ) (c : ℂ) : Set ℂ :=
  Metric.ball c (1 / 4 : ℝ) ∩ costaPhysicalHoleInteriorLift ε

def costaPhysicalHoleLocalChartTorusDomain (ε : ℝ) (c : ℂ) :
    Set CostaParameterTorus :=
  (costaTorusProjection '' Metric.ball c (1 / 4 : ℝ)) ∩
    interior (costaPhysicalHoleDomain ε)

/-- Restrict the Euclidean-to-Haar chart measure equivalence to any measurable
torus region. The source remains volume on the actual ball/preimage set, and
the target remains normalized Haar measure on the image intersection. -/
theorem costaTorusProjection_measurePreserving_quarter_ball_restrict
    (c : ℂ) {U : Set CostaParameterTorus} (hU : MeasurableSet U) :
    MeasurePreserving costaTorusProjection
      (volume.restrict (Metric.ball c (1 / 4 : ℝ) ∩ costaTorusProjection ⁻¹' U))
      (costaTorusHaarProbability.restrict
        ((costaTorusProjection '' Metric.ball c (1 / 4 : ℝ)) ∩ U)) := by
  have hbase := costaTorusProjection_measurePreserving_quarter_ball c
  have hp : Measurable costaTorusProjection := hbase.measurable
  have h := hbase.restrict_preimage hU
  have hpre : MeasurableSet (costaTorusProjection ⁻¹' U) := hU.preimage hp
  have hsource :
      volume.restrict (Metric.ball c (1 / 4 : ℝ) ∩ costaTorusProjection ⁻¹' U) =
        (volume.restrict (Metric.ball c (1 / 4 : ℝ))).restrict
          (costaTorusProjection ⁻¹' U) := by
    rw [Measure.restrict_restrict hpre, Set.inter_comm]
  have htarget :
      (costaTorusHaarProbability.restrict
        (costaTorusProjection '' Metric.ball c (1 / 4 : ℝ))).restrict U =
        costaTorusHaarProbability.restrict
          ((costaTorusProjection '' Metric.ball c (1 / 4 : ℝ)) ∩ U) := by
    rw [Measure.restrict_restrict hU, Set.inter_comm]
  refine ⟨hp, ?_⟩
  calc
    (volume.restrict (Metric.ball c (1 / 4 : ℝ) ∩ costaTorusProjection ⁻¹' U)).map
        costaTorusProjection =
      ((volume.restrict (Metric.ball c (1 / 4 : ℝ))).restrict
        (costaTorusProjection ⁻¹' U)).map costaTorusProjection := by rw [hsource]
    _ = (costaTorusHaarProbability.restrict
        (costaTorusProjection '' Metric.ball c (1 / 4 : ℝ))).restrict U := h.map_eq
    _ = costaTorusHaarProbability.restrict
        ((costaTorusProjection '' Metric.ball c (1 / 4 : ℝ)) ∩ U) := htarget

/-- On the actual Costa physical-hole interior, every local quotient chart
pushes Euclidean volume to the normalized Haar restriction on that part of
the physical domain. -/
theorem costaPhysicalHoleInteriorChart_measurePreserving
    (ε : ℝ) (c : ℂ) :
    MeasurePreserving costaTorusProjection
      (volume.restrict (costaPhysicalHoleLocalChartLiftDomain ε c))
      (costaTorusHaarProbability.restrict
        (costaPhysicalHoleLocalChartTorusDomain ε c)) := by
  have hU : MeasurableSet (interior (costaPhysicalHoleDomain ε)) :=
    isOpen_interior.measurableSet
  simpa [costaPhysicalHoleLocalChartLiftDomain,
    costaPhysicalHoleLocalChartTorusDomain, costaPhysicalHoleInteriorLift] using
      costaTorusProjection_measurePreserving_quarter_ball_restrict c hU

/-- The portion of the actual physical-hole carrier represented by a given
interior quotient chart. -/
def costaPhysicalHoleLocalChartCarrierDomain (ε : ℝ) (c : ℂ) :
    Set (CostaPhysicalHoleCarrier ε) :=
  {q | q.val ∈ costaPhysicalHoleLocalChartTorusDomain ε c}

/-- Read the lifted interior chart as a point of the actual closed carrier. -/
def costaPhysicalHoleInteriorChartReading (ε : ℝ) (c : ℂ) :
    costaPhysicalHoleLocalChartLiftDomain ε c → CostaPhysicalHoleCarrier ε :=
  fun z => ⟨costaTorusProjection z.val, by
    exact interior_subset (by
      simpa [costaPhysicalHoleInteriorLift] using z.property.2)⟩

/-- The genuine lift-to-carrier reading preserves the restricted flat-area
measure. This composes the Euclidean-to-Haar chart with the actual carrier
measure adapter, without replacing the physical domain by a model domain. -/
theorem costaPhysicalHoleInteriorChart_reading_measurePreserving
    (ε : ℝ) (c : ℂ) :
    MeasurePreserving (costaPhysicalHoleInteriorChartReading ε c)
      (volume.comap (fun z : costaPhysicalHoleLocalChartLiftDomain ε c => z.val))
      ((costaPhysicalHoleFlatAreaMeasure ε).restrict
        (costaPhysicalHoleLocalChartCarrierDomain ε c)) := by
  let D := costaPhysicalHoleDomain ε
  let T := costaPhysicalHoleLocalChartTorusDomain ε c
  let C := costaPhysicalHoleLocalChartCarrierDomain ε c
  let U := costaPhysicalHoleLocalChartLiftDomain ε c
  have hD : MeasurableSet D := (costaPhysicalHoleDomain_isClosed ε).measurableSet
  have hprojOpen : IsOpenMap costaTorusProjection := by
    change IsOpenMap (fun z : ℂ => (z : CostaParameterTorus))
    exact QuotientAddGroup.isOpenMap_coe
  have himage : IsOpen (costaTorusProjection '' Metric.ball c (1 / 4 : ℝ)) :=
    hprojOpen (Metric.ball c (1 / 4 : ℝ)) Metric.isOpen_ball
  have hT : MeasurableSet T := by
    dsimp [T]
    exact himage.measurableSet.inter isOpen_interior.measurableSet
  have hTD : T ⊆ D := by
    intro q hq
    exact interior_subset hq.2
  have htarget :
      (costaTorusHaarProbability.restrict D).restrict T =
        costaTorusHaarProbability.restrict T := by
    rw [Measure.restrict_restrict hT]
    congr 1
    exact Set.inter_eq_left.mpr hTD
  have hflat : MeasurePreserving (fun q : CostaPhysicalHoleCarrier ε => q.val)
      (costaPhysicalHoleFlatAreaMeasure ε)
      (costaTorusHaarProbability.restrict D) := by
    refine ⟨measurable_subtype_coe, ?_⟩
    simpa [D] using costaPhysicalHoleFlatAreaMeasure_map_subtypeVal ε
  have hflatLocal := hflat.restrict_preimage hT
  have hflatTarget : MeasurePreserving (fun q : CostaPhysicalHoleCarrier ε => q.val)
      ((costaPhysicalHoleFlatAreaMeasure ε).restrict (Subtype.val ⁻¹' T))
      (costaTorusHaarProbability.restrict T) := by
    refine ⟨hflat.measurable, ?_⟩
    calc
      _ = (costaTorusHaarProbability.restrict D).restrict T := hflatLocal.map_eq
      _ = costaTorusHaarProbability.restrict T := htarget
  have hprojection := costaPhysicalHoleInteriorChart_measurePreserving ε c
  have hU : MeasurableSet U := by
    dsimp [U, costaPhysicalHoleLocalChartLiftDomain]
    exact measurableSet_ball.inter (costaPhysicalHoleInteriorLift_isOpen ε).measurableSet
  have hsubtype : MeasurePreserving
      (fun z : U => z.val)
      (volume.comap (fun z : U => z.val)) (volume.restrict U) := by
    exact measurePreserving_subtype_coe hU
  have hprojectionLift := hprojection.comp hsubtype
  have hreadMeasurable : Measurable (costaPhysicalHoleInteriorChartReading ε c) := by
    have hval : Measurable
        (fun z : U => costaTorusProjection z.val) :=
      hprojection.measurable.comp measurable_subtype_coe
    exact hval.subtype_mk (h := fun z => by
      exact interior_subset (by
        simpa [costaPhysicalHoleInteriorLift] using z.property.2))
  have hvalEmbedding : MeasurableEmbedding
      (fun q : CostaPhysicalHoleCarrier ε => q.val) :=
    MeasurableEmbedding.subtype_coe hD
  refine ⟨hreadMeasurable, ?_⟩
  apply hvalEmbedding.map_injective
  change ((volume.comap (fun z : U => z.val)).map
      (costaPhysicalHoleInteriorChartReading ε c)).map
      (fun q : CostaPhysicalHoleCarrier ε => q.val) =
    ((costaPhysicalHoleFlatAreaMeasure ε).restrict C).map
      (fun q : CostaPhysicalHoleCarrier ε => q.val)
  rw [Measure.map_map measurable_subtype_coe hreadMeasurable]
  have hcomp :
      (Subtype.val ∘ costaPhysicalHoleInteriorChartReading ε c) =
        fun z => costaTorusProjection z.val := by
    funext z
    rfl
  rw [hcomp]
  have hC : C = (Subtype.val ⁻¹' T : Set (CostaPhysicalHoleCarrier ε)) := rfl
  rw [hC]
  calc
    _ = costaTorusHaarProbability.restrict T := by
      change Measure.map (costaTorusProjection ∘ (fun z : U => z.val))
        (volume.comap (fun z : U => z.val)) = costaTorusHaarProbability.restrict T
      exact hprojectionLift.map_eq
    _ = _ := hflatTarget.map_eq.symm


/-- An L² class on the actual flat-area carrier pulls back to Euclidean L² on
the lift of its local physical-interior chart. -/
theorem costaPhysicalHoleInteriorChart_carrier_memLp_pullback
    (ε : ℝ) (c : ℂ)
    (f : Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε)) :
    MemLp (fun z : costaPhysicalHoleLocalChartLiftDomain ε c =>
      f (costaPhysicalHoleInteriorChartReading ε c z)) 2
      (volume.comap
        (fun z : costaPhysicalHoleLocalChartLiftDomain ε c => z.val)) := by
  have hf := (Lp.memLp f).restrict
    (costaPhysicalHoleLocalChartCarrierDomain ε c)
  exact hf.comp_measurePreserving
    (costaPhysicalHoleInteriorChart_reading_measurePreserving ε c)

/-- Extend the carrier-class pullback by zero outside its local lift chart, so
it is represented by an ordinary function on the complex plane. -/
noncomputable def costaPhysicalHoleInteriorChartCarrierPullback
    (ε : ℝ) (c : ℂ) (f : Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε)) :
    ℂ → ℝ := by
  classical
  exact fun z => if hz : z ∈ costaPhysicalHoleLocalChartLiftDomain ε c then
    f (costaPhysicalHoleInteriorChartReading ε c ⟨z, hz⟩) else 0

/-- The actual carrier L² class has an ordinary Euclidean L² representative
on the lifted physical-interior chart, for Euclidean volume restricted to
that chart. -/
theorem costaPhysicalHoleInteriorChart_carrier_memLp_ambient_pullback
    (ε : ℝ) (c : ℂ)
    (f : Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε)) :
    MemLp (costaPhysicalHoleInteriorChartCarrierPullback ε c f) 2
      (volume.restrict (costaPhysicalHoleLocalChartLiftDomain ε c)) := by
  classical
  let U := costaPhysicalHoleLocalChartLiftDomain ε c
  have hU : MeasurableSet U := by
    dsimp [U, costaPhysicalHoleLocalChartLiftDomain]
    exact measurableSet_ball.inter (costaPhysicalHoleInteriorLift_isOpen ε).measurableSet
  have hsubtype : MeasurePreserving (fun z : U => z.val)
      (volume.comap (fun z : U => z.val)) (volume.restrict U) :=
    measurePreserving_subtype_coe hU
  have hsubtypeEmbedding : MeasurableEmbedding (fun z : U => z.val) :=
    MeasurableEmbedding.subtype_coe hU
  have hcomp :
      costaPhysicalHoleInteriorChartCarrierPullback ε c f ∘ (fun z : U => z.val) =
        fun z : U => f (costaPhysicalHoleInteriorChartReading ε c z) := by
    funext z
    simp [costaPhysicalHoleInteriorChartCarrierPullback, U]
  have hmem := costaPhysicalHoleInteriorChart_carrier_memLp_pullback ε c f
  have hmemMap : MemLp (costaPhysicalHoleInteriorChartCarrierPullback ε c f) 2
      ((volume.comap (fun z : U => z.val)).map (fun z : U => z.val)) := by
    exact (hsubtypeEmbedding.memLp_map_measure_iff
      (μ := volume.comap (fun z : U => z.val))).mpr (by
        simpa only [hcomp] using hmem)
  simpa only [hsubtype.map_eq] using hmemMap

/-- The completed value reading is an ordinary Euclidean L² function in each
actual local lift chart. -/
theorem costaArticlePhysicalHoleCompletedValueL2_localChart_memLp
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (c : ℂ)
    (u : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) :
    MemLp (costaPhysicalHoleInteriorChartCarrierPullback ε c
      (costaArticlePhysicalHoleCompletedValueL2 hHM ε hε ha hn α u)) 2
      (volume.restrict (costaPhysicalHoleLocalChartLiftDomain ε c)) :=
  costaPhysicalHoleInteriorChart_carrier_memLp_ambient_pullback ε c _

/-- Each completed directional gradient reading is an ordinary Euclidean L²
function in the actual local lift chart. -/
theorem costaArticlePhysicalHoleCompletedGradientL2_localChart_memLp
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (z : ℂ) (hz : ‖z‖ = 1) (c : ℂ)
    (u : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) :
    MemLp (costaPhysicalHoleInteriorChartCarrierPullback ε c
      (costaArticlePhysicalHoleCompletedGradientDirectionL2
        hHM ε hε ha hn α z hz u)) 2
      (volume.restrict (costaPhysicalHoleLocalChartLiftDomain ε c)) :=
  costaPhysicalHoleInteriorChart_carrier_memLp_ambient_pullback ε c _

end SteklovLean.Costa
