module

public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import SteklovLean.Costa.ArticleBoundaryPhysicalCompactness
public import SteklovLean.Costa.ArticleFiniteLocalCompactness
public import SteklovLean.Costa.ArticleInteriorChartPhysicalCompactness

@[expose] public section

/-! Finite assembly for the completed physical value in its original flat
area measure. The local compactness hypotheses below are exact restrictions
of that same measure, so no change of carrier or measure is hidden in the
assembly step. -/

noncomputable section
set_option linter.style.haveILetI false

open Manifold MeasureTheory Set
open scoped ContDiff Manifold NNReal Topology

namespace SteklovLean.Costa

theorem costa_compactOperator_restrict_univ_inter
    {X E : Type*} [MeasurableSpace X]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {U : Set X}
    (Q : E →L[ℝ] Lp ℝ 2 (μ.restrict U))
    (hQ : IsCompactOperator Q) (f : E → X → ℝ)
    (hrep : ∀ u, (Q u : X → ℝ) =ᵐ[μ.restrict U] f u) :
    ∃ Q' : E →L[ℝ] Lp ℝ 2 (μ.restrict (Set.univ ∩ U)),
      IsCompactOperator Q' ∧
      ∀ u, (Q' u : X → ℝ) =ᵐ[μ.restrict (Set.univ ∩ U)] f u := by
  have hle : μ.restrict (Set.univ ∩ U) ≤ ENNReal.ofReal 1 • μ.restrict U := by
    have hmono : μ.restrict (Set.univ ∩ U) ≤ μ.restrict U :=
      Measure.restrict_mono_set μ Set.inter_subset_right
    simpa using hmono
  let P : Lp ℝ 2 (μ.restrict U) →L[ℝ]
      Lp ℝ 2 (μ.restrict (Set.univ ∩ U)) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle
  let Q' := P.comp Q
  have hQ'compact : IsCompactOperator Q' := hQ.clm_comp P
  refine ⟨Q', hQ'compact, ?_⟩
  intro u
  have hP := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle (Q u)
  have hrep' := (Measure.absolutelyContinuous_of_le_smul hle).ae_eq (hrep u)
  exact hP.trans hrep'

/-- A finite measurable cover with compact local restrictions makes the
completed physical value image of the energy unit ball totally bounded in the
article's original flat-area `L²` space. The local operators must agree almost
everywhere with the actual completed value on each restricted carrier. -/
theorem costaCompletedPhysicalValueL2_image_closedBall_totallyBounded_of_finiteLocalCompactRestrictions
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → Set (CostaPhysicalHoleCarrier ε))
    (hcover : Set.univ ⊆ ⋃ i, P i)
    (hlocal : ∀ i, ∃ Q :
        costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α →L[ℝ]
          Lp ℝ 2 ((costaPhysicalHoleFlatAreaMeasure ε).restrict
            (Set.univ ∩ P i)),
      IsCompactOperator Q ∧
      ∀ u, (Q u : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[
          (costaPhysicalHoleFlatAreaMeasure ε).restrict (Set.univ ∩ P i)]
        fun q => costaArticlePhysicalHoleCompletedValueL2
          hHM ε hε hεatlas hεnormal α u q) :
    TotallyBounded
      ((costaArticlePhysicalHoleCompletedValueL2
        hHM ε hε hεatlas hεnormal α) ''
          Metric.closedBall
            (0 : costaArticlePhysicalHoleEnergyCompletion
              hHM ε hε hεatlas hεnormal α) 1) := by
  let μ := costaPhysicalHoleFlatAreaMeasure ε
  let V := costaArticlePhysicalHoleCompletedValueL2 hHM ε hε hεatlas hεnormal α
  let family : Set (Lp ℝ 2 μ) := V '' Metric.closedBall
    (0 : costaArticlePhysicalHoleEnergyCompletion
      hHM ε hε hεatlas hεnormal α) 1
  let hμuniv : MeasurePreserving id (μ.restrict Set.univ) μ := by
    constructor
    · exact measurable_id
    · rw [Measure.map_id, Measure.restrict_univ]
  let E : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 (μ.restrict Set.univ) :=
    Lp.compMeasurePreservingₗᵢ ℝ id hμuniv
  have hEimage : TotallyBounded (E '' family) := by
    refine totallyBounded_of_finite_cover_L2_restrictions μ Set.univ P
      (E '' family) hcover ?_
    intro i
    obtain ⟨Q, hQcompact, hQrep⟩ := hlocal i
    have hsmall : μ.restrict (Set.univ ∩ P i) ≤ μ.restrict Set.univ :=
      Measure.restrict_mono
        (inter_subset_left : Set.univ ∩ P i ⊆ Set.univ) le_rfl
    have himage : finiteCoverLpRestriction μ Set.univ P i '' (E '' family) ⊆
        Q '' Metric.closedBall
          (0 : costaArticlePhysicalHoleEnergyCompletion
            hHM ε hε hεatlas hεnormal α) 1 := by
      rintro y ⟨f, ⟨g, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
      refine ⟨u, hu, ?_⟩
      apply Lp.ext
      have hrestrict := LpMeasureRestriction.continuous_coe_ae
        (𝕜 := ℝ) (E := ℝ) (p := 2)
        hsmall (E (V u))
      have hrestrict' :
          (finiteCoverLpRestriction μ Set.univ P i (E (V u)) :
            CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[μ.restrict (Set.univ ∩ P i)]
              (E (V u) : CostaPhysicalHoleCarrier ε → ℝ) := by
        simpa [finiteCoverLpRestriction, μ] using hrestrict
      have hE := Lp.coeFn_compMeasurePreserving (V u) hμuniv
      have hE' : (E (V u) : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[
          μ.restrict (Set.univ ∩ P i)] (V u : CostaPhysicalHoleCarrier ε → ℝ) := by
        have hEsub := hE.filter_mono (ae_mono hsmall)
        simpa [E, μ] using hEsub
      exact (hrestrict'.trans (hE'.trans (hQrep u).symm)).symm
    have hQball : TotallyBounded
        (Q '' Metric.closedBall
          (0 : costaArticlePhysicalHoleEnergyCompletion
            hHM ε hε hεatlas hεnormal α) 1) := by
      have hclosure :=
        (isCompactOperator_iff_isCompact_closure_image_closedBall
          (Q : costaArticlePhysicalHoleEnergyCompletion
            hHM ε hε hεatlas hεnormal α →ₗ[ℝ]
              Lp ℝ 2 (μ.restrict (Set.univ ∩ P i))) one_pos).1 hQcompact
      exact hclosure.totallyBounded.subset subset_closure
    exact hQball.subset himage
  change TotallyBounded family
  exact totallyBounded_of_distance_preserving_image family E
    (fun x _ y _ => E.isometry.dist_eq x y) hEimage


/-- Local compactness on an open neighborhood of every carrier point implies
global compactness of the completed physical value. Compactness of the actual
carrier extracts a finite subcover, and every local operator keeps the same
flat-area measure and the actual completed-value representative. -/
theorem costaCompletedPhysicalValueL2_image_closedBallTotallyBounded_of_localCompactNeighborhoods
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (hlocal : ∀ q : CostaPhysicalHoleCarrier ε,
      ∃ U : Set (CostaPhysicalHoleCarrier ε), IsOpen U ∧ q ∈ U ∧
        ∃ Q : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α →L[ℝ]
            Lp ℝ 2 ((costaPhysicalHoleFlatAreaMeasure ε).restrict (Set.univ ∩ U)),
          IsCompactOperator Q ∧
          ∀ u, (Q u : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[
              (costaPhysicalHoleFlatAreaMeasure ε).restrict (Set.univ ∩ U)]
            fun x => costaArticlePhysicalHoleCompletedValueL2
              hHM ε hε hεatlas hεnormal α u x) :
    TotallyBounded
      ((costaArticlePhysicalHoleCompletedValueL2
        hHM ε hε hεatlas hεnormal α) ''
          Metric.closedBall
            (0 : costaArticlePhysicalHoleEnergyCompletion
              hHM ε hε hεatlas hεnormal α) 1) := by
  let μ := costaPhysicalHoleFlatAreaMeasure ε
  let U : CostaPhysicalHoleCarrier ε → Set (CostaPhysicalHoleCarrier ε) :=
    fun q => Classical.choose (hlocal q)
  have hUopen (q : CostaPhysicalHoleCarrier ε) : IsOpen (U q) :=
    (Classical.choose_spec (hlocal q)).1
  have hqU (q : CostaPhysicalHoleCarrier ε) : q ∈ U q :=
    (Classical.choose_spec (hlocal q)).2.1
  have hUcover : (Set.univ : Set (CostaPhysicalHoleCarrier ε)) ⊆ ⋃ q, U q := by
    intro q _
    exact Set.mem_iUnion.mpr ⟨q, hqU q⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUopen hUcover
  have hεscale : ε < costaArticleScaleRadius hHM :=
    hεatlas.trans_le
      ((costaBoundaryAtlasRadius_le hHM).trans (costaPhysicalHoleFrontierRadius_le hHM))
  have hzero : (0 : CostaParameterTorus) ∉ costaRegularTorusDomain := by
    intro hz
    exact hz.1 rfl
  let q₀ : CostaPhysicalHoleCarrier ε :=
    ⟨0, costaPhysicalHoleDomain_contains_ends hHM ε hεscale 0 hzero⟩
  let ι := {q : CostaPhysicalHoleCarrier ε // q ∈ t}
  let P : ι → Set (CostaPhysicalHoleCarrier ε) := fun i => U i.val
  have hcover : Set.univ ⊆ ⋃ i : ι, P i := by
    intro q _
    have hqt := ht (mem_univ q)
    obtain ⟨p, hpt, hqU⟩ := mem_iUnion₂.mp hqt
    exact Set.mem_iUnion.mpr ⟨⟨p, hpt⟩, hqU⟩
  haveI : Nonempty ι := by
    have hq₀t := ht (mem_univ q₀)
    obtain ⟨p, hpt, _⟩ := mem_iUnion₂.mp hq₀t
    exact ⟨⟨p, hpt⟩⟩
  have hlocal' : ∀ i : ι,
      ∃ Q : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α →L[ℝ]
          Lp ℝ 2 ((costaPhysicalHoleFlatAreaMeasure ε).restrict
            (Set.univ ∩ P i)),
        IsCompactOperator Q ∧
        ∀ u, (Q u : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[
            (costaPhysicalHoleFlatAreaMeasure ε).restrict (Set.univ ∩ P i)]
          fun x => costaArticlePhysicalHoleCompletedValueL2
            hHM ε hε hεatlas hεnormal α u x := by
    intro i
    simpa only [P, U] using (Classical.choose_spec (hlocal i.val)).2.2
  exact costaCompletedPhysicalValueL2_image_closedBall_totallyBounded_of_finiteLocalCompactRestrictions
    hHM ε hε hεatlas hεnormal α P hcover hlocal'

/-- Every actual interior carrier point has a relative open neighborhood on
which the completed physical energy value is compact into the original
flat-area restriction. The chart is a genuine quarter-ball lift of the
torus, and the cutoff is supported inside the actual physical-hole interior. -/
theorem costa_exists_completedValue_compact_open_interiorPatch
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (q : CostaPhysicalHoleCarrier ε)
    (hq : q.val ∈ interior (costaPhysicalHoleDomain ε)) :
    ∃ U : Set (CostaPhysicalHoleCarrier ε), IsOpen U ∧ q ∈ U ∧
      ∃ Q : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α →L[ℝ]
        Lp ℝ 2 ((costaPhysicalHoleFlatAreaMeasure ε).restrict U),
        IsCompactOperator Q ∧
        ∀ u, (Q u : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[
            (costaPhysicalHoleFlatAreaMeasure ε).restrict U]
          fun x => costaArticlePhysicalHoleCompletedValueL2
            hHM ε hε hεatlas hεnormal α u x := by
  classical
  obtain ⟨c, hc⟩ := Quotient.mk_surjective q.val
  have hcproj : costaTorusProjection c = q.val := by
    simpa [costaTorusProjection] using hc
  have hcInterior : c ∈ costaPhysicalHoleInteriorLift ε := by
    change costaTorusProjection c ∈ interior (costaPhysicalHoleDomain ε)
    simpa [hcproj] using hq
  obtain ⟨δ, hδ, hδball⟩ :=
    Metric.isOpen_iff.mp (costaPhysicalHoleInteriorLift_isOpen ε) c hcInterior
  let R : ℝ := min (δ / 2) (1 / 8)
  let r : ℝ := R / 2
  have hδpos : 0 < δ := hδ
  have hRpos : 0 < R := by
    dsimp [R]
    positivity
  have hrpos : 0 < r := by
    dsimp [r]
    linarith
  have hrR : r < R := by
    dsimp [r]
    linarith
  have hRδ : R < δ := by
    dsimp [R]
    have hmin : min (δ / 2) (1 / 8) ≤ δ / 2 := min_le_left _ _
    linarith
  have hRquarter : R < (1 / 4 : ℝ) := by
    dsimp [R]
    have hmin : min (δ / 2) (1 / 8) ≤ 1 / 8 := min_le_right _ _
    linarith
  have hclosedInterior : Metric.closedBall c R ⊆ costaPhysicalHoleInteriorLift ε := by
    intro z hz
    apply hδball
    rw [Metric.mem_ball]
    have hdist : dist z c ≤ R := by
      simpa [Metric.mem_closedBall] using hz
    exact lt_of_le_of_lt hdist hRδ
  have hclosedQuarter : Metric.closedBall c R ⊆ Metric.ball c (1 / 4 : ℝ) := by
    intro z hz
    rw [Metric.mem_ball]
    have hdist : dist z c ≤ R := by
      simpa [Metric.mem_closedBall] using hz
    exact lt_of_le_of_lt hdist hRquarter
  have hclosedChart : Metric.closedBall c R ⊆
      costaPhysicalHoleLocalChartLiftDomain ε c := by
    intro z hz
    change z ∈ Metric.ball c (1 / 4 : ℝ) ∩ costaPhysicalHoleInteriorLift ε
    exact ⟨hclosedQuarter hz, hclosedInterior hz⟩
  let b : ContDiffBump c := ⟨r, R, hrpos, hrR⟩
  let ψ : ℂ → ℝ := b
  have hψ : ContDiff ℝ ∞ ψ := b.contDiff
  have hψc : HasCompactSupport ψ := b.hasCompactSupport
  have hψsupport : tsupport ψ = Metric.closedBall c R := by
    simp [ψ, b, ContDiffBump.tsupport_eq]
  have hψU : tsupport ψ ⊆ costaPhysicalHoleLocalChartLiftDomain ε c := by
    rw [hψsupport]
    exact hclosedChart
  let K : Set ℂ := Metric.ball c r
  have hKmeas : MeasurableSet K := Metric.isOpen_ball.measurableSet
  have hKchart : K ⊆ costaPhysicalHoleLocalChartLiftDomain ε c := by
    intro z hz
    have hzclosed : z ∈ Metric.closedBall c R := by
      rw [Metric.mem_closedBall]
      have hzdist : dist z c < r := by
        simpa [K, Metric.mem_ball] using hz
      exact le_of_lt (lt_trans hzdist hrR)
    exact hclosedChart hzclosed
  have hψone : ∀ z ∈ K, ψ z = 1 := by
    intro z hz
    have hzclosed : z ∈ Metric.closedBall c r := Metric.ball_subset_closedBall hz
    exact b.one_of_mem_closedBall (by simpa [b] using hzclosed)
  have hcChart : c ∈ costaPhysicalHoleLocalChartLiftDomain ε c := by
    change c ∈ Metric.ball c (1 / 4 : ℝ) ∩ costaPhysicalHoleInteriorLift ε
    exact ⟨by simp, hcInterior⟩
  obtain ⟨Q, hQcompact, hQrep⟩ :=
    costaCompleted_interiorChart_pullback_isCompactOperator_on_physicalRestriction
      hHM ε hε hεatlas hεnormal α c hcChart ψ hψ hψc hψU K hKmeas hKchart hψone
  let U : Set (CostaPhysicalHoleCarrier ε) :=
    costaPhysicalHoleInteriorChartCarrierPatch ε c K
  have hpatchEq : U = (Subtype.val : CostaPhysicalHoleCarrier ε → CostaParameterTorus) ⁻¹'
      (costaTorusProjection '' K) := by
    ext x
    change ((∃ z : costaPhysicalHoleLocalChartLiftDomain ε c,
        z.val ∈ K ∧ costaPhysicalHoleInteriorChartReading ε c z = x) ↔
      x.val ∈ costaTorusProjection '' K)
    constructor
    · rintro ⟨z, hzK, hzx⟩
      refine ⟨z.val, hzK, ?_⟩
      simpa [costaPhysicalHoleInteriorChartReading] using
        congrArg Subtype.val hzx
    · rintro ⟨z, hzK, hxz⟩
      let z' : costaPhysicalHoleLocalChartLiftDomain ε c := ⟨z, hKchart hzK⟩
      refine ⟨z', hzK, ?_⟩
      apply Subtype.ext
      simpa [z', costaPhysicalHoleInteriorChartReading] using hxz
  have hprojOpen : IsOpenMap costaTorusProjection := by
    change IsOpenMap (fun z : ℂ => (z : CostaParameterTorus))
    exact QuotientAddGroup.isOpenMap_coe
  have hUopen : IsOpen U := by
    rw [hpatchEq]
    exact (hprojOpen K Metric.isOpen_ball).preimage continuous_subtype_val
  have hqU : q ∈ U := by
    change ∃ z : costaPhysicalHoleLocalChartLiftDomain ε c,
      z.val ∈ K ∧ costaPhysicalHoleInteriorChartReading ε c z = q
    let z₀ : costaPhysicalHoleLocalChartLiftDomain ε c := ⟨c, hcChart⟩
    refine ⟨z₀, ?_, ?_⟩
    · change dist c c < r
      simpa [Metric.mem_ball] using hrpos
    · apply Subtype.ext
      simpa [z₀, costaPhysicalHoleInteriorChartReading] using hcproj
  refine ⟨U, hUopen, hqU, Q, hQcompact, ?_⟩
  simpa [U] using hQrep

/-- Each point of the actual closed carrier has a compact-value neighborhood:
interior points use the genuine quotient lift chart, while frontier points use
the Costa normal-form boundary chart and its measure-zero normal segment. -/
theorem costa_exists_completedValue_compact_openPatch_at_every_point
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (hεcoordinates : ε < (costa_exists_weighted_source_closed_boundary_coordinates_with_jacobian_bounds
      hHM).choose)
    (α : ℝ≥0) (q : CostaPhysicalHoleCarrier ε) :
    ∃ U : Set (CostaPhysicalHoleCarrier ε), IsOpen U ∧ q ∈ U ∧
      ∃ Q : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α →L[ℝ]
        Lp ℝ 2 ((costaPhysicalHoleFlatAreaMeasure ε).restrict
          (Set.univ ∩ U)),
        IsCompactOperator Q ∧
        ∀ u, (Q u : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[
            (costaPhysicalHoleFlatAreaMeasure ε).restrict (Set.univ ∩ U)]
          fun x => costaArticlePhysicalHoleCompletedValueL2
            hHM ε hε hεatlas hεnormal α u x := by
  by_cases hqInterior : q.val ∈ interior (costaPhysicalHoleDomain ε)
  · obtain ⟨U, hUopen, hqU, Q, hQcompact, hQrep⟩ :=
      costa_exists_completedValue_compact_open_interiorPatch
        hHM ε hε hεatlas hεnormal α q hqInterior
    obtain ⟨Q', hQ'compact, hQ'rep⟩ :=
      costa_compactOperator_restrict_univ_inter Q hQcompact
        (fun u x => costaArticlePhysicalHoleCompletedValueL2
          hHM ε hε hεatlas hεnormal α u x) hQrep
    exact ⟨U, hUopen, hqU, Q', hQ'compact, hQ'rep⟩
  · have hqFrontier : q.val ∈ frontier (costaPhysicalHoleDomain ε) := by
      rw [frontier, (costaPhysicalHoleDomain_isClosed ε).closure_eq]
      exact ⟨q.property, hqInterior⟩
    obtain ⟨_d, _r, U, _hUeq, hUopen, hcenter, Q, hQcompact, hQrep⟩ :=
      costa_exists_completedBoundaryValue_compact_relativeOpenBoundaryPatch
        hHM ε hε hεatlas hεnormal hεcoordinates α q.val hqFrontier
    have hcarrierEq :
        (⟨q.val, (costaPhysicalHoleDomain_isClosed ε).frontier_subset hqFrontier⟩ :
          CostaPhysicalHoleCarrier ε) = q := Subtype.ext rfl
    have hcenter' : q ∈ U := hcarrierEq ▸ hcenter
    obtain ⟨Q', hQ'compact, hQ'rep⟩ :=
      costa_compactOperator_restrict_univ_inter Q hQcompact
        (fun u x => costaArticlePhysicalHoleCompletedValueL2
          hHM ε hε hεatlas hεnormal α u x) hQrep
    exact ⟨U, hUopen, hcenter', Q', hQ'compact, hQ'rep⟩

/-- The completed physical energy-to-L² inclusion is compact for every
sufficiently small actual hole. This is assembled from local Rellich
operators on a finite open cover of the compact physical carrier, with the
original flat-area measure and the actual completed value retained throughout. -/
theorem costaArticlePhysicalHoleCompletedValueL2_isCompactOperator_of_small_hole
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (hεcoordinates : ε < (costa_exists_weighted_source_closed_boundary_coordinates_with_jacobian_bounds
      hHM).choose)
    (α : ℝ≥0) :
    IsCompactOperator (costaArticlePhysicalHoleCompletedValueL2
      hHM ε hε hεatlas hεnormal α) := by
  let V := costaArticlePhysicalHoleCompletedValueL2 hHM ε hε hεatlas hεnormal α
  have htotal := costaCompletedPhysicalValueL2_image_closedBallTotallyBounded_of_localCompactNeighborhoods
    hHM ε hε hεatlas hεnormal α
    (fun q => costa_exists_completedValue_compact_openPatch_at_every_point
      hHM ε hε hεatlas hεnormal hεcoordinates α q)
  have hcompactV : IsCompactOperator
      (V : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α →ₗ[ℝ]
        Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε)) := by
    apply (isCompactOperator_iff_isCompact_closure_image_closedBall
      (V : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α →ₗ[ℝ]
        Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε)) one_pos).2
    exact isCompact_iff_totallyBounded_isComplete.mpr
      ⟨htotal.closure, isClosed_closure.isComplete⟩
  exact hcompactV

/-- One positive article hole radius makes the actual completed energy-to-L²
map compact for every smaller hole and every source exponent. -/
theorem costa_exists_smallHole_completedValueL2_isCompactOperator
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ε < ρ → ∀ α : ℝ≥0,
      ∃ hεatlas : ε < costaBoundaryAtlasRadius hHM,
      ∃ hεnormal : ε < costaBoundaryNormalRadius hHM,
        IsCompactOperator (costaArticlePhysicalHoleCompletedValueL2
          hHM ε hε hεatlas hεnormal α) := by
  let rcoordinates :=
    (costa_exists_weighted_source_closed_boundary_coordinates_with_jacobian_bounds
      hHM).choose
  let ρ := min (costaBoundaryAtlasRadius hHM)
      (min (costaBoundaryNormalRadius hHM) rcoordinates)
  have hatlas : 0 < costaBoundaryAtlasRadius hHM := costaBoundaryAtlasRadius_pos hHM
  have hnormal : 0 < costaBoundaryNormalRadius hHM := costaBoundaryNormalRadius_pos hHM
  have hcoordinates : 0 < rcoordinates := by
    exact (costa_exists_weighted_source_closed_boundary_coordinates_with_jacobian_bounds
      hHM).choose_spec.1
  have hρ : 0 < ρ := lt_min hatlas (lt_min hnormal hcoordinates)
  refine ⟨ρ, hρ, ?_⟩
  intro ε hε hεsmall α
  have hεatlas : ε < costaBoundaryAtlasRadius hHM := by
    exact lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεrest : ε < min (costaBoundaryNormalRadius hHM) rcoordinates :=
    lt_of_lt_of_le hεsmall (min_le_right _ _)
  have hεnormal : ε < costaBoundaryNormalRadius hHM :=
    lt_of_lt_of_le hεrest (min_le_left _ _)
  have hεcoordinates : ε < rcoordinates :=
    lt_of_lt_of_le hεrest (min_le_right _ _)
  exact ⟨hεatlas, hεnormal,
    costaArticlePhysicalHoleCompletedValueL2_isCompactOperator_of_small_hole
      hHM ε hε hεatlas hεnormal hεcoordinates α⟩


/-- One positive article radius makes the actual completed mass correction
compact for every smaller positive hole and every source exponent. -/
theorem costa_exists_smallHole_completedMassCorrection_isCompactOperator
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ε < ρ → ∀ α : ℝ≥0,
      ∃ hεatlas : ε < costaBoundaryAtlasRadius hHM,
      ∃ hεnormal : ε < costaBoundaryNormalRadius hHM,
        IsCompactOperator (costaArticlePhysicalHoleCompletedMassCorrection
          hHM ε hε hεatlas hεnormal α) := by
  obtain ⟨ρ, hρ, hvalue⟩ :=
    costa_exists_smallHole_completedValueL2_isCompactOperator hHM
  refine ⟨ρ, hρ, ?_⟩
  intro ε hε hεsmall α
  obtain ⟨hεatlas, hεnormal, hV⟩ := hvalue ε hε hεsmall α
  exact ⟨hεatlas, hεnormal,
    costaArticlePhysicalHoleCompletedMassCorrection_isCompact_of_valueL2
      hHM ε hε hεatlas hεnormal α hV⟩

end SteklovLean.Costa
