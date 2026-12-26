module

public import SteklovLean.Costa.PositiveWeightLocalCompactness
public import SteklovLean.Costa.RescaledMovingHoleDiagonal

@[expose] public section

/-! A synchronized local-jet diagonal on countably many fixed Costa charts.
Each chart has its own moving-domain threshold and positive weight floor, but
the resulting convergence uses one subsequence of the original sources. -/
noncomputable section
set_option maxHeartbeats 5000000

namespace SteklovLean.Costa

open Filter Topology
open Metric
open scoped BoundedContinuousFunction NNReal

/-- The lift of the punctured parameter torus: only the Costa saddle coset is
removed. The catenoidal ends remain in this open set. -/
def costaSaddleAwayLiftDomain : Set ℂ :=
  {z | costaTorusProjection z ≠ costaTorusProjection omega}

lemma costaSaddleAwayLiftDomain_isOpen : IsOpen costaSaddleAwayLiftDomain := by
  exact isClosed_singleton.preimage isCoveringMap_costaTorusProjection.continuous |>.isOpen_compl

theorem costa_saddleAway_lift_exists_compact_ball (z : ℂ)
    (hz : z ∈ costaSaddleAwayLiftDomain) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 8 ∧
      Metric.closedBall z r ⊆ costaSaddleAwayLiftDomain := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.mp (costaSaddleAwayLiftDomain_isOpen.mem_nhds hz)
  let r := min (δ / 2) (1 / 8)
  have hr : 0 < r := by dsimp [r]; exact lt_min (half_pos hδ) (by norm_num)
  have hrle : r ≤ 1 / 8 := by dsimp [r]; exact min_le_right _ _
  have hrδ : r < δ := by
    dsimp [r]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  exact ⟨r, hr, hrle, (Metric.closedBall_subset_ball hrδ).trans hball⟩

noncomputable def costaSaddleAwayLiftChartRadius
    (z : costaSaddleAwayLiftDomain) : ℝ :=
  (costa_saddleAway_lift_exists_compact_ball z.val z.property).choose

lemma costaSaddleAwayLiftChartRadius_spec (z : costaSaddleAwayLiftDomain) :
    0 < costaSaddleAwayLiftChartRadius z ∧
    costaSaddleAwayLiftChartRadius z ≤ 1 / 8 ∧
    Metric.closedBall z.val (costaSaddleAwayLiftChartRadius z) ⊆
      costaSaddleAwayLiftDomain :=
  (costa_saddleAway_lift_exists_compact_ball z.val z.property).choose_spec

/-- Countably many actual covering-plane balls cover the whole Costa torus
away from its saddle. Their closed balls stay away from that saddle; the end
cosets are included. -/
theorem costa_exists_countable_saddle_away_ball_cover :
    ∃ center : ℕ → ℂ, ∃ radius : ℕ → ℝ,
      (∀ i, 0 < radius i ∧ radius i ≤ 1 / 8 ∧
        Metric.closedBall (center i) (radius i) ⊆ costaSaddleAwayLiftDomain) ∧
      (∀ z ∈ costaSaddleAwayLiftDomain,
        ∃ i, z ∈ Metric.ball (center i) (radius i)) := by
  classical
  let R : costaSaddleAwayLiftDomain → ℝ :=
    fun z => costaSaddleAwayLiftChartRadius z
  let f : ℂ → Set ℂ := fun z =>
    if hz : z ∈ costaSaddleAwayLiftDomain then Metric.ball z (R ⟨z, hz⟩) else ∅
  have hf : ∀ z ∈ costaSaddleAwayLiftDomain, f z ∈ 𝓝[costaSaddleAwayLiftDomain] z := by
    intro z hz
    apply mem_nhdsWithin_of_mem_nhds
    have hb : Metric.ball z (R ⟨z, hz⟩) ∈ 𝓝 z :=
      Metric.ball_mem_nhds z (costaSaddleAwayLiftChartRadius_spec ⟨z, hz⟩).1
    simpa [f, hz] using hb
  obtain ⟨centers, hcentersSubset, hcentersCountable, hcover⟩ :=
    TopologicalSpace.countable_cover_nhdsWithin (f := f)
      (s := costaSaddleAwayLiftDomain) hf
  have hzeroAway : (0 : ℂ) ∈ costaSaddleAwayLiftDomain := by
    change costaTorusProjection 0 ≠ costaTorusProjection omega
    intro he
    have hmem : (0 : ℂ) - omega ∈ squareLattice :=
      QuotientAddGroup.eq_iff_sub_mem.mp he
    have hneg : -omega ∈ squareLattice := by simpa using hmem
    exact omega_not_mem_squareLattice (by
      have := squareLattice.neg_mem hneg
      simpa using this)
  have hcentersNonempty : centers.Nonempty := by
    obtain ⟨z, hz, _⟩ := Set.mem_iUnion₂.mp (hcover hzeroAway)
    exact ⟨z, hz⟩
  obtain ⟨enumerate, henumerate⟩ :=
    hcentersCountable.exists_surjective hcentersNonempty
  let enumU : ℕ → costaSaddleAwayLiftDomain := fun i =>
    ⟨(enumerate i).val, hcentersSubset (enumerate i).property⟩
  let center : ℕ → ℂ := fun i => (enumU i).val
  let radius : ℕ → ℝ := fun i => R (enumU i)
  refine ⟨center, radius, ?_, ?_⟩
  · intro i
    have hspec := costaSaddleAwayLiftChartRadius_spec (enumU i)
    exact ⟨hspec.1, hspec.2.1, hspec.2.2⟩
  · intro z hz
    obtain ⟨a, ha, hza⟩ := Set.mem_iUnion₂.mp (hcover hz)
    obtain ⟨i, hi⟩ := henumerate ⟨a, ha⟩
    refine ⟨i, ?_⟩
    have hzball : z ∈ Metric.ball a (R ⟨a, hcentersSubset ha⟩) := by
      simpa [f, hcentersSubset ha] using hza
    simpa [center, radius, enumU, R, hi] using hzball

/-- The countable saddle-away cover carries the exact compact lower bounds
needed by local Arzelà--Ascoli. Since the hole radii tend to zero, one
chart-specific tail threshold also puts each complete closed chart ball inside
the true physical-hole interiors. -/
theorem costa_countable_saddle_away_chart_data
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℕ → ℝ)
    (hεlim : Tendsto ε atTop (𝓝 0)) :
    ∃ center : ℕ → ℂ, ∃ radius weightFloor scaleFloor : ℕ → ℝ,
    ∃ threshold : ℕ → ℕ,
      (∀ i, 0 < radius i ∧ radius i ≤ 1 / 8 ∧
        Metric.closedBall (center i) (radius i) ⊆ costaSaddleAwayLiftDomain) ∧
      (∀ z ∈ costaSaddleAwayLiftDomain,
        ∃ i, z ∈ Metric.ball (center i) (radius i)) ∧
      (∀ i, 0 < weightFloor i ∧ ∀ z : CostaActualLocalLiftBall (center i) (radius i),
        weightFloor i ≤ costaArticleSaddleWeight hHM (costaTorusProjection z.val)) ∧
      (∀ i, 0 < scaleFloor i ∧ ∀ z : CostaActualLocalLiftBall (center i) (radius i),
        scaleFloor i ≤ costaInvariantTorusSaddleScale (costaTorusProjection z.val)) ∧
      (∀ i n, threshold i ≤ n →
        ∀ z : CostaActualLocalLiftBall (center i) (radius i),
          z.val ∈ costaPhysicalHoleInteriorLift (ε n)) := by
  classical
  obtain ⟨center, radius, hchart, hcover⟩ :=
    costa_exists_countable_saddle_away_ball_cover
  let compactBall (i : ℕ) : Set ℂ := Metric.closedBall (center i) (radius i)
  have hcompact (i : ℕ) : IsCompact (compactBall i) := by
    dsimp [compactBall]
    exact isCompact_closedBall _ _
  have hnonempty (i : ℕ) : (compactBall i).Nonempty := by
    refine ⟨center i, ?_⟩
    exact Metric.mem_closedBall_self (le_of_lt (hchart i).1)
  have hweightPos (i : ℕ) (z : ℂ) (hz : z ∈ compactBall i) :
      0 < costaArticleSaddleWeight hHM (costaTorusProjection z) := by
    apply costaArticleSaddleWeight_pos
    intro heq
    have hzaway := hchart i |>.2.2 hz
    exact hzaway (by simpa [heq])
  have hscalePos (i : ℕ) (z : ℂ) (hz : z ∈ compactBall i) :
      0 < costaInvariantTorusSaddleScale (costaTorusProjection z) := by
    apply costaInvariantTorusSaddleScale_pos
    intro heq
    have hzaway := hchart i |>.2.2 hz
    exact hzaway (by simpa [heq])
  have hweightExists (i : ℕ) : ∃ c : ℝ, 0 < c ∧
      ∀ z : ℂ, z ∈ compactBall i →
        c ≤ costaArticleSaddleWeight hHM (costaTorusProjection z) := by
    obtain ⟨z, hz, hmin⟩ := (hcompact i).exists_isMinOn (hnonempty i)
      ((costaArticleSaddleWeight_continuous hHM).comp
        isCoveringMap_costaTorusProjection.continuous).continuousOn
    refine ⟨costaArticleSaddleWeight hHM (costaTorusProjection z),
      hweightPos i z hz, ?_⟩
    intro y hy
    exact hmin hy
  have hscaleExists (i : ℕ) : ∃ d : ℝ, 0 < d ∧
      ∀ z : ℂ, z ∈ compactBall i →
        d ≤ costaInvariantTorusSaddleScale (costaTorusProjection z) := by
    obtain ⟨z, hz, hmin⟩ := (hcompact i).exists_isMinOn (hnonempty i)
      (costaInvariantTorusSaddleScale_continuous.comp
        isCoveringMap_costaTorusProjection.continuous).continuousOn
    refine ⟨costaInvariantTorusSaddleScale (costaTorusProjection z),
      hscalePos i z hz, ?_⟩
    intro y hy
    exact hmin hy
  let weightFloor : ℕ → ℝ := fun i => Classical.choose (hweightExists i)
  let scaleFloor : ℕ → ℝ := fun i => Classical.choose (hscaleExists i)
  have hweightFloor (i : ℕ) : 0 < weightFloor i ∧
      ∀ z : ℂ, z ∈ compactBall i →
        weightFloor i ≤ costaArticleSaddleWeight hHM (costaTorusProjection z) :=
    Classical.choose_spec (hweightExists i)
  have hscaleFloor (i : ℕ) : 0 < scaleFloor i ∧
      ∀ z : ℂ, z ∈ compactBall i →
        scaleFloor i ≤ costaInvariantTorusSaddleScale (costaTorusProjection z) :=
    Classical.choose_spec (hscaleExists i)
  have hsmall (i : ℕ) : ∀ᶠ n in atTop, ε n < scaleFloor i :=
    hεlim.eventually (Iio_mem_nhds (hscaleFloor i).1)
  let threshold : ℕ → ℕ := fun i => (Filter.eventually_atTop.mp (hsmall i)).choose
  have hthreshold (i n : ℕ) (hin : threshold i ≤ n) : ε n < scaleFloor i :=
    (Filter.eventually_atTop.mp (hsmall i)).choose_spec n hin
  have hinside (i n : ℕ) (hin : threshold i ≤ n)
      (z : CostaActualLocalLiftBall (center i) (radius i)) :
      z.val ∈ costaPhysicalHoleInteriorLift (ε n) := by
    change costaTorusProjection z.val ∈ interior (costaPhysicalHoleDomain (ε n))
    have hscale : ε n < costaInvariantTorusSaddleScale (costaTorusProjection z.val) :=
      (hthreshold i n hin).trans_le ((hscaleFloor i).2 z.val z.property)
    have hopen : IsOpen {q : CostaParameterTorus |
        ε n < costaInvariantTorusSaddleScale q} :=
      isOpen_lt continuous_const costaInvariantTorusSaddleScale_continuous
    have hsubset : {q : CostaParameterTorus |
        ε n < costaInvariantTorusSaddleScale q} ⊆ costaPhysicalHoleDomain (ε n) := by
      intro q hq
      change ε n < costaInvariantTorusSaddleScale q at hq
      exact hq.le
    exact hopen.subset_interior_iff.mpr hsubset hscale
  refine ⟨center, radius, weightFloor, scaleFloor, threshold,
    hchart, hcover, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(hweightFloor i).1, ?_⟩
    intro z
    exact (hweightFloor i).2 z.val z.property
  · intro i
    refine ⟨(hscaleFloor i).1, ?_⟩
    intro z
    exact (hscaleFloor i).2 z.val z.property
  · exact hinside

theorem costa_actual_local_jet_tail_range_isCompact
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : 0 < (α : ℝ)) (a : ℂ) (r : ℝ) (hr : 0 < r)
    (hchart : r ≤ 1 / 8) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1) (c : ℝ) (hc : 0 < c) (N : ℕ)
    (hinside : ∀ n, N ≤ n → ∀ z : CostaActualLocalLiftBall a r,
      z.val ∈ costaPhysicalHoleInteriorLift (ε n))
    (hweight : ∀ z : CostaActualLocalLiftBall a r,
      c ≤ costaArticleSaddleWeight hHM (costaTorusProjection z.val)) :
    IsCompact (closure (Set.range fun n =>
      costaActualLocalJetMap hHM α (ε (n + N)) (hε (n + N)) (u (n + N))
        a r (hinside (n + N) (by omega)))) := by
  have hclosed : IsCompact (closedBall a r) := isCompact_closedBall _ _
  letI : CompactSpace (CostaActualLocalLiftBall a r) :=
    isCompact_iff_compactSpace.mp hclosed
  let hin : ∀ n, ∀ z : CostaActualLocalLiftBall a r,
      z.val ∈ costaPhysicalHoleInteriorLift (ε (n + N)) :=
    fun n z => hinside (n + N) (by omega) z
  let tailEps : ℕ → ℝ := fun n => ε (n + N)
  let tailU : ∀ n, CostaPhysicalHoleWeightedSource hHM (tailEps n)
      (hε (n + N)) α := fun n => u (n + N)
  have hEquicont : Equicontinuous (fun n z =>
      costaActualLocalJetField hHM α (tailEps n) (hε (n + N))
        (tailU n) a r (hin n) z) := by
    simpa [tailEps, tailU, hin] using
      costa_actual_local_jet_fields_equicontinuous hHM α hα a r hr hchart
        tailEps (fun n => hε (n + N)) tailU (fun n => hu (n + N)) c hc
        hin hweight
  let toBCF (n : ℕ) : CostaActualLocalLiftBall a r →ᵇ CostaWeightScaleJet :=
    costaActualLocalJetMap hHM α (tailEps n) (hε (n + N)) (tailU n) a r (hin n)
  let A : Set (CostaActualLocalLiftBall a r →ᵇ CostaWeightScaleJet) := Set.range toBCF
  have hAequicont : Equicontinuous ((↑) : A →
      CostaActualLocalLiftBall a r → CostaWeightScaleJet) := by
    have hBCFequicont : Equicontinuous (fun n z => toBCF n z) := by
      simpa [toBCF, costaActualLocalJetMap] using hEquicont
    let preimage : A → ℕ := fun f => Classical.choose (Set.mem_range.mp f.property)
    have hpreimage (f : A) : toBCF (preimage f) = f.val :=
      Classical.choose_spec (Set.mem_range.mp f.property)
    have hAequicont' : Equicontinuous (fun f : A => fun z =>
        toBCF (preimage f) z) := hBCFequicont.comp preimage
    have heq : (fun f : A => fun z => toBCF (preimage f) z) =
        fun f z => f.val z := by
      funext f z
      exact congrArg (fun g : CostaActualLocalLiftBall a r →ᵇ CostaWeightScaleJet => g z)
        (hpreimage f)
    rw [← heq]
    exact hAequicont'
  let W : ℝ := 3 * costaArticleScaleRadius hHM
  let C : ℝ := 1 / c
  let M : ℝ := W + 1 + C
  have hW : 0 ≤ W := by dsimp [W]; positivity [costaArticleScaleRadius_pos hHM]
  have hC : 0 ≤ C := by dsimp [C]; positivity [hc]
  have hrange : ∀ (f : CostaActualLocalLiftBall a r →ᵇ CostaWeightScaleJet)
      (z : CostaActualLocalLiftBall a r), f ∈ A →
      f z ∈ Metric.closedBall (0 : CostaWeightScaleJet) M := by
    intro f z hf
    rcases Set.mem_range.mp hf with ⟨n, rfl⟩
    have hbound := costaActualLocalJetField_norm_bound hHM α (ε (n + N))
      (hε (n + N)) (u (n + N)) a r (hin n) (hu (n + N)) c hc hweight z
    change dist (costaActualLocalJetField hHM α (ε (n + N)) (hε (n + N))
      (u (n + N)) a r (hin n) z) 0 ≤ M
    calc
      dist (costaActualLocalJetField hHM α (ε (n + N)) (hε (n + N))
          (u (n + N)) a r (hin n) z) 0 =
          ‖costaActualLocalJetField hHM α (ε (n + N)) (hε (n + N))
            (u (n + N)) a r (hin n) z‖ := by
              calc
                _ = ‖costaActualLocalJetField hHM α (ε (n + N)) (hε (n + N))
                    (u (n + N)) a r (hin n) z - 0‖ :=
                      dist_eq_norm
                        (costaActualLocalJetField hHM α (ε (n + N)) (hε (n + N))
                          (u (n + N)) a r (hin n) z)
                        (0 : CostaWeightScaleJet)
                _ = _ := congrArg norm (sub_zero
                  (costaActualLocalJetField hHM α (ε (n + N)) (hε (n + N))
                    (u (n + N)) a r (hin n) z))
      _ ≤ 3 * costaArticleScaleRadius hHM + 1 + 1 / c := hbound
      _ = M := by simp [M, W, C]
  letI : ProperSpace CostaWeightScaleJet := FiniteDimensional.proper ℝ CostaWeightScaleJet
  have hballCompact : IsCompact (Metric.closedBall (0 : CostaWeightScaleJet) M) :=
    isCompact_closedBall _ _
  exact BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : CostaWeightScaleJet) M)
    hballCompact A hrange hAequicont

/-- A single subsequence of normalized actual sources has uniformly convergent
value-gradient-Hessian jets on every chart in a countable family of fixed
lifted balls. Each ball may have its own threshold after which it lies in the
moving physical-hole interior, and its own positive lower bound for the
article weight. -/
theorem costa_actual_local_jet_countable_chart_diagonal
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : 0 < (α : ℝ)) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (r c : ℕ → ℝ) (center : ℕ → ℂ) (N : ℕ → ℕ)
    (hr : ∀ i, 0 < r i) (hchart : ∀ i, r i ≤ 1 / 8)
    (hc : ∀ i, 0 < c i)
    (hinside : ∀ i n, N i ≤ n → ∀ z : CostaActualLocalLiftBall (center i) (r i),
      z.val ∈ costaPhysicalHoleInteriorLift (ε n))
    (hweight : ∀ (i : ℕ) (z : CostaActualLocalLiftBall (center i) (r i)),
      c i ≤ costaArticleSaddleWeight hHM (costaTorusProjection z.val)) :
    ∃ F : ∀ i, ℕ → CostaActualLocalLiftBall (center i) (r i) →ᵇ CostaWeightScaleJet,
    ∃ limit : ∀ i, CostaActualLocalLiftBall (center i) (r i) →ᵇ CostaWeightScaleJet,
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ i n (hn : N i ≤ n), F i n = costaActualLocalJetMap hHM α
        (ε n) (hε n) (u n) (center i) (r i) (hinside i n hn)) ∧
      (∀ i, Tendsto (fun n => F i (φ n)) atTop (𝓝 (limit i))) := by
  classical
  let β : ℕ → Type := fun i =>
    CostaActualLocalLiftBall (center i) (r i) →ᵇ CostaWeightScaleJet
  let actual : ∀ i n, N i ≤ n → β i := fun i n hn => by
    have hclosed : IsCompact (closedBall (center i) (r i)) :=
      isCompact_closedBall _ _
    letI : CompactSpace (CostaActualLocalLiftBall (center i) (r i)) :=
      isCompact_iff_compactSpace.mp hclosed
    exact costaActualLocalJetMap hHM α (ε n) (hε n) (u n) (center i) (r i)
      (hinside i n hn)
  let F : ∀ i, ℕ → β i := fun i n =>
    if hn : N i ≤ n then actual i n hn else 0
  let tail : ∀ i, ℕ → β i := fun i n => actual i (n + N i) (by omega)
  let K : ∀ i, Set (β i) := fun i =>
    closure (Set.range (tail i)) ∪ {0}
  have hK : ∀ i, IsCompact (K i) := by
    intro i
    have htail := costa_actual_local_jet_tail_range_isCompact hHM α hα
      (center i) (r i) (hr i) (hchart i) ε hε u hu (c i) (hc i) (N i)
      (fun n hn z => hinside i n hn z) (hweight i)
    simpa [K, tail, actual] using htail.union isCompact_singleton
  have hFmem : ∀ i n, F i n ∈ K i := by
    intro i n
    by_cases hn : N i ≤ n
    · have heq : actual i n hn = tail i (n - N i) := by
        simpa [tail, Nat.sub_add_cancel hn]
      change (if h : N i ≤ n then actual i n h else 0) ∈
        closure (Set.range (tail i)) ∪ {0}
      rw [dif_pos hn, heq]
      exact Or.inl (subset_closure ⟨n - N i, rfl⟩)
    · change (if h : N i ≤ n then actual i n h else 0) ∈
        closure (Set.range (tail i)) ∪ {0}
      rw [dif_neg hn]
      exact Set.mem_union_right _ (Set.mem_singleton _)
  have hfirst (i : ℕ) : FirstCountableTopology (β i) := by
    dsimp [β]
    infer_instance
  letI : ∀ i, FirstCountableTopology (β i) := hfirst
  let X : ℕ → ∀ i, β i := fun n i => F i n
  obtain ⟨limit, φ, hφ, hcoordinate⟩ :=
    exists_subseq_tendsto_pi_of_eventually_mem K hK X
      (fun i => Filter.Eventually.of_forall (fun n => hFmem i n))
  refine ⟨F, limit, φ, hφ, ?_, ?_⟩
  · intro i n hn
    change (if h : N i ≤ n then actual i n h else 0) = _
    rw [dif_pos hn]
  · intro i
    simpa [X] using hcoordinate i

/-- The synchronized limits above retain their first and second derivative
identities on every chart. This follows by applying the existing single-chart
uniform-limit theorem to a tail of the synchronized subsequence and using
uniqueness of uniform limits to identify its local limit with the countable
diagonal limit. -/
theorem costa_actual_local_jet_countable_chart_diagonal_has_derivatives
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : 0 < (α : ℝ)) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (r c : ℕ → ℝ) (center : ℕ → ℂ) (N : ℕ → ℕ)
    (hr : ∀ i, 0 < r i) (hchart : ∀ i, r i ≤ 1 / 8)
    (hc : ∀ i, 0 < c i)
    (hinside : ∀ i n, N i ≤ n → ∀ z : CostaActualLocalLiftBall (center i) (r i),
      z.val ∈ costaPhysicalHoleInteriorLift (ε n))
    (hweight : ∀ (i : ℕ) (z : CostaActualLocalLiftBall (center i) (r i)),
      c i ≤ costaArticleSaddleWeight hHM (costaTorusProjection z.val)) :
    ∃ F : ∀ i, ℕ → CostaActualLocalLiftBall (center i) (r i) →ᵇ CostaWeightScaleJet,
    ∃ limit : ∀ i, CostaActualLocalLiftBall (center i) (r i) →ᵇ CostaWeightScaleJet,
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ i n (hn : N i ≤ n), F i n = costaActualLocalJetMap hHM α
        (ε n) (hε n) (u n) (center i) (r i) (hinside i n hn)) ∧
      (∀ i, Tendsto (fun n => F i (φ n)) atTop (𝓝 (limit i))) ∧
      (∀ i x, x ∈ Metric.ball (center i) (r i) →
        HasFDerivAt (costaActualLocalJetLimitValue (center i) (r i) (limit i))
          (costaActualLocalJetLimitGradient (center i) (r i) (limit i) x) x) ∧
      (∀ i x, x ∈ Metric.ball (center i) (r i) →
        HasFDerivAt (costaActualLocalJetLimitGradient (center i) (r i) (limit i))
          (costaActualLocalJetLimitHessian (center i) (r i) (limit i) x) x) := by
  obtain ⟨F, limit, φ, hφ, hactual, hlim⟩ :=
    costa_actual_local_jet_countable_chart_diagonal hHM α hα ε hε u hu
      r c center N hr hchart hc hinside hweight
  have hderivatives (i : ℕ) :
      (∀ x, x ∈ Metric.ball (center i) (r i) →
        HasFDerivAt (costaActualLocalJetLimitValue (center i) (r i) (limit i))
          (costaActualLocalJetLimitGradient (center i) (r i) (limit i) x) x) ∧
      (∀ x, x ∈ Metric.ball (center i) (r i) →
        HasFDerivAt (costaActualLocalJetLimitGradient (center i) (r i) (limit i))
          (costaActualLocalJetLimitHessian (center i) (r i) (limit i) x) x) := by
    have hthreshold : ∀ᶠ m in atTop, N i ≤ φ m :=
      hφ.tendsto_atTop.eventually (eventually_ge_atTop (N i))
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hthreshold
    let shift : ℕ → ℕ := fun n => n + M
    have hshift : Tendsto shift atTop atTop := by
      apply (strictMono_nat_of_lt_succ ?_).tendsto_atTop
      intro n
      dsimp [shift]
      omega
    have hphiShift : Tendsto (fun n => φ (shift n)) atTop atTop :=
      hφ.tendsto_atTop.comp hshift
    let ε' : ℕ → ℝ := fun n => ε (φ (shift n))
    have hε' : ∀ n, 0 < ε' n := fun n => hε (φ (shift n))
    let u' : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε' n) (hε' n) α :=
      fun n => u (φ (shift n))
    have hu' : ∀ n, ‖u' n‖ ≤ 1 := fun n => hu (φ (shift n))
    have hinside' : ∀ n, ∀ z : CostaActualLocalLiftBall (center i) (r i),
        z.val ∈ costaPhysicalHoleInteriorLift (ε' n) := by
      intro n z
      exact hinside i (φ (shift n)) (hM (shift n) (by dsimp [shift]; omega)) z
    obtain ⟨localLimit, ψ, hψ, hlocalLim, hfirst, hsecond⟩ :=
      costa_actual_local_jet_limit_has_derivatives hHM α hα (center i) (r i)
        (hr i) (hchart i) ε' hε' u' hu' (c i) (hc i) hinside' (hweight i)
    have hglobal : Tendsto (fun n => F i (φ (shift n))) atTop (𝓝 (limit i)) := by
      simpa [shift, Function.comp_def] using (hlim i).comp hshift
    have hglobalψ : Tendsto (fun n => F i (φ (shift (ψ n)))) atTop
        (𝓝 (limit i)) := hglobal.comp hψ.tendsto_atTop
    have hmap (n : ℕ) :
        costaActualLocalJetMap hHM α (ε' (ψ n)) (hε' (ψ n)) (u' (ψ n))
          (center i) (r i) (hinside' (ψ n)) = F i (φ (shift (ψ n))) := by
      have hlarge : N i ≤ φ (shift (ψ n)) :=
        hM (shift (ψ n)) (by dsimp [shift]; omega)
      have hread := hactual i (φ (shift (ψ n))) hlarge
      dsimp [ε', u', shift, hinside'] at *
      exact hread.symm
    have hlocalLim' : Tendsto
        (fun n => F i (φ (shift (ψ n)))) atTop (𝓝 localLimit) := by
      apply hlocalLim.congr'
      exact Filter.Eventually.of_forall hmap
    have hEq : localLimit = limit i := by
      apply BoundedContinuousFunction.ext
      intro z
      have hleft := (continuous_eval_const z).continuousAt.tendsto.comp hlocalLim'
      have hright := (continuous_eval_const z).continuousAt.tendsto.comp hglobalψ
      exact tendsto_nhds_unique hleft hright
    constructor
    · intro x hx
      simpa [hEq] using hfirst x hx
    · intro x hx
      simpa [hEq] using hsecond x hx
  refine ⟨F, limit, φ, hφ, hactual, hlim, ?_, ?_⟩
  · intro i x hx
    exact (hderivatives i).1 x hx
  · intro i x hx
    exact (hderivatives i).2 x hx

/-- For an actual normalized sequence of Costa weighted sources with shrinking
physical holes, the regular part of the covering torus admits a countable
family of genuine fixed charts and one subsequence converges in the full
value-gradient-Hessian jet on every chart. The chart thresholds, positive
article-weight floors, and inclusion in the actual physical-hole interiors
are derived from the Costa saddle geometry rather than supplied as chart data.
This is the regular-region compactness step only; it makes no claim about
patching through the saddle or producing the global Jacobi field. -/
theorem costa_actual_saddle_away_countable_C2_diagonal
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : 0 < (α : ℝ)) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1) :
    ∃ center : ℕ → ℂ, ∃ radius weightFloor scaleFloor : ℕ → ℝ,
    ∃ threshold : ℕ → ℕ,
      (∀ i, 0 < radius i ∧ radius i ≤ 1 / 8 ∧
        Metric.closedBall (center i) (radius i) ⊆ costaSaddleAwayLiftDomain) ∧
      (∀ z ∈ costaSaddleAwayLiftDomain,
        ∃ i, z ∈ Metric.ball (center i) (radius i)) ∧
      (∀ i, 0 < weightFloor i ∧ ∀ z : CostaActualLocalLiftBall (center i) (radius i),
        weightFloor i ≤ costaArticleSaddleWeight hHM (costaTorusProjection z.val)) ∧
      (∀ i, 0 < scaleFloor i ∧ ∀ z : CostaActualLocalLiftBall (center i) (radius i),
        scaleFloor i ≤ costaInvariantTorusSaddleScale (costaTorusProjection z.val)) ∧
      ∃ inside : ∀ i n, threshold i ≤ n →
        ∀ z : CostaActualLocalLiftBall (center i) (radius i),
          z.val ∈ costaPhysicalHoleInteriorLift (ε n),
      ∃ F : ∀ i, ℕ → CostaActualLocalLiftBall (center i) (radius i) →ᵇ CostaWeightScaleJet,
      ∃ limit : ∀ i, CostaActualLocalLiftBall (center i) (radius i) →ᵇ CostaWeightScaleJet,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ i n (hn : threshold i ≤ n), F i n = costaActualLocalJetMap hHM α
          (ε n) (hε n) (u n) (center i) (radius i)
          (inside i n hn)) ∧
        (∀ i, Tendsto (fun n => F i (φ n)) atTop (𝓝 (limit i))) ∧
        (∀ i x, x ∈ Metric.ball (center i) (radius i) →
          HasFDerivAt (costaActualLocalJetLimitValue (center i) (radius i) (limit i))
            (costaActualLocalJetLimitGradient (center i) (radius i) (limit i) x) x) ∧
        (∀ i x, x ∈ Metric.ball (center i) (radius i) →
          HasFDerivAt (costaActualLocalJetLimitGradient (center i) (radius i) (limit i))
            (costaActualLocalJetLimitHessian (center i) (radius i) (limit i) x) x) := by
  obtain ⟨center, radius, weightFloor, scaleFloor, threshold,
    hchart, hcover, hweight, hscale, hinside⟩ :=
      costa_countable_saddle_away_chart_data hHM ε hεlim
  have hr (i : ℕ) : 0 < radius i := (hchart i).1
  have hsmall (i : ℕ) : radius i ≤ 1 / 8 := (hchart i).2.1
  have hc (i : ℕ) : 0 < weightFloor i := (hweight i).1
  have hweight' (i : ℕ) (z : CostaActualLocalLiftBall (center i) (radius i)) :
      weightFloor i ≤ costaArticleSaddleWeight hHM (costaTorusProjection z.val) :=
    (hweight i).2 z
  obtain ⟨F, limit, φ, hφ, hactual, hlim, hfirst, hsecond⟩ :=
    costa_actual_local_jet_countable_chart_diagonal_has_derivatives hHM α hα ε hε u hu
      radius weightFloor center threshold hr hsmall hc hinside hweight'
  refine ⟨center, radius, weightFloor, scaleFloor, threshold,
    hchart, hcover, hweight, hscale, hinside, F, limit, φ, hφ, ?_, hlim, hfirst, hsecond⟩
  intro i n hn
  exact hactual i n hn

/-- Limits on overlapping charts agree because every chart reads the same
actual Costa source jet at the same covering-plane point. The agreement is
proved along the common diagonal subsequence, after both chart thresholds have
passed; it does not assume a preselected global limit field. -/
theorem costa_actual_local_jet_countable_chart_limits_agree
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (center : ℕ → ℂ) (radius : ℕ → ℝ) (threshold : ℕ → ℕ)
    (inside : ∀ i n, threshold i ≤ n →
      ∀ z : CostaActualLocalLiftBall (center i) (radius i),
        z.val ∈ costaPhysicalHoleInteriorLift (ε n))
    (F : ∀ i, ℕ → CostaActualLocalLiftBall (center i) (radius i) →ᵇ CostaWeightScaleJet)
    (limit : ∀ i, CostaActualLocalLiftBall (center i) (radius i) →ᵇ CostaWeightScaleJet)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hactual : ∀ i n (hn : threshold i ≤ n), F i n = costaActualLocalJetMap hHM α
      (ε n) (hε n) (u n) (center i) (radius i) (inside i n hn))
    (hlim : ∀ i, Tendsto (fun n => F i (φ n)) atTop (𝓝 (limit i)))
    (i j : ℕ) (z : ℂ)
    (hzi : z ∈ Metric.ball (center i) (radius i))
    (hzj : z ∈ Metric.ball (center j) (radius j)) :
    limit i ⟨z, Metric.ball_subset_closedBall hzi⟩ =
      limit j ⟨z, Metric.ball_subset_closedBall hzj⟩ := by
  let zi : CostaActualLocalLiftBall (center i) (radius i) :=
    ⟨z, Metric.ball_subset_closedBall hzi⟩
  let zj : CostaActualLocalLiftBall (center j) (radius j) :=
    ⟨z, Metric.ball_subset_closedBall hzj⟩
  have htaili : ∀ᶠ n in atTop, threshold i ≤ φ n :=
    hφ.tendsto_atTop.eventually (eventually_ge_atTop (threshold i))
  have htailj : ∀ᶠ n in atTop, threshold j ≤ φ n :=
    hφ.tendsto_atTop.eventually (eventually_ge_atTop (threshold j))
  let fi : ℕ → CostaWeightScaleJet := fun n => F i (φ n) zi
  let fj : ℕ → CostaWeightScaleJet := fun n => F j (φ n) zj
  have hmapEq (n : ℕ) (hni : threshold i ≤ φ n) (hnj : threshold j ≤ φ n) :
      costaActualLocalJetMap hHM α (ε (φ n)) (hε (φ n)) (u (φ n))
          (center i) (radius i) (inside i (φ n) hni) zi =
        costaActualLocalJetMap hHM α (ε (φ n)) (hε (φ n)) (u (φ n))
          (center j) (radius j) (inside j (φ n) hnj) zj := by
    have hphysical :
        (⟨z, inside i (φ n) hni zi⟩ : costaPhysicalHoleInteriorLift (ε (φ n))) =
          ⟨z, inside j (φ n) hnj zj⟩ := Subtype.ext rfl
    have hreading := congrArg (costaPhysicalHoleInteriorReading (ε (φ n))) hphysical
    change costaActualLocalJetField hHM α (ε (φ n)) (hε (φ n)) (u (φ n))
        (center i) (radius i) (inside i (φ n) hni) zi =
      costaActualLocalJetField hHM α (ε (φ n)) (hε (φ n)) (u (φ n))
        (center j) (radius j) (inside j (φ n) hnj) zj
    simp only [costaActualLocalJetField]
    rw [hreading]
  have hsame : fi =ᶠ[atTop] fj := by
    filter_upwards [htaili, htailj] with n hni hnj
    dsimp [fi, fj]
    rw [hactual i (φ n) hni, hactual j (φ n) hnj]
    exact hmapEq n hni hnj
  have hfi : Tendsto fi atTop (𝓝 (limit i zi)) := by
    simpa [fi, Function.comp_def] using
      ((continuous_eval_const zi).continuousAt.tendsto.comp (hlim i))
  have hfj : Tendsto fj atTop (𝓝 (limit j zj)) := by
    simpa [fj, Function.comp_def] using
      ((continuous_eval_const zj).continuousAt.tendsto.comp (hlim j))
  exact tendsto_nhds_unique (hfi.congr' hsame) hfj

/-- Packaged output of the actual regular-locus diagonal. This structure is
constructed by `costa_exists_actual_saddle_away_diagonal_data`; none of its
geometric, compactness, or convergence fields are hypotheses of that theorem. -/
structure CostaActualSaddleAwayDiagonalData
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α) where
  center : ℕ → ℂ
  radius : ℕ → ℝ
  threshold : ℕ → ℕ
  chartSpec : ∀ i, 0 < radius i ∧ radius i ≤ 1 / 8 ∧
    Metric.closedBall (center i) (radius i) ⊆ costaSaddleAwayLiftDomain
  cover : ∀ z ∈ costaSaddleAwayLiftDomain,
    ∃ i, z ∈ Metric.ball (center i) (radius i)
  weightFloor : ℕ → ℝ
  weightSpec : ∀ i, 0 < weightFloor i ∧
    ∀ z : CostaActualLocalLiftBall (center i) (radius i),
      weightFloor i ≤ costaArticleSaddleWeight hHM (costaTorusProjection z.val)
  scaleFloor : ℕ → ℝ
  scaleSpec : ∀ i, 0 < scaleFloor i ∧
    ∀ z : CostaActualLocalLiftBall (center i) (radius i),
      scaleFloor i ≤ costaInvariantTorusSaddleScale (costaTorusProjection z.val)
  inside : ∀ i n, threshold i ≤ n →
    ∀ z : CostaActualLocalLiftBall (center i) (radius i),
      z.val ∈ costaPhysicalHoleInteriorLift (ε n)
  fields : ∀ i, ℕ → CostaActualLocalLiftBall (center i) (radius i) →ᵇ CostaWeightScaleJet
  limit : ∀ i, CostaActualLocalLiftBall (center i) (radius i) →ᵇ CostaWeightScaleJet
  subsequence : ℕ → ℕ
  subsequence_strictMono : StrictMono subsequence
  fields_actual : ∀ i n (hn : threshold i ≤ n), fields i n =
    costaActualLocalJetMap hHM α (ε n) (hε n) (u n) (center i) (radius i)
      (inside i n hn)
  fields_tendsto : ∀ i,
    Tendsto (fun n => fields i (subsequence n)) atTop (𝓝 (limit i))
  value_hasFDerivAt_gradient : ∀ i x,
    x ∈ Metric.ball (center i) (radius i) →
      HasFDerivAt (costaActualLocalJetLimitValue (center i) (radius i) (limit i))
        (costaActualLocalJetLimitGradient (center i) (radius i) (limit i) x) x
  gradient_hasFDerivAt_hessian : ∀ i x,
    x ∈ Metric.ball (center i) (radius i) →
      HasFDerivAt (costaActualLocalJetLimitGradient (center i) (radius i) (limit i))
        (costaActualLocalJetLimitHessian (center i) (radius i) (limit i) x) x

/-- Every actual normalized source sequence with shrinking physical holes
produces packaged, derivative-compatible jet limits on a countable cover of
the entire regular locus. -/
theorem costa_exists_actual_saddle_away_diagonal_data
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : 0 < (α : ℝ)) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1) :
    Nonempty (CostaActualSaddleAwayDiagonalData hHM α ε hε u) := by
  obtain ⟨center, radius, weightFloor, scaleFloor, threshold,
    hchart, hcover, hweight, hscale, inside, fields, limit, subsequence,
    hsubsequence, hactual, htendsto, hfirst, hsecond⟩ :=
      costa_actual_saddle_away_countable_C2_diagonal hHM α hα ε hε hεlim u hu
  exact ⟨{
    center := center
    radius := radius
    threshold := threshold
    chartSpec := hchart
    cover := hcover
    weightFloor := weightFloor
    weightSpec := hweight
    scaleFloor := scaleFloor
    scaleSpec := hscale
    inside := inside
    fields := fields
    limit := limit
    subsequence := subsequence
    subsequence_strictMono := hsubsequence
    fields_actual := hactual
    fields_tendsto := htendsto
    value_hasFDerivAt_gradient := hfirst
    gradient_hasFDerivAt_hessian := hsecond
  }⟩

noncomputable def costa_actual_saddle_away_diagonal_data
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : 0 < (α : ℝ)) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1) :
    CostaActualSaddleAwayDiagonalData hHM α ε hε u :=
  Classical.choice (costa_exists_actual_saddle_away_diagonal_data
    hHM α hα ε hε hεlim u hu)

noncomputable def costaActualSaddleAwayChartIndex
    {hHM : HoffmanMeeks1985CostaEmbeddedness} {α : ℝ≥0}
    {ε : ℕ → ℝ} {hε : ∀ n, 0 < ε n}
    {u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α}
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (z : costaSaddleAwayLiftDomain) : ℕ :=
  Classical.choose (D.cover z.val z.property)

lemma costaActualSaddleAwayChartIndex_spec
    {hHM : HoffmanMeeks1985CostaEmbeddedness} {α : ℝ≥0}
    {ε : ℕ → ℝ} {hε : ∀ n, 0 < ε n}
    {u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α}
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (z : costaSaddleAwayLiftDomain) :
    z.val ∈ Metric.ball (D.center (costaActualSaddleAwayChartIndex D z))
      (D.radius (costaActualSaddleAwayChartIndex D z)) :=
  Classical.choose_spec (D.cover z.val z.property)

/-- The compatible local limits define one value-gradient-Hessian jet on the
punctured covering plane. Outside the regular locus the auxiliary function is
set to zero; smoothness is asserted only at points of the regular locus. -/
noncomputable def costaActualSaddleAwayLimitJet
    {hHM : HoffmanMeeks1985CostaEmbeddedness} {α : ℝ≥0}
    {ε : ℕ → ℝ} {hε : ∀ n, 0 < ε n}
    {u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α}
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u) (z : ℂ) :
    CostaWeightScaleJet := by
  classical
  exact if hz : z ∈ costaSaddleAwayLiftDomain then
    let q : costaSaddleAwayLiftDomain := ⟨z, hz⟩
    let i := costaActualSaddleAwayChartIndex D q
    D.limit i ⟨z, Metric.ball_subset_closedBall (costaActualSaddleAwayChartIndex_spec D q)⟩
  else 0

noncomputable def costaActualSaddleAwayLimitValue
    {hHM : HoffmanMeeks1985CostaEmbeddedness} {α : ℝ≥0}
    {ε : ℕ → ℝ} {hε : ∀ n, 0 < ε n}
    {u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α}
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u) (z : ℂ) : ℝ :=
  (costaActualSaddleAwayLimitJet D z).1

noncomputable def costaActualSaddleAwayLimitGradient
    {hHM : HoffmanMeeks1985CostaEmbeddedness} {α : ℝ≥0}
    {ε : ℕ → ℝ} {hε : ∀ n, 0 < ε n}
    {u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α}
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u) (z : ℂ) :
    CostaRescaledGradientCLM := (costaActualSaddleAwayLimitJet D z).2.1

noncomputable def costaActualSaddleAwayLimitHessian
    {hHM : HoffmanMeeks1985CostaEmbeddedness} {α : ℝ≥0}
    {ε : ℕ → ℝ} {hε : ∀ n, 0 < ε n}
    {u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α}
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u) (z : ℂ) :
    CostaRescaledHessianCLM := (costaActualSaddleAwayLimitJet D z).2.2

theorem costaActualSaddleAwayLimitJet_eq_chart
    {hHM : HoffmanMeeks1985CostaEmbeddedness} {α : ℝ≥0}
    {ε : ℕ → ℝ} {hε : ∀ n, 0 < ε n}
    {u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α}
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (i : ℕ) (z : ℂ) (hz : z ∈ Metric.ball (D.center i) (D.radius i)) :
    costaActualSaddleAwayLimitJet D z =
      D.limit i ⟨z, Metric.ball_subset_closedBall hz⟩ := by
  have hregular : z ∈ costaSaddleAwayLiftDomain :=
    (D.chartSpec i).2.2 (Metric.ball_subset_closedBall hz)
  let q : costaSaddleAwayLiftDomain := ⟨z, hregular⟩
  let j := costaActualSaddleAwayChartIndex D q
  have hj : z ∈ Metric.ball (D.center j) (D.radius j) := by
    simpa [j] using costaActualSaddleAwayChartIndex_spec D q
  have hcompatible := costa_actual_local_jet_countable_chart_limits_agree
    hHM α ε hε u D.center D.radius D.threshold D.inside D.fields D.limit
    D.subsequence D.subsequence_strictMono D.fields_actual D.fields_tendsto
    i j z hz hj
  have hcompatible' : D.limit j ⟨z, Metric.ball_subset_closedBall hj⟩ =
      D.limit i ⟨z, Metric.ball_subset_closedBall hz⟩ := hcompatible.symm
  simpa [costaActualSaddleAwayLimitJet, hregular, q, j] using hcompatible'

/-- The global covering-plane jet is genuinely twice differentiable throughout
the regular locus. The proof uses local equality with a chart limit on an open
neighborhood, so no regularity is asserted at the removed saddle class. -/
theorem costaActualSaddleAwayLimitJet_has_derivatives
    {hHM : HoffmanMeeks1985CostaEmbeddedness} {α : ℝ≥0}
    {ε : ℕ → ℝ} {hε : ∀ n, 0 < ε n}
    {u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α}
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (z : ℂ) (hz : z ∈ costaSaddleAwayLiftDomain) :
    HasFDerivAt (costaActualSaddleAwayLimitValue D)
      (costaActualSaddleAwayLimitGradient D z) z ∧
    HasFDerivAt (costaActualSaddleAwayLimitGradient D)
      (costaActualSaddleAwayLimitHessian D z) z := by
  obtain ⟨i, hi⟩ := D.cover z hz
  have hvalueEq :
      costaActualSaddleAwayLimitValue D =ᶠ[𝓝 z]
        (costaActualLocalJetLimitValue (D.center i) (D.radius i) (D.limit i)) := by
    filter_upwards [isOpen_ball.mem_nhds hi] with y hy
    have hjet := costaActualSaddleAwayLimitJet_eq_chart D i y hy
    simpa [costaActualSaddleAwayLimitValue, costaActualLocalJetLimitValue, hy] using
      congrArg Prod.fst hjet
  have hjetAt := costaActualSaddleAwayLimitJet_eq_chart D i z hi
  have hgradientAt : costaActualSaddleAwayLimitGradient D z =
      costaActualLocalJetLimitGradient (D.center i) (D.radius i) (D.limit i) z := by
    simpa [costaActualSaddleAwayLimitGradient,
      costaActualLocalJetLimitGradient, hi] using
        congrArg (fun j : CostaWeightScaleJet => j.2.1) hjetAt
  have hhessianAt : costaActualSaddleAwayLimitHessian D z =
      costaActualLocalJetLimitHessian (D.center i) (D.radius i) (D.limit i) z := by
    simpa [costaActualSaddleAwayLimitHessian,
      costaActualLocalJetLimitHessian, hi] using
        congrArg (fun j : CostaWeightScaleJet => j.2.2) hjetAt
  have hvalueDerivative := D.value_hasFDerivAt_gradient i z hi
  have hglobalValueDerivative : HasFDerivAt (costaActualSaddleAwayLimitValue D)
      (costaActualSaddleAwayLimitGradient D z) z := by
    rw [hgradientAt]
    exact hvalueDerivative.congr_of_eventuallyEq hvalueEq
  have hgradientEq :
      costaActualSaddleAwayLimitGradient D =ᶠ[𝓝 z]
        (costaActualLocalJetLimitGradient (D.center i) (D.radius i) (D.limit i)) := by
    filter_upwards [isOpen_ball.mem_nhds hi] with y hy
    have hjet := costaActualSaddleAwayLimitJet_eq_chart D i y hy
    simpa [costaActualSaddleAwayLimitGradient, costaActualLocalJetLimitGradient, hy] using
      congrArg (fun j : CostaWeightScaleJet => j.2.1) hjet
  have hgradientDerivative := D.gradient_hasFDerivAt_hessian i z hi
  have hglobalGradientDerivative : HasFDerivAt (costaActualSaddleAwayLimitGradient D)
      (costaActualSaddleAwayLimitHessian D z) z := by
    rw [hhessianAt]
    exact hgradientDerivative.congr_of_eventuallyEq hgradientEq
  exact ⟨hglobalValueDerivative, hglobalGradientDerivative⟩

end SteklovLean.Costa
