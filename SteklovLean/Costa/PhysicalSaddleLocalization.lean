module

public import SteklovLean.Costa.EmbeddingInterfaces
public import SteklovLean.Costa.InvariantTorusSaddleScale
public import SteklovLean.Costa.LocalWeightedHolderComparison

@[expose] public section

/-! Global small-sublevel localization at the actual Costa saddle. The physical localization
has the embeddedness of the Costa surface as a premise; it is proved in `InputFree.EmbeddingFree` (`costaEmbeddedness`). -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set
open scoped Topology

lemma compact_unique_zero_sublevel_localization
    {X : Type*} [MetricSpace X] [CompactSpace X] (f : C(X, ℝ)) (x₀ : X)
    (hpos : ∀ x, x ≠ x₀ → 0 < f x) {S : Set X} (hS : S ∈ 𝓝 x₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, f x ≤ δ → x ∈ S := by
  obtain ⟨N, hNS, hN, hxN⟩ := _root_.mem_nhds_iff.mp hS
  let : CompactSpace ↥(Nᶜ) := isCompact_iff_compactSpace.mp hN.isClosed_compl.isCompact
  let g : C(↥(Nᶜ), ℝ) := ⟨fun x => f x.val, f.continuous.comp continuous_subtype_val⟩
  obtain ⟨c, hc, hcg⟩ := localWeighted_positive_lower_bound g (fun x =>
    hpos x.val (by intro he; exact x.property (he ▸ hxN)))
  refine ⟨c / 2, by positivity, fun x hx => hNS ?_⟩
  by_contra hn
  have := hcg ⟨x, hn⟩
  change c ≤ f x at this
  linarith

lemma costa_physical_sublevel_localization
    (hHM : HoffmanMeeks1985CostaEmbeddedness) {S : Set CostaParameterTorus}
    (hS : S ∈ 𝓝 (costaTorusProjection omega)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : costaRegularTorusOpen,
      ‖costaEuclideanTorusMap q‖ ≤ δ → q.val ∈ S := by
  have hs : (Subtype.val ⁻¹' S : Set costaRegularTorusOpen) ∈ 𝓝 costaSaddleParameter :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hS
  rw [(costa_isEmbedding_of_HoffmanMeeks1985 hHM).isInducing.nhds_eq_comap,
    costaSaddleParameter_position] at hs
  obtain ⟨V, hV, hVS⟩ := Filter.mem_comap.mp hs
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r / 2, by positivity, fun q hq => hVS (hrV ?_)⟩
  change dist (costaEuclideanTorusMap q) 0 < r
  rw [dist_zero_right]
  linarith

/-- A single threshold identifies both small sublevels, globally on their
respective carriers. In particular the first implication is not just a germ. -/
lemma costa_saddle_two_sided_sublevel_identification
    (hHM : HoffmanMeeks1985CostaEmbeddedness) {N : Set CostaParameterTorus}
    (hN : N ∈ 𝓝 (costaTorusProjection omega)) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ q : costaRegularTorusOpen, ‖costaEuclideanTorusMap q‖ ≤ δ →
        q.val ∈ N ∧ costaInvariantTorusSaddleScale q.val = ‖costaEuclideanTorusMap q‖) ∧
      (∀ q : CostaParameterTorus, costaInvariantTorusSaddleScale q ≤ δ →
        q ∈ N ∧ q ∈ costaRegularTorusDomain ∧
          costaInvariantTorusSaddleScale q = costaTorusPositionNorm q) := by
  let S := N ∩ costaRegularTorusDomain ∩
    {q | costaInvariantTorusSaddleScale q = costaTorusPositionNorm q}
  have hreg : costaRegularTorusDomain ∈ 𝓝 (costaTorusProjection omega) :=
    isOpen_costaRegularTorusDomain.mem_nhds costaSaddleParameter.property
  have hS : S ∈ 𝓝 (costaTorusProjection omega) :=
    inter_mem (inter_mem hN hreg) costaInvariantTorusSaddleScale_eq_position_germ
  obtain ⟨a, ha, hpa⟩ := costa_physical_sublevel_localization hHM hS
  obtain ⟨b, hb, hwb⟩ := compact_unique_zero_sublevel_localization
    costaInvariantTorusSaddleScaleCMap (costaTorusProjection omega)
    costaInvariantTorusSaddleScale_pos hS
  refine ⟨min a b, lt_min ha hb, ?_, ?_⟩
  · intro q hq
    have hs := hpa q (hq.trans (min_le_left _ _))
    exact ⟨hs.1.1, hs.2⟩
  · intro q hq
    have hs := hwb q (hq.trans (min_le_right _ _))
    exact ⟨hs.1.1, hs.1.2, hs.2⟩

/-- The cutoff parameter may be reduced so both physical and weight sublevels
through six times the new radius lie in any prescribed saddle neighborhood. -/
lemma costa_exists_globally_admissible_saddle_radius
    (hHM : HoffmanMeeks1985CostaEmbeddedness) {N : Set CostaParameterTorus}
    (hN : N ∈ 𝓝 (costaTorusProjection omega)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ costaSaddleScaleRho ∧
      (∀ q : costaRegularTorusOpen, ‖costaEuclideanTorusMap q‖ ≤ 6 * ρ →
        q.val ∈ N ∧ costaInvariantTorusSaddleScale q.val = ‖costaEuclideanTorusMap q‖) ∧
      (∀ q : CostaParameterTorus, costaInvariantTorusSaddleScale q ≤ 6 * ρ →
        q ∈ N ∧ q ∈ costaRegularTorusDomain ∧
          costaInvariantTorusSaddleScale q = costaTorusPositionNorm q) := by
  obtain ⟨δ, hδ, hp, hw⟩ := costa_saddle_two_sided_sublevel_identification hHM hN
  let ρ := min costaSaddleScaleRho (δ / 8)
  have hρ : 0 < ρ := lt_min costaSaddleScaleRho_pos (by positivity)
  have hδρ : 6 * ρ ≤ δ := by
    have : ρ ≤ δ / 8 := min_le_right _ _
    linarith
  exact ⟨ρ, hρ, min_le_left _ _, fun q hq => hp q (hq.trans hδρ),
    fun q hq => hw q (hq.trans hδρ)⟩


end SteklovLean.Costa
