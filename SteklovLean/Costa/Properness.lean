module

public import SteklovLean.Costa.TorusEndEscape

@[expose] public section

/-! Properness of the actual Costa immersion from compactification and proved end escape. -/
noncomputable section
namespace SteklovLean.Costa
open Set Filter Topology
open scoped Topology

lemma isCompact_restricted_preimage_of_escape {X E : Type*} [TopologicalSpace X]
    [CompactSpace X] [NormedAddCommGroup E] {U : Set X} {f : X → E}
    (hc : ContinuousOn f U)
    (he : ∀ x ∉ U, Tendsto (fun y => ‖f y‖) (𝓝[U] x) atTop)
    {K : Set E} (hK : IsCompact K) : IsCompact ((fun q : U => f q) ⁻¹' K) := by
  let S : Set X := U ∩ f ⁻¹' K
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have hclosed : IsClosed S := by
    apply closure_subset_iff_isClosed.mp
    intro x hx
    have hU : x ∈ U := by
      by_contra hxU
      have : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
      have hlarge := (he x hxU).mono_left (nhdsWithin_mono x (show S ⊆ U from inter_subset_left))
      have hsmall : ∀ᶠ y in 𝓝[S] x, ‖f y‖ ≤ M := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact hM _ hy.2
      have hfalse : ∀ᶠ y in 𝓝[S] x, False := by
        filter_upwards [tendsto_atTop.1 hlarge (M + 1), hsmall] with y hy hy'
        linarith
      obtain ⟨y, hy⟩ := hfalse.exists
      exact hy
    refine ⟨hU, ?_⟩
    have hfx := ((hc x hU).mono (show S ⊆ U from inter_subset_left)).mem_closure hx
      (show MapsTo f S K from fun _ hy => hy.2)
    change f x ∈ K
    simpa only [hK.isClosed.closure_eq] using hfx
  have hcompact : IsCompact S := hclosed.isCompact
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  convert! hcompact using 1
  ext x
  simp [S, and_comm]

lemma continuousOn_costaTorusPosition : ContinuousOn costaTorusPosition costaRegularTorusDomain := by
  exact costaAmbientCoordinates.continuous.comp_continuousOn continuousOn_costaTorusParametrization

lemma costaTorusPosition_escape {q : CostaParameterTorus} (hq : q ∉ costaRegularTorusDomain) :
    Tendsto (fun r => ‖costaTorusPosition r‖) (𝓝[costaRegularTorusDomain] q) atTop := by
  by_cases h0 : q = 0
  · simpa only [h0] using costaTorusPosition_escape_zero
  by_cases hhalf : q = ((1 / 2 : ℂ) : CostaParameterTorus)
  · simpa only [hhalf] using costaTorusPosition_escape_half
  by_cases hIhalf : q = ((Complex.I / 2 : ℂ) : CostaParameterTorus)
  · simpa only [hIhalf] using costaTorusPosition_escape_I_half
  exact (hq ⟨h0, hhalf, hIhalf⟩).elim

lemma isCompact_costaEuclideanTorusMap_preimage {K : Set CostaAmbient} (hK : IsCompact K) :
    IsCompact (costaEuclideanTorusMap ⁻¹' K) := by
  convert! isCompact_restricted_preimage_of_escape continuousOn_costaTorusPosition
    (fun _ hq => costaTorusPosition_escape hq) hK using 1

lemma isProperMap_costaEuclideanTorusMap : IsProperMap costaEuclideanTorusMap := by
  apply isProperMap_iff_isCompact_preimage.mpr
  exact ⟨contMDiff_costaEuclideanTorusMap.continuous, fun _ hK => isCompact_costaEuclideanTorusMap_preimage hK⟩


lemma isClosed_costaEuclideanTorusMap_range : IsClosed (Set.range costaEuclideanTorusMap) :=
  isProperMap_costaEuclideanTorusMap.isClosed_range

end SteklovLean.Costa
