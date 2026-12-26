module

public import SteklovLean.Costa.EndParameterRecovery
public import SteklovLean.Costa.TorusEndEscape

@[expose] public section

/-! Compact-core exhaustion by the three actual regular end graphs. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set Filter Topology
open scoped Topology

/-- The union of the actual three graph images outside horizontal radius R. -/
def costaEndGraphUnion (R : ℝ) : Set CostaAmbient :=
  (costaEndGraphPoint costaPlanarEndHeight '' {x : CostaEndPlane | R ≤ ‖x‖}) ∪
  (costaEndGraphPoint costaLowerEndHeight '' {x : CostaEndPlane | R ≤ ‖x‖}) ∪
  (costaEndGraphPoint costaUpperEndHeight '' {x : CostaEndPlane | R ≤ ‖x‖})

lemma costa_torus_eventually_of_cover (a : ℂ)
    (ha : (a : CostaParameterTorus) ∉ costaRegularTorusDomain) {P : CostaParameterTorus → Prop}
    (hP : ∀ᶠ w in 𝓝[≠] (0 : ℂ), a + w ∈ costaRegularParameters → P ((a + w : ℂ) : CostaParameterTorus)) :
    ∀ᶠ q in 𝓝[costaRegularTorusDomain] (a : CostaParameterTorus), P q := by
  obtain ⟨e, hea, hef⟩ := isLocalHomeomorph_costaTorusProjection a
  have hb : (a : CostaParameterTorus) ∈ e.target := by
    change costaTorusProjection a ∈ e.target
    rw [hef]
    exact e.map_source hea
  have he0 : e.symm (a : CostaParameterTorus) = a := by
    change e.symm (costaTorusProjection a) = a
    rw [hef]
    exact e.left_inv hea
  have hs : ∀ᶠ q in 𝓝[costaRegularTorusDomain] (a : CostaParameterTorus), q ∈ e.target :=
    (show ∀ᶠ q in 𝓝 (a : CostaParameterTorus), q ∈ e.target from
      e.open_target.mem_nhds hb).filter_mono nhdsWithin_le_nhds
  have hne : ∀ᶠ q in 𝓝[costaRegularTorusDomain] (a : CostaParameterTorus), e.symm q - a ≠ 0 := by
    filter_upwards [hs, self_mem_nhdsWithin] with q hq hreg
    intro he
    have hqa : q = (a : CostaParameterTorus) := by
      calc
        q = e (e.symm q) := (e.right_inv hq).symm
        _ = e a := congrArg e (sub_eq_zero.mp he)
        _ = (a : CostaParameterTorus) := (congrFun hef a).symm
    exact ha (hqa ▸ hreg)
  have ht : Tendsto (fun q => e.symm q - a)
      (𝓝[costaRegularTorusDomain] (a : CostaParameterTorus)) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, hne⟩
    have h := ((e.continuousAt_symm hb).sub_const a).mono_left
      (nhdsWithin_le_nhds (s := costaRegularTorusDomain))
    simpa only [he0, sub_self] using h
  filter_upwards [hs, self_mem_nhdsWithin, ht.eventually hP] with q hq hreg hp
  have heq : (e.symm q : CostaParameterTorus) = q := by
    change costaTorusProjection (e.symm q) = q
    rw [hef]
    exact e.right_inv hq
  have hr : e.symm q ∈ costaRegularParameters := (mem_costaRegularTorusDomain _).mp (by rw [heq]; exact hreg)
  have hew : a + (e.symm q - a) = e.symm q := by ring
  rw [hew, heq] at hp
  exact hp hr

lemma costaTorusPosition_eventually_in_endUnion (R : ℝ) {q : CostaParameterTorus}
    (hq : q ∉ costaRegularTorusDomain) :
    ∀ᶠ r in 𝓝[costaRegularTorusDomain] q, costaTorusPosition r ∈ costaEndGraphUnion R := by
  have lift_end (a : ℂ) (ha : (a : CostaParameterTorus) ∉ costaRegularTorusDomain)
      (hc : ∀ᶠ w in 𝓝[≠] (0 : ℂ), costaEuclideanCover (a + w) ∈ costaEndGraphUnion R) :
      ∀ᶠ r in 𝓝[costaRegularTorusDomain] (a : CostaParameterTorus),
        costaTorusPosition r ∈ costaEndGraphUnion R := by
    apply costa_torus_eventually_of_cover a ha
    filter_upwards [hc] with w hw hreg
    rwa [costaTorusPosition_coe hreg]
  by_cases h0 : q = 0
  · subst q
    apply lift_end 0 (by simp [costaRegularTorusDomain])
    filter_upwards [costa_cover_planar_eventually_endGraph R] with w hw
    exact Or.inl (Or.inl (by simpa only [zero_add] using hw))
  by_cases hhalf : q = ((1 / 2 : ℂ) : CostaParameterTorus)
  · subst q
    apply lift_end (1 / 2) (by simp [costaRegularTorusDomain])
    exact (costa_cover_half_eventually_endGraph R).mono fun _ hw => Or.inl (Or.inr hw)
  by_cases hIhalf : q = ((I / 2 : ℂ) : CostaParameterTorus)
  · subst q
    apply lift_end (I / 2) (by simp [costaRegularTorusDomain])
    exact (costa_cover_I_half_eventually_endGraph R).mono fun _ hw => Or.inr hw
  exact (hq ⟨h0, hhalf, hIhalf⟩).elim

lemma exists_compact_core_of_boundary_eventually {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {U : Set X} {P : X → Prop}
    (he : ∀ x ∉ U, ∀ᶠ y in 𝓝[U] x, P y) :
    ∃ K : Set U, IsCompact K ∧ ∀ q : U, q ∉ K → P q := by
  let B : Set X := U ∩ {x | ¬P x}
  have hsub : closure B ⊆ U := by
    intro x hx
    by_contra hxU
    have : NeBot (𝓝[B] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hp := (he x hxU).filter_mono (nhdsWithin_mono x (show B ⊆ U from inter_subset_left))
    have hfalse : ∀ᶠ y in 𝓝[B] x, False := by
      filter_upwards [hp, self_mem_nhdsWithin] with y hy hyB
      exact hyB.2 hy
    obtain ⟨y, hy⟩ := hfalse.exists
    exact hy
  let K : Set U := Subtype.val ⁻¹' closure B
  have himage : Subtype.val '' K = closure B := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hx
      exact ⟨⟨x, hsub hx⟩, hx, rfl⟩
  have hK : IsCompact K := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [himage]
    exact isClosed_closure.isCompact
  refine ⟨K, hK, ?_⟩
  intro q hq
  by_contra hp
  exact hq (subset_closure (show q.val ∈ B from ⟨q.property, hp⟩))

lemma exists_costa_compact_core_end_cover (R : ℝ) :
    ∃ K : Set costaRegularTorusOpen, IsCompact K ∧ ∀ q : costaRegularTorusOpen, q ∉ K →
      costaEuclideanTorusMap q ∈ costaEndGraphUnion R := by
  convert! exists_compact_core_of_boundary_eventually
    (fun _ hq => costaTorusPosition_eventually_in_endUnion R hq) using 1

lemma exists_costa_compact_image_end_cover (R : ℝ) :
    ∃ K : Set CostaAmbient, IsCompact K ∧ Set.range costaEuclideanTorusMap ⊆ K ∪ costaEndGraphUnion R := by
  obtain ⟨K, hK, hcover⟩ := exists_costa_compact_core_end_cover R
  refine ⟨costaEuclideanTorusMap '' K, hK.image contMDiff_costaEuclideanTorusMap.continuous, ?_⟩
  rintro p ⟨q, rfl⟩
  by_cases hq : q ∈ K
  · exact Or.inl ⟨q, hq, rfl⟩
  · exact Or.inr (hcover q hq)


end SteklovLean.Costa
