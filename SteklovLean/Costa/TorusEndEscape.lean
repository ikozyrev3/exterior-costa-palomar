module

public import SteklovLean.Costa.CatenoidHalfFactor
public import SteklovLean.Costa.PlanarCoordinates

@[expose] public section

/-! Compactness of the actual parameter torus and escape at its deleted classes. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set Filter Topology
open scoped Topology

instance costaTorusCompact : CompactSpace CostaParameterTorus := by
  have h := IsZLattice.isCompact_range_of_periodic squareLattice costaTorusProjection
    (QuotientAddGroup.continuous_mk)
    (fun z w hw => costaTorusProjection_add_period z ⟨w, hw⟩)
  have hs : Function.Surjective costaTorusProjection := QuotientAddGroup.mk_surjective
  rw [hs.range_eq] at h
  exact isCompact_univ_iff.mp h

/-- Total readout on the compact torus; geometric assertions use its regular domain. -/
def costaTorusPosition (q : CostaParameterTorus) : CostaAmbient :=
  costaAmbientCoordinates (costaTorusParametrization q)

lemma costaTorusPosition_coe {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaTorusPosition (z : CostaParameterTorus) = costaEuclideanCover z := by
  unfold costaTorusPosition costaEuclideanCover
  rw [costaTorusParametrization_coe hz]


lemma costa_torus_escape_of_cover_escape (a : ℂ)
    (ha : (a : CostaParameterTorus) ∉ costaRegularTorusDomain)
    (hescape : Tendsto (fun w : ℂ => ‖costaEuclideanCover (a + w)‖) (𝓝[≠] 0) atTop) :
    Tendsto (fun q => ‖costaTorusPosition q‖)
      (𝓝[costaRegularTorusDomain] (a : CostaParameterTorus)) atTop := by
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
  apply (hescape.comp ht).congr'
  filter_upwards [hs, self_mem_nhdsWithin] with q hq hreg
  have heq : (e.symm q : CostaParameterTorus) = q := by
    change costaTorusProjection (e.symm q) = q
    rw [hef]
    exact e.right_inv hq
  have hr : e.symm q ∈ costaRegularParameters := (mem_costaRegularTorusDomain _).mp (by rw [heq]; exact hreg)
  change ‖costaEuclideanCover (a + (e.symm q - a))‖ = ‖costaTorusPosition q‖
  rw [show a + (e.symm q - a) = e.symm q by ring, ← costaTorusPosition_coe hr, heq]

lemma costaTorusPosition_escape_zero :
    Tendsto (fun q => ‖costaTorusPosition q‖) (𝓝[costaRegularTorusDomain] (0 : CostaParameterTorus)) atTop := by
  apply costa_torus_escape_of_cover_escape 0 (by simp [costaRegularTorusDomain])
  simpa only [zero_add] using tendsto_norm_costaEuclideanCover_planar

lemma costaTorusPosition_escape_half :
    Tendsto (fun q => ‖costaTorusPosition q‖)
      (𝓝[costaRegularTorusDomain] ((1 / 2 : ℂ) : CostaParameterTorus)) atTop :=
  costa_torus_escape_of_cover_escape (1 / 2) (by simp [costaRegularTorusDomain])
    tendsto_norm_costaEuclideanCover_half

lemma costaTorusPosition_escape_I_half :
    Tendsto (fun q => ‖costaTorusPosition q‖)
      (𝓝[costaRegularTorusDomain] ((I / 2 : ℂ) : CostaParameterTorus)) atTop :=
  costa_torus_escape_of_cover_escape (I / 2) (by simp [costaRegularTorusDomain])
    tendsto_norm_costaEuclideanCover_I_half

end SteklovLean.Costa
