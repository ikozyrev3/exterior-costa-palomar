module

public import SteklovLean.Costa.CostaIndexGlobalCutoff
public import SteklovLean.Costa.ExteriorComponentBoundary
public import SteklovLean.Costa.IndexExteriorBoundaryGeometry

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Manifold
open scoped Topology ContDiff Manifold

lemma image_open_mem_nhds_of_range_mem_nhds
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsInducing f) (x : X)
    (hr : Set.range f ∈ 𝓝 (f x)) (U : Set X) (hU : IsOpen U) (hx : x ∈ U) :
    f '' U ∈ 𝓝 (f x) := by
  obtain ⟨V, hV, he⟩ := hf.isOpen_iff.mp hU
  have hxV : f x ∈ V := by
    change x ∈ f ⁻¹' V
    rwa [he]
  apply mem_of_superset (inter_mem (hV.mem_nhds hxV) hr)
  rintro y ⟨hyV, z, rfl⟩
  exact ⟨z, he ▸ hyV, rfl⟩

/-- Every connected component of the actual regular exterior meets its
manifold boundary. The ambient connected space is the regular carrier. -/
theorem costaRegularExterior_component_meets_boundary
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaExteriorAtlasRadius hHM)
    (hεfront : ε < costaPhysicalHoleFrontierRadius hHM) :
    letI := costaExteriorChartedSpace hHM ε hε hερ
    letI := costaExteriorChartedSpace_isManifold hHM ε hε hερ
    ∀ p : costaRegularExteriorSet ε, ∃ q : costaRegularExteriorSet ε,
      ConnectedComponents.mk q = ConnectedComponents.mk p ∧ CostaChallenge.SurfaceModel.IsBoundaryPoint q := by
  letI := costaExteriorChartedSpace hHM ε hε hερ
  letI := costaExteriorChartedSpace_isManifold hHM ε hε hερ
  letI := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) (costaRegularExteriorSet ε)
  let f : costaRegularExteriorSet ε → costaRegularTorusOpen :=
    fun q => ⟨q.val, q.property.1⟩
  have hf : Topology.IsClosedEmbedding f :=
    costaRegularExterior_closedEmbedding hHM ε
      (hερ.trans_le (costaExteriorAtlasRadius_le hHM))
  intro p
  let B := {q : costaRegularExteriorSet ε | CostaChallenge.SurfaceModel.IsBoundaryPoint q}
  have hlocal : ∀ x ∉ B, ∀ U : Set (costaRegularExteriorSet ε), IsOpen U → x ∈ U →
      f '' U ∈ 𝓝 (f x) := by
    intro x hx U hU hxU
    apply image_open_mem_nhds_of_range_mem_nhds hf.isInducing x _ U hU hxU
    have hn : ‖costaEuclideanTorusMap (f x)‖ ≠ ε := by
      intro he
      apply hx
      apply (costaRegularExterior_boundary_iff hHM ε hε hερ hεfront x).mpr
      change ‖ε⁻¹ • costaEuclideanTorusMap (f x)‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), he,
        inv_mul_cancel₀ hε.ne']
    have hle := (costaPhysicalHoleDomain_regular_iff hHM ε
      (hερ.trans_le (costaExteriorAtlasRadius_le hHM)) (f x)).mp x.property.2
    have hlt : ε < ‖costaEuclideanTorusMap (f x)‖ := lt_of_le_of_ne hle (Ne.symm hn)
    have ho : IsOpen {q : costaRegularTorusOpen | ε < ‖costaEuclideanTorusMap q‖} :=
      isOpen_lt continuous_const (continuous_norm.comp contMDiff_costaEuclideanTorusMap.continuous)
    apply mem_of_superset (ho.mem_nhds hlt)
    intro q hq
    have hq' := (costaPhysicalHoleDomain_regular_iff hHM ε
      (hερ.trans_le (costaExteriorAtlasRadius_le hHM)) q).mpr hq.le
    exact ⟨⟨q.val, q.property, hq'⟩, rfl⟩
  have hout : ∃ y, y ∉ Set.range f := by
    refine ⟨costaIndexSaddleRegularPoint, ?_⟩
    rintro ⟨q, hq⟩
    have he : q.val = costaTorusProjection omega := congrArg Subtype.val hq
    have hh := q.property.2
    rw [he] at hh
    exact costaPhysicalHoleDomain_saddle_not_mem ε hε hh
  obtain ⟨q, hq, hqp⟩ := component_meets_boundary_of_closedEmbedding f hf B hlocal hout p
  exact ⟨q, ConnectedComponents.coe_eq_coe'.mpr hqp, hq⟩


end SteklovLean.Costa
