module

public import SteklovLean.Costa.BoundaryChartDerivativeTransfer
public import SteklovLean.Costa.ChallengeFlowSmooth
public import SteklovLean.Costa.ChallengeWeightedSource

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Manifold CostaChallenge
open scoped Topology Manifold ContDiff NNReal

variable (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
local notation "v" => costaChallengeWeightedValue hHM ε hε α u

theorem costaChallengeWeightedValue_interior_two (q : CostaParameterTorus)
    (hq : q ∈ interior (costaPhysicalHoleDomain ε)) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 (fun p : CostaParameterTorus => v p) q := by
  obtain ⟨U,hU,hqU,L,_,hL,hπ,_⟩ := costaTorus_exists_isometric_lift_neighborhood q
  have hl : L q ∈ costaPhysicalHoleInteriorLift ε := by
    change costaTorusProjection (L q) ∈ interior (costaPhysicalHoleDomain ε)
    rwa [hπ q hqU]
  have hc := (costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u).contDiffAt
    ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hl)
  apply (hc.contMDiffAt.comp q ((hL.contMDiffAt (hU.mem_nhds hqU)).of_le
    (by norm_num))).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hqU,isOpen_interior.mem_nhds hq] with p hp hi
  have hz : L p ∈ costaPhysicalHoleInteriorLift ε := by
    change costaTorusProjection (L p) ∈ interior (costaPhysicalHoleDomain ε)
    rwa [hπ p hp]
  rw [Function.comp_apply, show openLiftReading _ _ _ (L p) = _ from
    openLiftReading_mem _ _ _ ⟨L p,hz⟩]
  unfold costaChallengeWeightedValue
  split
  case isFalse hn => exact (hn (interior_subset hi)).elim
  apply congrArg (costaPhysicalHoleWeightedSourceValue hHM ε hε α u)
  exact Subtype.ext (hπ p hp).symm

set_option maxHeartbeats 1600000 in
theorem costaChallengeWeightedValue_closed_two (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ costaPhysicalHoleFrontierRadius H ∧
      ∀ s (hs : 0 < s), s < ρ → ∀ β (w : CostaPhysicalHoleWeightedSource H s hs β),
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 (fun p : CostaParameterTorus => costaChallengeWeightedValue H s hs β w p)
        (costaPhysicalHoleDomain s) := by
  obtain ⟨ρ,hρ,hle,h⟩ :=
    costa_exists_weighted_source_closed_boundary_coordinates_with_local_derivative_bounds H
  refine ⟨ρ,hρ,hle,?_⟩
  intro s hs hsr β w q hq
  by_cases hi : q ∈ interior (costaPhysicalHoleDomain s)
  · exact (costaChallengeWeightedValue_interior_two H s hs β w q hi).contMDiffWithinAt
  obtain ⟨d,r,V,W,ψ,c,C,hr,hqs,hcenter,hd,_,_,hside,_,_,_,hbox,_,_,hWV,_,hπ,
    hψ,_,_,_,_,hw⟩ := h s hs hsr q ⟨subset_closure hq,hi⟩
  let B := closure (costaBoundaryCoordinateBox s r)
  have hb : d q ∈ B := hcenter.symm ▸ costaBoundaryCoordinateBox_center_mem_closure s r hr
  have hm : d ⁻¹' B ∈ 𝓝[costaPhysicalHoleDomain s] q := by
    have ht := d.continuousAt hqs
    have ha : Iio (s+r) ×ˢ Ioo (-r) r ∈ 𝓝 (d q) := by
      rw [hcenter]
      exact (isOpen_Iio.prod isOpen_Ioo).mem_nhds ⟨by simpa using hr,neg_lt_zero.mpr hr,hr⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (d.open_source.mem_nhds hqs),
      mem_nhdsWithin_of_mem_nhds (ht.preimage_mem_nhds ha)] with p hp hps ht'
    change d p ∈ closure _
    rw [costaBoundaryCoordinateBox_closure s r hr]
    exact ⟨⟨(hside p hps).mp hp,le_of_lt ht'.1⟩,le_of_lt ht'.2.1,le_of_lt ht'.2.2⟩
  have hc := ((hw β w _ hb).contMDiffWithinAt.comp q
    ((hd.contMDiffAt (d.open_source.mem_nhds hqs)).of_le (by norm_num)).contMDiffWithinAt
    ((show MapsTo d (d ⁻¹' B) B from fun _ hp => hp)))
  have he (p : CostaParameterTorus) (hp : p ∈ costaPhysicalHoleDomain s)
      (hps : p ∈ d.source) (hb' : d p ∈ B) :
      costaChallengeWeightedValue H s hs β w p =
        openLiftReading (costaPhysicalHoleClosedLift s) (costaPhysicalHoleClosedReading s)
          (costaPhysicalHoleWeightedSourceValue H s hs β w) (ψ (d p)) := by
    unfold costaChallengeWeightedValue
    split
    case isFalse hn => exact (hn hp).elim
    exact (congrArg (costaPhysicalHoleWeightedSourceValue H s hs β w)
      (show (⟨p,hp⟩ : CostaPhysicalHoleCarrier s) =
        costaPhysicalHoleClosedReading s ⟨ψ (d p),hψ hb'⟩ from
        Subtype.ext ((hπ _ (hWV (hbox hb'))).trans (d.left_inv hps)).symm)).trans
      (openLiftReading_mem _ _ _ ⟨ψ (d p),hψ hb'⟩).symm
  apply (hc.mono_of_mem_nhdsWithin hm).congr_of_eventuallyEq _ (he q hq hqs hb)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (d.open_source.mem_nhds hqs),
    hm] with p hp hps hb'
  exact he p hp hps hb'

theorem costaChallenge_deform_closed_two (hscale : ε < costaArticleScaleRadius hHM)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 (fun p : CostaParameterTorus => v p)
      (costaPhysicalHoleDomain ε)) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) 2
      (fun p : CostaParameterTorus => D.deform v p) (costaRegularExteriorSet ε) := by
  intro p hp
  have hn : costaTorusPosition p ≠ 0 := norm_pos_iff.mp (hε.trans_le
    ((costaPhysicalHoleDomain_regular_iff hHM ε hscale ⟨p,hp.1⟩).mp hp.2))
  have hb := D.theta_bound p (by rw [costaChallenge_regular]; exact hp.1)
  have ht := ((hv p hp.2).mono (show costaRegularExteriorSet ε ⊆
    costaPhysicalHoleDomain ε from inter_subset_right)).div₀
    (((costaChallenge_theta_smooth D ha p hp.1 hn).of_le (by norm_num)).contMDiffWithinAt)
    (show D.theta p ≠ 0 from ne_of_gt (lt_of_lt_of_le (by norm_num) hb))
  have hx : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) 2
      (fun z : CostaParameterTorus => D.position z) p := by
    rw [ha.1]
    exact (contMDiffOn_costaTorusPosition.contMDiffAt
      (isOpen_costaRegularTorusDomain.mem_nhds hp.1)).of_le (by norm_num)
  have hx0 : D.position p ≠ 0 := by rw [ha.1]; exact hn
  exact ((costaChallengeJointFlow_smooth D ha (D.position p,v p / D.theta p)
    hx0).contMDiffAt.of_le (by norm_num)).comp_contMDiffWithinAt p
      (hx.contMDiffWithinAt.prodMk_space ht)

theorem costaChallenge_exterior_inclusion_smooth (hρ : ε < costaExteriorAtlasRadius hHM)
    (he : 0 < ε) :
    letI := costaExteriorChartedSpace hHM ε he hρ
    letI := costaExteriorChartedSpace_isManifold hHM ε he hρ
    ContMDiff SurfaceModel 𝓘(ℝ, ℂ) ∞ (fun q : costaRegularExteriorSet ε => q.val) := by
  let := costaExteriorChartedSpace hHM ε he hρ
  let := costaExteriorChartedSpace_isManifold hHM ε he hρ
  intro q
  let d := costaExteriorAtlasChart hHM ε he hρ q
  have hs := costaExteriorAtlasChart_spec hHM ε he hρ q
  let a := costaHalfChart (costaRegularExteriorSet ε) d q hs.2.1
  have hat : a ∈ IsManifold.maximalAtlas SurfaceModel ∞ (costaRegularExteriorSet ε) :=
    IsManifold.subset_maximalAtlas (show a ∈ atlas (EuclideanHalfSpace 2)
      (costaRegularExteriorSet ε) from ⟨q,rfl⟩)
  have hp (p : costaRegularExteriorSet ε) (h : p ∈ a.source) :
      costaPairPlane.symm (SurfaceModel (a p)) = d p.val := by
    have hh := costaHalfChart_forward_eq _ d q hs.2.1 p h
    change costaPairPlane.symm (SurfaceModel ((𝓡∂ 2).symm (costaPairPlane (d p.val)))) = _
    rw [hh]
    exact costaPairPlane.symm_apply_apply _
  have ha := (contMDiffOn_of_mem_maximalAtlas hat).contMDiffAt (a.open_source.mem_nhds hs.1)
  have hb := costaPairPlane.symm.contDiff.contMDiff.contMDiffAt.comp q
    (SurfaceModel.contMDiff.contMDiffAt.comp q ha)
  have ht : costaPairPlane.symm (SurfaceModel (a q)) ∈ d.target := by
    rw [hp q hs.1]
    exact d.map_source hs.1
  apply ((hs.2.2.2.contMDiffAt (d.open_target.mem_nhds ht)).comp q hb).congr_of_eventuallyEq
  filter_upwards [a.open_source.mem_nhds hs.1] with p h
  change p.val = d.symm (costaPairPlane.symm (SurfaceModel (a p)))
  rw [hp p h,d.left_inv h]

theorem costaChallengeWeightedSurface_two (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ s (hs : 0 < s), s < ρ →
    ∀ (hr : s < costaExteriorAtlasRadius H) β (w : CostaPhysicalHoleWeightedSource H s hs β),
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    ContMDiff SurfaceModel 𝓘(ℝ, Space) 2
      (costaChallengeWeightedSurface H s hs β w D ∘
        costaRegularExteriorHomeomorph H s (hr.trans_le (costaExteriorAtlasRadius_le H))) := by
  obtain ⟨ρ,hρ,_,h⟩ := costaChallengeWeightedValue_closed_two H
  refine ⟨ρ,hρ,?_⟩
  intro s hs hsr hr β w
  let := costaExteriorChartedSpace H s hs hr
  let := costaExteriorChartedSpace_isManifold H s hs hr
  have hd := costaChallenge_deform_closed_two H s hs β w
    (hr.trans_le (costaExteriorAtlasRadius_le H)) D ha (h s hs hsr β w)
  have hi := (costaChallenge_exterior_inclusion_smooth H s hr hs).of_le
    (show (2 : WithTop ℕ∞) ≤ ∞ by norm_num)
  have hc := hd.comp_contMDiff hi (fun q => q.property)
  exact (contDiff_id.const_smul s⁻¹).contMDiff.comp hc

end SteklovLean.Costa
