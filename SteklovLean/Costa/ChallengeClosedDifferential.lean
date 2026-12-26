module

public import SteklovLean.Costa.ChallengeClosedRegularity
public import SteklovLean.Costa.IndexExteriorImmersion

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Filter Manifold
open scoped Topology Manifold ContDiff NNReal

theorem costaChallengeFlow_within_differential (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D)
    (g : Plane → ℂ) (τ : Plane → ℝ) (y : Plane)
    (hg : DifferentiableAt ℝ g y) (hi : Function.Injective (fderiv ℝ g y))
    (ht : DifferentiableWithinAt ℝ τ (range SurfaceModel) y)
    (hy : y ∈ range SurfaceModel) (hr : g y ∈ costaRegularParameters)
    (hx : costaEuclideanCover (g y) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    Function.Injective (fderivWithin ℝ
      (fun w => ε⁻¹ • D.flow (τ w) (costaEuclideanCover (g w))) (range SurfaceModel) y) := by
  let x := costaEuclideanCover (g y)
  let L := fderivWithin ℝ τ (range SurfaceModel) y
  let T := fun w => τ y + L (w-y)
  have hT : HasFDerivAt T L y := by
    exact ((L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const y)).const_add (τ y))
  have he : T y = τ y := by simp [T]
  have hf := (costaChallengeJointFlow_smooth D ha (x,τ y) hx).differentiableAt (by simp)
  have hb := (costaChallengeJointFlow_smooth D ha (D.flow (τ y) x,-τ y)
    (D.flow_nonzero x hx _)).differentiableAt (by simp)
  have hi' := costaChallengeFlow_differential D ha g T y hg hi hT.differentiableAt hr hx
    (by rw [he]; exact hf) (by rw [he]; exact hb) hε
  have hd := (hasFDerivAt_costaEuclideanCover hr).comp y hg.hasFDerivAt
  have h1 := (hf.hasFDerivAt.comp_hasFDerivWithinAt y
    (hd.hasFDerivWithinAt.prodMk ht.hasFDerivWithinAt)).const_smul ε⁻¹
  have hfT := hf.hasFDerivAt
  rw [← he] at hfT
  have h2 := (hfT.comp y (hd.prodMk hT)).const_smul ε⁻¹
  erw [h2.fderiv] at hi'
  rw [he] at hi'
  erw [h1.fderivWithin (SurfaceModel.uniqueDiffOn _ hy)]
  exact hi'

set_option maxHeartbeats 1800000 in
theorem costaChallenge_exterior_time_injective
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hρ : ε < costaExteriorAtlasRadius hHM)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (t : costaRegularExteriorSet ε → ℝ) :
    letI := costaExteriorChartedSpace hHM ε hε hρ
    letI := costaExteriorChartedSpace_isManifold hHM ε hε hρ
    MDifferentiable SurfaceModel 𝓘(ℝ, ℝ) t →
    ∀ q, Function.Injective (mfderiv SurfaceModel 𝓘(ℝ, Space)
      (fun p : costaRegularExteriorSet ε => ε⁻¹ • D.flow (t p) (costaTorusPosition p.val)) q) := by
  let := costaExteriorChartedSpace hHM ε hε hρ
  let := costaExteriorChartedSpace_isManifold hHM ε hε hρ
  intro ht q
  let X := fun p : costaRegularExteriorSet ε => costaTorusPosition p.val
  let Y := fun p => ε⁻¹ • D.flow (t p) (X p)
  have hn : X q ≠ 0 := norm_pos_iff.mp (hε.trans_le
    (costaRegularExteriorHomeomorph hHM ε
      (hρ.trans_le (costaExteriorAtlasRadius_le hHM)) q).property)
  have hX : MDifferentiableAt SurfaceModel 𝓘(ℝ, Space) X q :=
    ((contMDiffOn_costaTorusPosition.contMDiffAt
      (isOpen_costaRegularTorusDomain.mem_nhds q.property.1)).comp q
        (costaChallenge_exterior_inclusion_smooth hHM ε hρ hε q)).mdifferentiableAt (by simp)
  have hY : MDifferentiableAt SurfaceModel 𝓘(ℝ, Space) Y q :=
    (contDiff_id.const_smul ε⁻¹).contMDiff.contMDiffAt.mdifferentiableAt
      (by norm_num : (∞ : WithTop ℕ∞) ≠ 0) |>.comp q
        (((costaChallengeJointFlow_smooth D ha (X q,t q) hn).contMDiffAt.mdifferentiableAt
          (by simp)).comp q (hX.prodMk_space (ht q)))
  let d := costaExteriorAtlasChart hHM ε hε hρ q
  have hs := costaExteriorAtlasChart_spec hHM ε hε hρ q
  let a := costaHalfChart (costaRegularExteriorSet ε) d q hs.2.1
  let y := SurfaceModel (a q)
  let b := fun w => d.symm (costaPairPlane.symm w)
  have hp (p : costaRegularExteriorSet ε) (h : p ∈ a.source) :
      costaPairPlane.symm (SurfaceModel (a p)) = d p.val := by
    have hh := costaHalfChart_forward_eq _ d q hs.2.1 p h
    change costaPairPlane.symm (SurfaceModel ((𝓡∂ 2).symm (costaPairPlane (d p.val)))) = _
    rw [hh]
    exact costaPairPlane.symm_apply_apply _
  have hbp (p : costaRegularExteriorSet ε) (h : p ∈ a.source) :
      b (SurfaceModel (a p)) = p.val := by unfold b; rw [hp p h,d.left_inv h]
  have hy : costaPairPlane.symm y ∈ d.target := by
    unfold y
    rw [hp q hs.1]
    exact d.map_source hs.1
  let c := costaTorusChart (b y)
  let g := c ∘ b
  have hcq : b y ∈ c.source := mem_costaTorusChart_source _
  have hb : ∀ᶠ w in 𝓝 y, ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℂ) ∞ b w := by
    filter_upwards [costaPairPlane.symm.continuous.continuousAt.preimage_mem_nhds
      (d.open_target.mem_nhds hy)] with w hw
    exact (hs.2.2.2.contMDiffAt (d.open_target.mem_nhds hw)).comp w
      costaPairPlane.symm.contDiff.contMDiff.contMDiffAt
  have hby : b y = q.val := hbp q hs.1
  have hgc : costaTorusProjection (g y) = q.val := by
    rw [← hby,← costaTorusChart_symm (b y)]
    exact c.left_inv hcq
  have hr : g y ∈ costaRegularParameters := (mem_costaRegularTorusDomain _).mp (by
    change costaTorusProjection (g y) ∈ costaRegularTorusDomain
    rw [hgc]; exact q.property.1)
  have hd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c c.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (show c ∈ atlas ℂ CostaParameterTorus from ⟨_,rfl⟩))
  have hg := ((hd.contMDiffAt (c.open_source.mem_nhds hcq)).comp y
    hb.self_of_nhds).contDiffAt.differentiableAt (by simp)
  have hx : costaEuclideanCover (g y) ≠ 0 := by
    rw [← costaTorusPosition_coe hr]
    change costaTorusPosition (costaTorusProjection (g y)) ≠ 0
    rw [hgc]; exact hn
  let e := extChartAt SurfaceModel q
  let τ := t ∘ e.symm
  have ht' : DifferentiableWithinAt ℝ τ (range SurfaceModel) y :=
    (ht q).differentiableWithinAt_writtenInExtChartAt
  have hin := costaChallengeFlow_within_differential D ha g τ y hg
    (costa_chart_lift_differential_injective d hs.2.2.1 hs.2.2.2 y hy)
    ht' ⟨a q,rfl⟩ hr hx hε
  have he : writtenInExtChartAt SurfaceModel 𝓘(ℝ, Space) q Y =ᶠ[𝓝[range SurfaceModel] y]
      (fun w => ε⁻¹ • D.flow (τ w) (costaEuclideanCover (g w))) := by
    have htend : Tendsto e.symm (𝓝[range SurfaceModel] y) (𝓝 q) :=
      le_of_eq (map_extChartAt_symm_nhdsWithin_range (I := SurfaceModel) q)
    have hmem : ∀ᶠ p : costaRegularExteriorSet ε in 𝓝 q, p.val ∈ c.source :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (c.open_source.mem_nhds (show q.val ∈ c.source from hby ▸ hcq))
    filter_upwards [htend.eventually hmem, extChartAt_target_mem_nhdsWithin
      (I := SurfaceModel) q] with w hw hw'
    let p := e.symm w
    have hbw : b w = p.val := by
      have hps : p ∈ a.source := by
        change p ∈ (chartAt (EuclideanHalfSpace 2) q).source
        rw [← extChartAt_source SurfaceModel]
        exact e.map_target hw'
      have h := hbp p hps
      change b (e (e.symm w)) = _ at h
      rwa [e.right_inv hw'] at h
    have hproj : costaTorusProjection (g w) = p.val := by
      unfold g
      rw [Function.comp_apply,hbw,← costaTorusChart_symm (b y)]
      exact c.left_inv hw
    have hreg := (mem_costaRegularTorusDomain (g w)).mp (by
      change costaTorusProjection (g w) ∈ costaRegularTorusDomain
      rw [hproj]; exact p.property.1)
    change ε⁻¹ • D.flow (τ w) (costaTorusPosition p.val) = _
    rw [← costaTorusPosition_coe hreg]
    erw [show (↑(g w) : CostaParameterTorus) = p.val from hproj]
  change Function.Injective (mfderiv SurfaceModel 𝓘(ℝ, Space) Y q)
  rw [hY.mfderiv]
  rw [← he.fderivWithin_eq_of_mem (show y ∈ range SurfaceModel from ⟨a q,rfl⟩)] at hin
  exact hin

theorem costaChallengeWeightedSurface_mfderiv_injective
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ s (hs : 0 < s), s < ρ →
    ∀ (hr : s < costaExteriorAtlasRadius H) β (w : CostaPhysicalHoleWeightedSource H s hs β),
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    ∀ q, Function.Injective (mfderiv SurfaceModel 𝓘(ℝ, Space)
      (costaChallengeWeightedSurface H s hs β w D ∘
        costaRegularExteriorHomeomorph H s (hr.trans_le (costaExteriorAtlasRadius_le H))) q) := by
  obtain ⟨ρ,hρ,_,h⟩ := costaChallengeWeightedValue_closed_two H
  refine ⟨ρ,hρ,?_⟩
  intro s hs hsr hr β w
  let := costaExteriorChartedSpace H s hs hr
  let := costaExteriorChartedSpace_isManifold H s hs hr
  let t := fun p : costaRegularExteriorSet s =>
    costaChallengeWeightedValue H s hs β w p.val / D.theta p.val
  have hv := (h s hs hsr β w).comp_contMDiff
    ((costaChallenge_exterior_inclusion_smooth H s hr hs).of_le
      (show (2 : WithTop ℕ∞) ≤ ∞ by norm_num)) (fun q => q.property.2)
  have ht : MDifferentiable SurfaceModel 𝓘(ℝ, ℝ) t := by
    intro p
    have hn : costaTorusPosition p.val ≠ 0 := norm_pos_iff.mp (hs.trans_le
      (costaRegularExteriorHomeomorph H s (hr.trans_le (costaExteriorAtlasRadius_le H)) p).property)
    have hb := D.theta_bound p.val (by rw [costaChallenge_regular]; exact p.property.1)
    have hθ := (costaChallenge_theta_smooth D ha p.val p.property.1 hn).comp p
      (costaChallenge_exterior_inclusion_smooth H s hr hs p)
    exact ((hv p).div₀ (hθ.of_le (by norm_num))
      (show D.theta p.val ≠ 0 from ne_of_gt (lt_of_lt_of_le (by norm_num) hb))).mdifferentiableAt
        (by norm_num)
  have he : (costaChallengeWeightedSurface H s hs β w D ∘
      costaRegularExteriorHomeomorph H s (hr.trans_le (costaExteriorAtlasRadius_le H))) =
      fun p : costaRegularExteriorSet s => s⁻¹ • D.flow (t p) (costaTorusPosition p.val) := by
    funext p
    change s⁻¹ • D.flow (t p) (D.position p.val) = _
    rw [ha.1]
    rfl
  rw [he]
  exact costaChallenge_exterior_time_injective H s hs hr D ha t ht

end SteklovLean.Costa
