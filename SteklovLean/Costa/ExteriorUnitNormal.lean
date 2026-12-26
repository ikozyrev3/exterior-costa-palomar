module

public import SteklovLean.Costa.ChallengeClosedRegularity
public import SteklovLean.Costa.IndexExteriorImmersion
public import SteklovLean.Costa.SurfaceUnitNormal

@[expose] public section

/-! # A unit normal field on immersions of the regular exterior -/
noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Filter Topology Set Manifold
open scoped ContDiff Manifold

/-- The complex coordinate of the torus centred at `p`, on the exterior. -/
def exteriorCoordinate (ε : ℝ) (p x : costaRegularExteriorSet ε) : ℂ := costaTorusChart p.val x.val

theorem costaTorusChart_projection {q x : CostaParameterTorus} (hx : x ∈ (costaTorusChart q).source) :
    costaTorusProjection (costaTorusChart q x) = x := by
  rw [← costaTorusChart_symm q]; exact (costaTorusChart q).left_inv hx

variable (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
  (hr : ε < costaExteriorAtlasRadius H)

theorem exteriorCoordinate_smooth (p : costaRegularExteriorSet ε) :
    letI := costaExteriorChartedSpace H ε hε hr
    ContMDiffAt SurfaceModel 𝓘(ℝ, ℂ) ∞ (exteriorCoordinate ε p) p := by
  let := costaExteriorChartedSpace H ε hε hr
  have hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (costaTorusChart p.val) (costaTorusChart p.val).source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (show costaTorusChart p.val ∈ atlas ℂ CostaParameterTorus from ⟨p.val, rfl⟩))
  exact (hc.contMDiffAt ((costaTorusChart p.val).open_source.mem_nhds
    (mem_costaTorusChart_source p.val))).comp p
    (costaChallenge_exterior_inclusion_smooth H ε hr hε p)

theorem exteriorCoordinate_injective (p : costaRegularExteriorSet ε) :
    letI := costaExteriorChartedSpace H ε hε hr
    Function.Injective (mvfderiv SurfaceModel (exteriorCoordinate ε p) p) := by
  let := costaExteriorChartedSpace H ε hε hr
  let := costaExteriorChartedSpace_isManifold H ε hε hr
  let Z : SurfaceImmersion (costaRegularExteriorSet ε) :=
    ⟨costaRegularExteriorPosition ε, costaRegularExteriorPosition_isImmersion H ε hε hr⟩
  let ζ := exteriorCoordinate ε p
  have hs := mem_costaTorusChart_source p.val
  have hreg : ζ p ∈ costaRegularParameters := by
    apply (mem_costaRegularTorusDomain (ζ p)).mp
    change costaTorusProjection (costaTorusChart p.val p.val) ∈ _
    rw [costaTorusChart_projection hs]; exact p.property.1
  have hζ := exteriorCoordinate_smooth H ε hε hr p
  have he : Z.toFun =ᶠ[𝓝 p] (fun z => ε⁻¹ • costaEuclideanCover z) ∘ ζ := by
    filter_upwards [hζ.continuousAt.eventually (isOpen_costaRegularParameters.mem_nhds hreg),
      continuous_subtype_val.continuousAt.eventually
        ((costaTorusChart p.val).open_source.mem_nhds hs)] with x hx hx'
    change ε⁻¹ • costaTorusPosition x.val = ε⁻¹ • costaEuclideanCover (ζ x)
    have h1 : costaTorusProjection (ζ x) = x.val := costaTorusChart_projection hx'
    rw [← h1]
    change ε⁻¹ • costaTorusPosition (↑(ζ x) : CostaParameterTorus) = _
    rw [costaTorusPosition_coe hx]
  have hF : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) (fun z => ε⁻¹ • costaEuclideanCover z) (ζ p) :=
    ((hasFDerivAt_costaEuclideanCover hreg).const_smul ε⁻¹).differentiableAt.mdifferentiableAt
  have hd := hF.hasMFDerivAt.comp p (hζ.mdifferentiableAt (by simp)).hasMFDerivAt
  have hZ := (hd.congr_of_eventuallyEq he).mfderiv
  intro v w hvw
  apply surfaceDifferential_injective Z p
  change mfderiv SurfaceModel 𝓘(ℝ, Space) Z.toFun p v = mfderiv SurfaceModel 𝓘(ℝ, Space) Z.toFun p w
  rw [hZ]
  exact congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) (fun z => ε⁻¹ • costaEuclideanCover z) (ζ p)) hvw

theorem exteriorCoordinate_transition (p q : costaRegularExteriorSet ε)
    (hq : q.val ∈ (costaTorusChart p.val).source) :
    ∃ c, exteriorCoordinate ε q =ᶠ[𝓝 q] fun x => exteriorCoordinate ε p x + c := by
  have hqs := mem_costaTorusChart_source q.val
  have o1 := (costaTorusChart p.val).open_source.mem_nhds hq
  have o2 := (costaTorusChart q.val).open_source.mem_nhds hqs
  obtain ⟨l, -, hl⟩ := costa_lifts_eventually_translation
    ((costaTorusChart q.val).continuousAt hqs) ((costaTorusChart p.val).continuousAt hq) (by
      filter_upwards [o1, o2] with x h1 h2
      exact (costaTorusChart_projection h2).trans (costaTorusChart_projection h1).symm)
  exact ⟨l, continuous_subtype_val.continuousAt.eventually hl⟩

/-- Every immersion of the regular exterior into space has a unit normal field. -/
theorem exterior_exists_unitNormalField :
    letI := costaExteriorChartedSpace H ε hε hr
    letI := costaExteriorChartedSpace_isManifold H ε hε hr
    ∀ Y : SurfaceImmersion (costaRegularExteriorSet ε), ∃ N, IsUnitNormalField Y N := by
  let := costaExteriorChartedSpace H ε hε hr
  let := costaExteriorChartedSpace_isManifold H ε hε hr
  intro Y
  refine exists_unitNormalField Y (exteriorCoordinate ε)
    (fun p => (exteriorCoordinate_smooth H ε hε hr p).of_le (by simp))
    (exteriorCoordinate_injective H ε hε hr) (fun p => ?_)
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    ((costaTorusChart p.val).open_source.mem_nhds (mem_costaTorusChart_source p.val))] with q hq
  exact exteriorCoordinate_transition ε p q hq

end SteklovLean.Costa
