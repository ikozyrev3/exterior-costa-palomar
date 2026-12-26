module

public import SteklovLean.Costa.MeridianDirectionProfile
public import SteklovLean.Costa.MeridianTimeObliqueUnique

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold
open scoped Topology ContDiff Manifold NNReal RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The unique exact flow-time oblique direction has flat-coordinate reading
`-s N + g`, with a smooth, uniformly cubic correction and controlled
arclength derivative on the actual physical boundary. -/
theorem costaChallenge_weighted_flow_time_oblique_profile
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) :
    ∃ K > 0, ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
    ∀ (hr : s < costaExteriorAtlasRadius H) (hn : s < costaBoundaryNormalRadius H),
      letI := costaExteriorChartedSpace H s hs hr
      letI := costaExteriorChartedSpace_isManifold H s hs hr
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      letI := costaPhysicalBoundaryChartedSpace H s hs hat
      ∃ g G : C(CostaPhysicalHoleBoundary s,ℂ),
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ g ∧
        (∀ q, mvfderiv 𝓘(ℝ, ℝ) g q (costaBoundaryCanonicalTangent H s hs hn q) = G q) ∧
        (∀ α : ℝ≥0, α ≤ 1 → MemHolder α g ∧ MemHolder α G ∧
          costaScaledHolderSize s α g + s * costaScaledHolderSize s α G ≤ K * s^3) ∧
        ∀ (p : costaRegularExteriorSet s) (hp : SurfaceModel.IsBoundaryPoint p)
          (α : ℝ≥0) (w : CostaPhysicalHoleWeightedSource H s hs α),
          ∃ hpfront : p.val ∈ frontier (costaPhysicalHoleDomain s),
          let z : CostaPhysicalHoleBoundary s := ⟨p.val,hpfront⟩
          let X := fun q : costaRegularExteriorSet s => D.position q.val
          let n := fun q : costaRegularExteriorSet s => D.normal q.val
          let θ := fun q : costaRegularExteriorSet s => D.theta q.val
          let u := fun q : costaRegularExteriorSet s => costaChallengeWeightedValue H s hs α w q.val
          let t := fun q : costaRegularExteriorSet s => u q / θ q
          let b := inner ℝ (n p) (X p)
          let N : ℂ := costaBoundaryMUnitConormal H s hat z
          costaChallengeTransportedEquation D X n u θ p ↔
            ∃! v : Plane,
              mvfderiv SurfaceModel X p v = X p - (b/θ p) • D.field (X p) ∧
              mvfderiv SurfaceModel t p v - t p = b/θ p ∧
              inner ℝ (X p) (mvfderiv SurfaceModel X p v) = s^2 ∧
              (show ℂ from mfderiv SurfaceModel 𝓘(ℝ, ℂ)
                (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) p v) =
                  -s • N + g z := by
  obtain ⟨K,hK,a,ha',hprofile⟩ := costa_meridian_direction_first_order H D ha
  obtain ⟨b,hb,hunique⟩ := costaChallenge_weighted_flow_time_unique_oblique H D ha
  refine ⟨K,hK,min a (min b (costaPhysicalHoleFrontierRadius H)),
    lt_min ha' (lt_min hb (costaPhysicalHoleFrontierRadius_pos H)),?_⟩
  intro s hs he hr hn
  letI := costaExteriorChartedSpace H s hs hr
  letI := costaExteriorChartedSpace_isManifold H s hs hr
  letI := costaPhysicalBoundaryChartedSpace H s hs (hn.trans_le (costaBoundaryNormalRadius_le H))
  obtain ⟨g,G,hval,hg,hG,hbound⟩ := hprofile s hs (he.trans_le (min_le_left _ _)) hr hn
  refine ⟨g,G,hg,hG,hbound,?_⟩
  intro p hp α w
  have hf : s < costaPhysicalHoleFrontierRadius H :=
    he.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hlevel := (costaRegularExterior_boundary_iff H s hs hr hf p).mp hp
  have hpos : ‖costaEuclideanTorusMap ⟨p.val,p.property.1⟩‖ = s := by
    change ‖s⁻¹ • costaEuclideanTorusMap ⟨p.val,p.property.1⟩‖ = 1 at hlevel
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)] at hlevel
    have hh := congrArg (fun x => s*x) hlevel
    simpa [← mul_assoc,hs.ne'] using hh
  have hpfront : p.val ∈ frontier (costaPhysicalHoleDomain s) := by
    rw [costaPhysicalHoleDomain_frontier_eq_sphere H s hs hf]
    exact ⟨p.property.1,hpos⟩
  refine ⟨hpfront,?_⟩
  intro z X n θ u t b' N
  have huniq := hunique s hs (he.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hr α w p hp
  constructor
  · intro ht
    obtain ⟨v,⟨hv,hscalar,hrad⟩,honly⟩ := huniq.mp ht
    have hcoord := hval p hpfront v hv
    refine ⟨v,⟨hv,hscalar,hrad,?_⟩,?_⟩
    · rw [hcoord,neg_smul]
      abel
    · intro v' hv'
      exact honly v' ⟨hv'.1,hv'.2.1,hv'.2.2.1⟩
  · rintro ⟨v,⟨hv,hscalar,hrad,_⟩,honly⟩
    apply huniq.mpr
    refine ⟨v,⟨hv,hscalar,hrad⟩,?_⟩
    intro v' hv'
    have hcoord := hval p hpfront v' hv'.1
    apply honly v'
    refine ⟨hv'.1,hv'.2.1,hv'.2.2,?_⟩
    rw [hcoord,neg_smul]
    abel

end SteklovLean.Costa
