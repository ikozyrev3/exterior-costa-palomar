module

public import SteklovLean.Costa.MeridianRobinOperator

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Manifold Bundle
open scoped Topology ContDiff Manifold Bundle NNReal
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000


attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
attribute [local instance] weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace


open CostaChallenge
open scoped RealInnerProductSpace


theorem costaMeridian_frontier_equation (H : HoffmanMeeks1985CostaEmbeddedness)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D) :
    ∃ B > 0, ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
    ∀ (hn : s < costaBoundaryNormalRadius H) (hr : s < costaExteriorAtlasRadius H),
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
    ∀ (α : ℝ≥0), α ≤ 1 →
    ∃ (P : C(CostaPhysicalHoleBoundary s,ℂ)) (Z : C(CostaPhysicalHoleBoundary s,ℝ)),
      (∀ u : CostaPhysicalHoleWeightedSource H s hs α,
        costaRobinTraceBound H s hs hn α (costaMeridianCorrection H s hs α P Z u) (B*s^3*‖u‖)) ∧
      ∀ u, (∀ z : CostaPhysicalHoleBoundary s,
        s*costaWeightedSourceBoundaryRobinReading H s hs hat α u z +
          inner ℝ (D.normal z.val) (D.position z.val) = costaMeridianCorrection H s hs α P Z u z) ↔
        ∀ p : costaRegularExteriorSet s, SurfaceModel.IsBoundaryPoint p →
          costaChallengeMeridianEquation D (fun q : costaRegularExteriorSet s => D.position q.val)
            (fun q => D.normal q.val) (fun q => costaChallengeWeightedValue H s hs α u q.val)
            (fun q => D.theta q.val) p := by
  obtain ⟨B,hB,b,hb,hL⟩ := costa_meridian_correction_operator H D ha
  obtain ⟨c,hc,hi⟩ := costaChallenge_meridian_robin_iff H D ha
  refine ⟨B,hB,min b (min c (costaPhysicalHoleFrontierRadius H)),
    lt_min hb (lt_min hc (costaPhysicalHoleFrontierRadius_pos H)),?_⟩
  intro s hs h hn hr
  let := costaExteriorChartedSpace H s hs hr
  let := costaExteriorChartedSpace_isManifold H s hs hr
  intro hat α hα
  simp only [lt_min_iff] at h
  obtain ⟨h₂,h₃,h₄⟩ := h
  obtain ⟨P,Z,hl,hval⟩ := hL s hs h₂ hr hn α hα
  refine ⟨P,Z,hl,?_⟩
  intro u
  have point (p : costaRegularExteriorSet s) (hp : SurfaceModel.IsBoundaryPoint p) :
      ∃ hq : p.val ∈ frontier (costaPhysicalHoleDomain s),
        let z : CostaPhysicalHoleBoundary s := ⟨p.val,hq⟩
        costaChallengeMeridianEquation D (fun q : costaRegularExteriorSet s => D.position q.val)
          (fun q => D.normal q.val) (fun q => costaChallengeWeightedValue H s hs α u q.val)
          (fun q => D.theta q.val) p ↔
            s*costaWeightedSourceBoundaryRobinReading H s hs hat α u z +
              inner ℝ (D.normal z.val) (D.position z.val) = costaMeridianCorrection H s hs α P Z u z := by
    obtain ⟨hq,v,hv,hiff⟩ := hi s hs h₃ hr hat h₄ p hp
    refine ⟨hq,?_⟩
    intro z
    rw [hval p hq v hv u,← eq_sub_iff_add_eq]
    exact hiff α u
  constructor
  · intro hu p hp
    obtain ⟨hq,hiff⟩ := point p hp
    exact hiff.mpr (hu ⟨p.val,hq⟩)
  · intro hu z
    let p : costaRegularExteriorSet s := ⟨z.val,
      costaPhysicalHoleDomain_frontier_subset_regular H s
        (hr.trans_le (costaExteriorAtlasRadius_le H)) z.property,
      (costaPhysicalBoundaryToHole s z).property⟩
    have hp : SurfaceModel.IsBoundaryPoint p := by
      rw [costaRegularExterior_boundary_iff H s hs hr h₄ p]
      have hz : p.val ∈ frontier (costaPhysicalHoleDomain s) := z.property
      rw [costaPhysicalHoleDomain_frontier_eq_sphere H s hs h₄] at hz
      unfold costaRegularExteriorPosition
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
      exact (congrArg (fun x : ℝ => s⁻¹*x) hz.2).trans (inv_mul_cancel₀ hs.ne')
    obtain ⟨_,hiff⟩ := point p hp
    exact hiff.mp (hu p hp)


end SteklovLean.Costa
