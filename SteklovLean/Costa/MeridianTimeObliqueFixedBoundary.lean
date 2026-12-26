module

public import SteklovLean.Costa.MeridianActualChartFrontier
public import SteklovLean.Costa.MeridianTimeObliqueFlatten

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold
open scoped Topology ContDiff Manifold NNReal RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- On every point of the fixed GT boundary interval, the exact flow-time
oblique direction is the inverse physical-chart differential of the actual
physical direction, with a quantitatively controlled conormal correction. -/
theorem costaChallenge_weighted_flow_time_oblique_fixed_boundary
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (β : ℝ≥0) (Kflat : CostaGTFlatObliqueControls) :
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
        ∀ (u : CostaPhysicalHoleWeightedSource H s hs β) (t₀ : ℝ)
          (W : CostaActualGTChartAssembly H s hs β u t₀ Kflat)
          (x : ℝ), x ∈ costaGTBoundaryInterval →
          ∃ hsq : (x,0) ∈ costaGTOuterHalfSquare,
          ∃ p : costaRegularExteriorSet s, SurfaceModel.IsBoundaryPoint p ∧
            p.val = costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart (x,0)) ∧
          ∃ hpfront : p.val ∈ frontier (costaPhysicalHoleDomain s),
          let z : CostaPhysicalHoleBoundary s := ⟨p.val,hpfront⟩
          let X := fun q : costaRegularExteriorSet s => D.position q.val
          let n := fun q : costaRegularExteriorSet s => D.normal q.val
          let θ := fun q : costaRegularExteriorSet s => D.theta q.val
          let U := fun q : costaRegularExteriorSet s => costaChallengeWeightedValue H s hs β u q.val
          let t := fun q : costaRegularExteriorSet s => U q / θ q
          let b := inner ℝ (n p) (X p)
          let N : ℂ := costaBoundaryMUnitConormal H s hat z
          let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound (x,0) hsq
          costaChallengeTransportedEquation D X n U θ p ↔
            ∃! v : Plane,
              mvfderiv SurfaceModel X p v = X p - (b/θ p) • D.field (X p) ∧
              mvfderiv SurfaceModel t p v - t p = b/θ p ∧
              inner ℝ (X p) (mvfderiv SurfaceModel X p v) = s^2 ∧
              let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
                (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) p v
              V = -s • N + g z ∧ E (E.symm V) = V ∧
              E.symm V = (-s) • E.symm N + E.symm (g z) ∧
              ‖E.symm (g z)‖ ≤ (4 * Real.pi * K / W.rho) * s^2 := by
  obtain ⟨K,hK,a,ha',hoblique⟩ := costaChallenge_weighted_flow_time_oblique_assembled_flat H D ha β Kflat
  obtain ⟨b,hb,hfront⟩ := costaActualGTChartAssembly_boundary_points H β Kflat
  refine ⟨K,hK,min a b,lt_min ha' hb,?_⟩
  intro s hs he hr hn
  letI := costaExteriorChartedSpace H s hs hr
  letI := costaExteriorChartedSpace_isManifold H s hs hr
  letI := costaPhysicalBoundaryChartedSpace H s hs (hn.trans_le (costaBoundaryNormalRadius_le H))
  obtain ⟨g,G,hg,hG,hbound,hprofile⟩ := hoblique s hs (he.trans_le (min_le_left _ _)) hr hn
  refine ⟨g,G,hg,hG,hbound,?_⟩
  intro u t₀ W x hx
  obtain ⟨hsq,p,hp,hpoint⟩ := hfront s hs (he.trans_le (min_le_right _ _)) hr u t₀ W x hx
  obtain ⟨hpfront,hiff⟩ := hprofile p hp β u u t₀ W (x,0) hsq hpoint
  exact ⟨hsq,p,hp,hpoint,hpfront,hiff⟩

end SteklovLean.Costa
