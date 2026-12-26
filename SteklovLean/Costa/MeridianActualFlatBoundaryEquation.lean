module

public import SteklovLean.Costa.MeridianActualFlowTimeBoundaryChain
public import SteklovLean.Costa.MeridianTimeObliqueFixedBoundary

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold
open scoped Topology ContDiff Manifold NNReal RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- Exact physical free-boundary condition written as an oblique scalar
equation for the assembled source on the fixed GT boundary interval. -/
theorem costaChallenge_weighted_flow_time_flat_boundary_equation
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
          let Θ := fun a : CostaGTPlane => D.theta
            (costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart a))
          let N : ℂ := costaBoundaryMUnitConormal H s hat z
          let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound (x,0) hsq
          costaChallengeTransportedEquation D X n U θ p ↔
            ∃! v : Plane,
              mvfderiv SurfaceModel X p v = X p - (b/θ p) • D.field (X p) ∧
              (s * W.problem.solutionGradient (x,0)
                (E.symm (show ℂ from mfderiv SurfaceModel 𝓘(ℝ, ℂ)
                  (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) p v)) -
                ((s * W.problem.solution (x,0)) / θ p) *
                  fderiv ℝ Θ (x,0) (E.symm (show ℂ from mfderiv SurfaceModel 𝓘(ℝ, ℂ)
                    (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) p v)) -
                s * W.problem.solution (x,0) = b) ∧
              inner ℝ (X p) (mvfderiv SurfaceModel X p v) = s^2 ∧
              let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
                (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) p v
              V = -s • N + g z ∧ E (E.symm V) = V ∧
              E.symm V = (-s) • E.symm N + E.symm (g z) ∧
              ‖E.symm (g z)‖ ≤ (4 * Real.pi * K / W.rho) * s^2 := by
  obtain ⟨K,hK,a,ha',hoblique⟩ := costaChallenge_weighted_flow_time_oblique_fixed_boundary H D ha β Kflat
  obtain ⟨b,hb,hchain⟩ := costaActualGTChartAssembly_flow_time_boundary_chain H D ha β Kflat
  refine ⟨K,hK,min a b,lt_min ha' hb,?_⟩
  intro s hs he hr hn
  letI := costaExteriorChartedSpace H s hs hr
  letI := costaExteriorChartedSpace_isManifold H s hs hr
  letI := costaPhysicalBoundaryChartedSpace H s hs (hn.trans_le (costaBoundaryNormalRadius_le H))
  obtain ⟨g,G,hg,hG,hbound,hprofile⟩ := hoblique s hs (he.trans_le (min_le_left _ _)) hr hn
  refine ⟨g,G,hg,hG,hbound,?_⟩
  intro u t₀ W x hx
  obtain ⟨hsq,p,hp,hpoint,hpfront,hiff⟩ := hprofile u t₀ W x hx
  refine ⟨hsq,p,hp,hpoint,hpfront,?_⟩
  intro z X n θ U t b' Θ N E
  have hread := costaActualGTChartAssembly_flow_time_closed_readout H D s hs β u t₀ Kflat W (x,0) hsq p hpoint
  have hθne : θ p ≠ 0 := hread.1
  have htime : t p = (s * W.problem.solution (x,0)) / θ p := hread.2.symm
  have hmul : θ p * t p = s * W.problem.solution (x,0) := by
    rw [htime]
    field_simp
  have hscalar (v : Plane) :
      (mvfderiv SurfaceModel t p v - t p = b'/θ p) ↔
      (s * W.problem.solutionGradient (x,0)
          (E.symm (show ℂ from mfderiv SurfaceModel 𝓘(ℝ, ℂ)
            (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) p v)) -
        ((s * W.problem.solution (x,0)) / θ p) *
          fderiv ℝ Θ (x,0) (E.symm (show ℂ from mfderiv SurfaceModel 𝓘(ℝ, ℂ)
            (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) p v)) -
        s * W.problem.solution (x,0) = b') := by
    have hc := hchain s hs (he.trans_le (min_le_right _ _)) hr u t₀ W (x,0) hsq p hpfront hpoint v
    change θ p * mvfderiv SurfaceModel t p v = _ at hc
    constructor
    · intro hh
      have hh' := (eq_div_iff hθne).mp hh
      nlinarith [hc,hmul]
    · intro hh
      apply (eq_div_iff hθne).2
      nlinarith [hc,hmul]
  constructor
  · intro htransport
    obtain ⟨v,⟨hv,hscl,hrad,hrest⟩,huniq⟩ := hiff.mp htransport
    refine ⟨v,⟨hv,(hscalar v).mp hscl,hrad,hrest⟩,?_⟩
    intro v' hv'
    exact huniq v' ⟨hv'.1,(hscalar v').mpr hv'.2.1,hv'.2.2.1,hv'.2.2.2⟩
  · rintro ⟨v,⟨hv,hscl,hrad,hrest⟩,huniq⟩
    apply hiff.mpr
    refine ⟨v,⟨hv,(hscalar v).mpr hscl,hrad,hrest⟩,?_⟩
    intro v' hv'
    exact huniq v' ⟨hv'.1,(hscalar v').mp hv'.2.1,hv'.2.2.1,hv'.2.2.2⟩

end SteklovLean.Costa
