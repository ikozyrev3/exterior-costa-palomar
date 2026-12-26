module

public import SteklovLean.Costa.MeridianTimeActual

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold
open scoped Topology ContDiff Manifold NNReal RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The exact flow-time Robin equation has a uniquely determined oblique
vector, whose radial pairing is the square of the actual physical radius. -/
theorem costaChallenge_weighted_flow_time_unique_oblique
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s (hs : 0 < s), s < δ → ∀ hr : s < costaExteriorAtlasRadius H,
      ∀ α (w : CostaPhysicalHoleWeightedSource H s hs α),
      letI := costaExteriorChartedSpace H s hs hr
      letI := costaExteriorChartedSpace_isManifold H s hs hr
      ∀ p : costaRegularExteriorSet s, SurfaceModel.IsBoundaryPoint p →
        let X := fun q : costaRegularExteriorSet s => D.position q.val
        let n := fun q : costaRegularExteriorSet s => D.normal q.val
        let θ := fun q : costaRegularExteriorSet s => D.theta q.val
        let u := fun q : costaRegularExteriorSet s => costaChallengeWeightedValue H s hs α w q.val
        let t := fun q : costaRegularExteriorSet s => u q / θ q
        let b := inner ℝ (n p) (X p)
        costaChallengeTransportedEquation D X n u θ p ↔
          ∃! v : Plane,
            mvfderiv SurfaceModel X p v = X p - (b/θ p) • D.field (X p) ∧
            mvfderiv SurfaceModel t p v - t p = b/θ p ∧
            inner ℝ (X p) (mvfderiv SurfaceModel X p v) = s^2 := by
  obtain ⟨a,ha',htime⟩ := costaChallenge_weighted_boundary_transport_iff_flow_time H D ha
  let δ := min a (min (costaPhysicalHoleFrontierRadius H) (2*D.radius))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min ha' (lt_min (costaPhysicalHoleFrontierRadius_pos H) (mul_pos (by norm_num) D.radius_pos))
  refine ⟨δ,hδ,?_⟩
  intro s hs he hr α w
  letI := costaExteriorChartedSpace H s hs hr
  letI := costaExteriorChartedSpace_isManifold H s hs hr
  intro p hp X n θ u t b
  have ha'' : s < a := he.trans_le (min_le_left _ _)
  have hf : s < costaPhysicalHoleFrontierRadius H :=
    he.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hi : s < 2 * D.radius := he.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hx : ‖X p‖ = s := by
    have h := (costaRegularExterior_boundary_iff H s hs hr hf p).mp hp
    change ‖s⁻¹ • costaEuclideanTorusMap ⟨p.val,p.property.1⟩‖ = 1 at h
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)] at h
    unfold X
    rw [ha.1]
    change ‖costaEuclideanTorusMap ⟨p.val,p.property.1⟩‖ = s
    have h' := congrArg (fun x => s*x) h
    simpa [← mul_assoc,hs.ne'] using h'
  obtain ⟨v,⟨hv,hrad⟩,huniq⟩ := costaChallenge_meridian_direction H D ha s hs hr p
    (by rw [hx]; exact hi.le)
  have hrad' : inner ℝ (X p) (mvfderiv SurfaceModel X p v) = s^2 := hrad.trans (congrArg (fun x : ℝ => x^2) hx)
  have hcond := htime s hs ha'' hr α w p hp
  constructor
  · intro htransport
    obtain ⟨v',hv',hscalar⟩ := hcond.mp htransport
    have hrv : inner ℝ (X p) (mvfderiv SurfaceModel X p v') = ‖X p‖^2 := by
      rw [hv',← hv]
      exact hrad
    have hv'Eq : v' = v := huniq v' ⟨hv',hrv⟩
    refine ⟨v,⟨hv,?_,hrad'⟩,?_⟩
    · simpa [hv'Eq] using hscalar
    · intro v' hv'
      apply huniq v'
      exact ⟨hv'.1,hv'.2.2.trans (congrArg (fun x : ℝ => x^2) hx).symm⟩
  · rintro ⟨v',⟨hv',hscalar,_⟩,_⟩
    exact hcond.mpr ⟨v',hv',hscalar⟩

end SteklovLean.Costa
