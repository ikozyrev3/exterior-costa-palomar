module

public import SteklovLean.Costa.ChallengeMeridianBoundary

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Filter Manifold
open scoped Topology Manifold ContDiff NNReal RealInnerProductSpace

/-- Rewriting the exact meridian boundary equation in the actual flow time
`t = u/θ` removes derivatives of θ from the scalar boundary condition. -/
theorem costaChallenge_meridian_equation_iff_flow_time
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (D : CostaBackground) (X n : M → Space) (u θ t : M → ℝ) (p : M)
    (ht : MDifferentiableAt SurfaceModel 𝓘(ℝ, ℝ) t p)
    (hθ : MDifferentiableAt SurfaceModel 𝓘(ℝ, ℝ) θ p)
    (he : ∀ q, u q = t q * θ q) (hz : θ p ≠ 0) :
    costaChallengeMeridianEquation D X n u θ p ↔
      let b := inner ℝ (n p) (X p)
      ∃ v : Plane, mvfderiv SurfaceModel X p v = X p - (b / θ p) • D.field (X p) ∧
        mvfderiv SurfaceModel t p v - t p = b / θ p := by
  have hut : u p / θ p = t p := by rw [he p]; field_simp
  unfold costaChallengeMeridianEquation
  apply exists_congr
  intro v
  have hd := costaChallenge_source_derivative u θ t p ht hθ he v
  rw [hut,he p]
  constructor
  · rintro ⟨hv,hb⟩
    refine ⟨hv,?_⟩
    apply (eq_div_iff hz).2
    nlinarith
  · rintro ⟨hv,hb⟩
    refine ⟨hv,?_⟩
    have hb' := (eq_div_iff hz).1 hb
    nlinarith

/-- On the actual physical exterior, the transported free-boundary condition
is the oblique Robin equation for the normalized flow time. -/
theorem costaChallenge_boundary_transport_iff_flow_time
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D)
    (s : ℝ) (hs : 0 < s) (hr : s < costaExteriorAtlasRadius H)
    (hf : s < costaPhysicalHoleFrontierRadius H) (hi : s < 2 * D.radius) :
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    ∀ (u t : costaRegularExteriorSet s → ℝ) (p : costaRegularExteriorSet s),
      SurfaceModel.IsBoundaryPoint p →
      MDifferentiableAt SurfaceModel 𝓘(ℝ, ℝ) t p →
      MDifferentiableAt SurfaceModel 𝓘(ℝ, ℝ) (fun q : costaRegularExteriorSet s => D.theta q.val) p →
      (∀ q, u q = t q * D.theta q.val) →
      let X := fun q : costaRegularExteriorSet s => D.position q.val
      let n := fun q : costaRegularExteriorSet s => D.normal q.val
      let θ := fun q : costaRegularExteriorSet s => D.theta q.val
      costaChallengeTransportedEquation D X n u θ p ↔
        let b := inner ℝ (n p) (X p)
        ∃ v : Plane, mvfderiv SurfaceModel X p v = X p - (b / θ p) • D.field (X p) ∧
          mvfderiv SurfaceModel t p v - t p = b / θ p := by
  letI := costaExteriorChartedSpace H s hs hr
  letI := costaExteriorChartedSpace_isManifold H s hs hr
  intro u t p hp ht hθ he X n θ
  have hreg : p.val ∈ costaRegular := by rw [costaChallenge_regular]; exact p.property.1
  have hz : θ p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (D.theta_bound _ hreg))
  exact (costaChallenge_boundary_transport_iff_meridian H D ha s hs hr hf hi u p hp).trans
    (costaChallenge_meridian_equation_iff_flow_time D X n u θ t p ht hθ he hz)

end SteklovLean.Costa
