module

public import SteklovLean.Costa.MeridianTimeBoundary

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Filter Manifold
open scoped Topology Manifold ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000

/-- For the actual weighted source, its C² closed regularity and the positive
smooth normal speed supply all differentiability and factorization conditions
in the exact Robin equation for the flow time. -/
theorem costaChallenge_weighted_boundary_transport_iff_flow_time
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
        costaChallengeTransportedEquation D X n u θ p ↔
          let b := inner ℝ (n p) (X p)
          ∃ v : Plane, mvfderiv SurfaceModel X p v = X p - (b / θ p) • D.field (X p) ∧
            mvfderiv SurfaceModel t p v - t p = b / θ p := by
  obtain ⟨ρ,hρ,hρfront,hsource⟩ := costaChallengeWeightedValue_closed_two H
  refine ⟨min ρ (2*D.radius),lt_min hρ (mul_pos (by norm_num) D.radius_pos),?_⟩
  intro s hs hsmall hr α w
  letI := costaExteriorChartedSpace H s hs hr
  letI := costaExteriorChartedSpace_isManifold H s hs hr
  intro p hp X n θ u t
  have hsρ : s < ρ := hsmall.trans_le (min_le_left _ _)
  have hsfront : s < costaPhysicalHoleFrontierRadius H := hsρ.trans_le hρfront
  have hsinner : s < 2*D.radius := hsmall.trans_le (min_le_right _ _)
  have hsource' := (hsource s hs hsρ α w).comp_contMDiff
    ((costaChallenge_exterior_inclusion_smooth H s hr hs).of_le
      (show (2 : WithTop ℕ∞) ≤ ∞ by norm_num)) (fun q => q.property.2)
  have hu : MDifferentiableAt SurfaceModel 𝓘(ℝ, ℝ) u p :=
    (hsource' p).mdifferentiableAt (by norm_num)
  have hreg (q : costaRegularExteriorSet s) : q.val ∈ costaRegular := by
    rw [costaChallenge_regular]
    exact q.property.1
  have htheta_ne (q : costaRegularExteriorSet s) : θ q ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (D.theta_bound _ (hreg q)))
  have hn : costaTorusPosition p.val ≠ 0 := norm_pos_iff.mp (hs.trans_le
    (costaRegularExteriorHomeomorph H s (hr.trans_le (costaExteriorAtlasRadius_le H)) p).property)
  have htheta := (costaChallenge_theta_smooth D ha p.val p.property.1 hn).comp p
    (costaChallenge_exterior_inclusion_smooth H s hr hs p)
  have hθ : MDifferentiableAt SurfaceModel 𝓘(ℝ, ℝ) θ p :=
    htheta.mdifferentiableAt (by simp)
  have ht : MDifferentiableAt SurfaceModel 𝓘(ℝ, ℝ) t p := hu.div hθ (htheta_ne p)
  have he (q : costaRegularExteriorSet s) : u q = t q * θ q := by
    dsimp [t]
    exact (div_mul_cancel₀ _ (htheta_ne q)).symm
  exact costaChallenge_boundary_transport_iff_flow_time H D ha s hs hr hsfront hsinner u t p hp ht hθ he

end SteklovLean.Costa
