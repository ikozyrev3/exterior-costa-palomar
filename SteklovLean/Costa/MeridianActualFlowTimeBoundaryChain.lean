module

public import SteklovLean.Costa.MeridianActualFlowTimeReadout
public import SteklovLean.Costa.MeridianActualSourceBoundaryChain
public import SteklovLean.Costa.MeridianActualThetaBoundaryChain

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- Exact boundary chain rule for the true flow time u/θ on the actual
assembled GT chart. No boundary extension of the weighted source is used. -/
theorem costaActualGTChartAssembly_flow_time_boundary_chain
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (harticle : costaChallengeIsArticleBackground D)
    (α : ℝ≥0) (K : CostaGTFlatObliqueControls) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ → ∀ hr : s < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H s hs hr
      letI := costaExteriorChartedSpace_isManifold H s hs hr
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H s hs α u t₀ K)
        (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare)
        (p : costaRegularExteriorSet s), p.val ∈ frontier (costaPhysicalHoleDomain s) →
        p.val = costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart a) →
        ∀ v : Plane,
          let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
            (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) p v
          let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
          let θ := fun q : costaRegularExteriorSet s => D.theta q.val
          let U := fun q : costaRegularExteriorSet s => costaChallengeWeightedValue H s hs α u q.val
          let t := fun q : costaRegularExteriorSet s => U q / θ q
          let Θ := fun z : CostaGTPlane => D.theta
            (costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z))
          θ p * mvfderiv SurfaceModel t p v =
            s * W.problem.solutionGradient a (E.symm V) -
              ((s * W.problem.solution a) / θ p) * fderiv ℝ Θ a (E.symm V) := by
  obtain ⟨a,ha,_,hsource⟩ := costaChallengeWeightedValue_closed_two H
  obtain ⟨b,hb,hchain⟩ := costaActualGTChartAssembly_source_boundary_chain H α K
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro s hs he hr
  letI := costaExteriorChartedSpace H s hs hr
  letI := costaExteriorChartedSpace_isManifold H s hs hr
  intro u t₀ W z hz p hp hpoint v V E θ U t Θ
  have hsA : s < a := he.trans_le (min_le_left _ _)
  have hsB : s < b := he.trans_le (min_le_right _ _)
  have hsource' := (hsource s hs hsA α u).comp_contMDiff
    ((costaChallenge_exterior_inclusion_smooth H s hr hs).of_le
      (show (2 : WithTop ℕ∞) ≤ ∞ by norm_num)) (fun q => q.property.2)
  have hU : MDifferentiableAt SurfaceModel 𝓘(ℝ, ℝ) U p :=
    (hsource' p).mdifferentiableAt (by norm_num)
  have hreg (q : costaRegularExteriorSet s) : q.val ∈ costaRegular := by
    rw [costaChallenge_regular]; exact q.property.1
  have hθne (q : costaRegularExteriorSet s) : θ q ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (D.theta_bound _ (hreg q)))
  have hn : costaTorusPosition p.val ≠ 0 := norm_pos_iff.mp (hs.trans_le
    (costaRegularExteriorHomeomorph H s (hr.trans_le (costaExteriorAtlasRadius_le H)) p).property)
  have hθsmooth := (costaChallenge_theta_smooth D harticle p.val p.property.1 hn).comp p
    (costaChallenge_exterior_inclusion_smooth H s hr hs p)
  have hθ : MDifferentiableAt SurfaceModel 𝓘(ℝ, ℝ) θ p := hθsmooth.mdifferentiableAt (by simp)
  have ht : MDifferentiableAt SurfaceModel 𝓘(ℝ, ℝ) t p := hU.div hθ (hθne p)
  have hfactor (q : costaRegularExteriorSet s) : U q = t q * θ q := by
    dsimp [t]; exact (div_mul_cancel₀ _ (hθne q)).symm
  have hderiv := costaChallenge_source_derivative U θ t p ht hθ hfactor v
  have hUchain := hchain s hs hsB hr u t₀ W z hz p hp hpoint v
  have hθchain := costaActualGTChartAssembly_theta_boundary_chain H D harticle s hs hr α u t₀ K W z hz p hpoint v
  have hread := (costaActualGTChartAssembly_flow_time_closed_readout H D s hs α u t₀ K W z hz p hpoint).2
  change (s * W.problem.solution z) / θ p = t p at hread
  rw [hUchain,hθchain,← hread] at hderiv
  exact hderiv.symm

end SteklovLean.Costa
