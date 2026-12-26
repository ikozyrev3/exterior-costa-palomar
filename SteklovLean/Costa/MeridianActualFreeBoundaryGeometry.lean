module

public import SteklovLean.Costa.FlowBoundaryRadialSolution
public import SteklovLean.Costa.FlowClosedTrace
public import SteklovLean.Costa.MeridianCorrectedInteriorGeometry
public import SteklovLean.Costa.MeridianNonlinearUniformBound

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Set Manifold
open scoped Topology ContDiff NNReal Manifold
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false
attribute [local instance] weightedRobinSourceNormedAddCommGroup
  weightedRobinSourceNormedSpace weightedHoleTargetNormedAddCommGroup
  weightedHoleTargetNormedSpace

/-- Every sufficiently small existing equivariant nonlinear solution gives
an actual C² closed exterior embedding with smooth minimal interior and radial
boundary tangent. The mean-curvature trace extends as zero to the boundary. -/
theorem costaMeridian_actual_solution_C2_free_boundary_geometry
    (N : CostaNoEquivariantKernel) (H : HoffmanMeeks1985CostaEmbeddedness)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (I : GilbargTrudinger1983InteriorSchauder) :
    ∃ η > 0, ∃ δ > 0, δ ≤ costaExteriorAtlasRadius H ∧
      ∀ e : CostaSmallParameter (costaUniformSequenceCutoff H),
      ∀ he : (e : ℝ) < δ, ∀ hr : e.val < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H e.val e.property.1 hr
      letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
      ∀ u : CostaUniformSequenceSource H α e, ‖u‖ < η →
      (∀ x : costaCarrierRegularSet e.val,
        costaWeightedHoleJacobiContinuousOperator H e.val e.property.1 α u.val x.val +
          costaRegularCarrierResidual D H e.val e.property.1 α u.val x = 0) →
      (∀ p : costaRegularExteriorSet e.val, SurfaceModel.IsBoundaryPoint p →
        costaChallengeTransportedEquation D
          (fun q : costaRegularExteriorSet e.val => D.position q.val)
          (fun q : costaRegularExteriorSet e.val => D.normal q.val)
          (fun q : costaRegularExteriorSet e.val =>
            costaChallengeWeightedValue H e.val e.property.1 α u.val q.val)
          (fun q : costaRegularExteriorSet e.val => D.theta q.val) p) →
      let X := costaChallengeWeightedSurface H e.val e.property.1 α u.val D ∘
        costaRegularExteriorHomeomorph H e.val (hr.trans_le (costaExteriorAtlasRadius_le H))
      Topology.IsClosedEmbedding X ∧
      ContMDiff SurfaceModel 𝓘(ℝ, Space) 2 X ∧
      (∀ p, Function.Injective (mvfderiv SurfaceModel X p)) ∧
      (∀ p, 1 ≤ ‖X p‖) ∧ (∀ p, ‖X p‖ = 1 ↔ SurfaceModel.IsBoundaryPoint p) ∧
      (∀ c ∈ IsManifold.maximalAtlas SurfaceModel ∞ (costaRegularExteriorSet e.val),
        ∀ p ∈ c.source,
          parametricMeanCurvatureTraceNumerator (X ∘ (c.extend SurfaceModel).symm)
            (c.extend SurfaceModel).target (c.extend SurfaceModel p) = 0 ∧
          (SurfaceModel.IsInteriorPoint p →
            ContDiffAt ℝ ∞ (X ∘ (c.extend SurfaceModel).symm) (c.extend SurfaceModel p))) ∧
      ∀ p, SurfaceModel.IsBoundaryPoint p → X p ∈ Set.range (mvfderiv SurfaceModel X p) := by
  obtain ⟨η0,hη0,δ0,hδ0,hδatlas,C,hC,hbound⟩ :=
    costaMeridian_actual_nonlinear_solution_uniform_bound N H D ha α hα hα1 O I
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  obtain ⟨s,δ1,hs,hδ1,hinterior⟩ :=
    costaMeridian_actual_solution_interior_smooth_minimal D ha H O α hα hα1'
  obtain ⟨δ2,hδ2,hemb⟩ := costaWeighted_closed_embedding_boundary D ha H C hC
  obtain ⟨δ3,hδ3,hrad⟩ := costaWeighted_boundary_radial_of_meridian D ha H
  obtain ⟨δ4,hδ4,hC2⟩ := costaChallengeWeightedSurface_two D ha H
  obtain ⟨δ5,hδ5,hinj⟩ := costaChallengeWeightedSurface_mfderiv_injective D ha H
  let η := min η0 s
  let δ := min δ0 (min δ1 (min δ2 (min δ3 (min δ4 (min δ5
    (min (costaPhysicalHoleFrontierRadius H) (2 * D.radius)))))))
  have hη : 0 < η := lt_min hη0 hs
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min hδ0 (lt_min hδ1 (lt_min hδ2 (lt_min hδ3 (lt_min hδ4
      (lt_min hδ5 (lt_min (costaPhysicalHoleFrontierRadius_pos H)
        (mul_pos (by norm_num) D.radius_pos)))))))
  have hd0 : δ ≤ δ0 := min_le_left _ _
  have hd1 : δ ≤ δ1 := (min_le_right _ _).trans (min_le_left _ _)
  have hd2 : δ ≤ δ2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 : δ ≤ δ3 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hd4 : δ ≤ δ4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hd5 : δ ≤ δ5 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hdf : δ ≤ costaPhysicalHoleFrontierRadius H := by dsimp [δ]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))
  have hdr : δ ≤ 2 * D.radius := by dsimp [δ]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))))
  refine ⟨η,hη,δ,hδ,hd0.trans hδatlas,?_⟩
  intro e he hr
  letI := costaExteriorChartedSpace H e.val e.property.1 hr
  letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
  intro u hu heq hbc X
  have hnorm := hbound e (he.trans_le hd0) hr u (hu.trans_le (min_le_left _ _)) heq hbc
  have hmeridian : ∀ p : costaRegularExteriorSet e.val, SurfaceModel.IsBoundaryPoint p →
      costaChallengeMeridianEquation D (fun q : costaRegularExteriorSet e.val => D.position q.val)
        (fun q => D.normal q.val) (fun q => costaChallengeWeightedValue H e.val e.property.1 α u.val q.val)
        (fun q => D.theta q.val) p := by
    intro p hp
    exact (costaChallenge_boundary_transport_iff_meridian H D ha e.val e.property.1 hr
      (he.trans_le hdf) (he.trans_le hdr) _ p hp).mp (hbc p hp)
  obtain ⟨hclosed,hext,hsphere⟩ := hemb e.val e.property.1 (he.trans_le hd2) hr α u.val hnorm
  have hreg := hC2 e.val e.property.1 (he.trans_le hd4) hr α u.val
  have hinc := hinj e.val e.property.1 (he.trans_le hd5) hr α u.val
  have hradial := hrad e.val e.property.1 (he.trans_le hd3) hr α u.val hmeridian
  have hinter := hinterior e.val e.property.1 (he.trans_le hd1) hr u.val
    (hu.trans_le (min_le_right _ _)) heq
  refine ⟨hclosed,hreg,hinc,hext,hsphere,?_,hradial⟩
  intro c hc p hp
  have htrace := costaClosed_chart_trace _ hreg hinc c hc
    (fun p hp hi => (hinter c hc p hp hi).2)
  exact ⟨htrace p hp,fun hi => (hinter c hc p hp hi).1⟩

end SteklovLean.Costa
