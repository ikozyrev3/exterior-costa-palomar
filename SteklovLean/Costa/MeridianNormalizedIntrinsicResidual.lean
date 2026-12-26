module

public import SteklovLean.Costa.MeridianNormalizedSolutionResidual

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold Metric
open scoped Manifold ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false
attribute [local instance] weightedRobinSourceNormedAddCommGroup
  weightedRobinSourceNormedSpace weightedHoleTargetNormedAddCommGroup
  weightedHoleTargetNormedSpace

/-- The residual used by the intrinsic article compactness argument tends to
zero along normalized small nonlinear solutions whenever the ratio of hole
radius to source norm tends to zero. This estimate retains exact equivariance. -/
theorem costaMeridian_normalized_solution_intrinsic_residual_bound
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ η > 0, ∃ δ > 0, ∃ M ≥ 0, ∃ K > 0, ∃ B > 0,
    ∀ e : CostaSmallParameter (costaUniformSequenceCutoff H), (e : ℝ) < δ →
      ∀ hatlas : e.val < costaExteriorAtlasRadius H,
      let hε := e.property.1
      let hop := (costaUniformSequenceParameter_lt_boundaryRadius H e).trans_le
        (costaWeightedHoleBoundaryRadius_le_Robin H)
      let hnormal := hop.trans_le (costaWeightedRobinOperatorRadius_le H)
      letI := costaExteriorChartedSpace H e.val hε hatlas
      letI := costaExteriorChartedSpace_isManifold H e.val hε hatlas
      ∀ u : CostaUniformSequenceSource H α e, 0 < ‖u‖ → ‖u‖ ≤ η →
      (∀ x : costaCarrierRegularSet e.val,
        costaWeightedHoleJacobiContinuousOperator H e.val hε α u.val x.val +
          costaRegularCarrierResidual D H e.val hε α u.val x = 0) →
      (∀ p : costaRegularExteriorSet e.val, SurfaceModel.IsBoundaryPoint p →
        costaChallengeTransportedEquation D
          (fun q : costaRegularExteriorSet e.val => D.position q.val)
          (fun q : costaRegularExteriorSet e.val => D.normal q.val)
          (fun q : costaRegularExteriorSet e.val => costaChallengeWeightedValue H e.val hε α u.val q.val)
          (fun q : costaRegularExteriorSet e.val => D.theta q.val) p) →
      costaUniformIntrinsicArticleResidual H α hα e (‖u‖⁻¹ • u) ≤
        M*‖u‖ + K*(e.val/‖u‖) + B*e.val^2 := by
  obtain ⟨η,hη,δ,hδ,M,hM,K,hK,B,hB,hres⟩ :=
    costaMeridian_normalized_solution_residual_bounds H D ha α hα
  refine ⟨η,hη,δ,hδ,M,hM,K,hK,B,hB,?_⟩
  intro e heps hatlas hε hop hnormal
  letI := costaExteriorChartedSpace H e.val hε hatlas
  letI := costaExteriorChartedSpace_isManifold H e.val hε hatlas
  intro u hu0 hu hJ hR
  have htarget := (costaUniformSequenceParameter_lt_boundaryRadius H e).trans_le
    (costaWeightedHoleBoundaryRadius_le_value H)
  have hh := hres e.val hε heps e.property.2 hnormal htarget hop hatlas u.val hu0 hu hJ hR
  change ‖costaWeightedHoleJacobi H e.val hε htarget α hα (‖u‖⁻¹ • u.val)‖ +
    costaActualGTArticleRobinZData H e.val hε hop α hα (‖u‖⁻¹ • u.val) ≤ _
  have hnorm : ‖u.val‖ = ‖u‖ := rfl
  rw [hnorm] at hh
  simpa only [add_assoc] using add_le_add hh.1 hh.2

end SteklovLean.Costa
