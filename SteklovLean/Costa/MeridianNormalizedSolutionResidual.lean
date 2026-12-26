module

public import SteklovLean.Costa.ActualGTRobinZContinuous
public import SteklovLean.Costa.MeridianJacobiResidualQuadratic
public import SteklovLean.Costa.MeridianRobinZSolution

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold Metric
open scoped Manifold ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- The actual normalized source of a nonzero nonlinear solution has Jacobi
and Robin residuals controlled by its original norm and by the ratio of the
hole radius to that norm. Both residuals use the real Costa carriers. -/
theorem costaMeridian_normalized_solution_residual_bounds
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ η > 0, ∃ δ > 0, ∃ M ≥ 0, ∃ K > 0, ∃ B > 0,
    ∀ ε (hε : 0 < ε), ε < δ →
      ∀ hcut : ε < costaUniformSequenceCutoff H,
      ∀ hnormal : ε < costaBoundaryNormalRadius H,
      ∀ htarget : ε < costaWeightedSourceValueHolderRadius H,
      ∀ hop : ε < costaWeightedRobinOperatorRadius H,
      ∀ hatlas : ε < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H ε hε hatlas
      letI := costaExteriorChartedSpace_isManifold H ε hε hatlas
      ∀ u : CostaPhysicalHoleWeightedSource H ε hε α, 0 < ‖u‖ → ‖u‖ ≤ η →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      (∀ p : costaRegularExteriorSet ε, SurfaceModel.IsBoundaryPoint p →
        costaChallengeTransportedEquation D
          (fun q : costaRegularExteriorSet ε => D.position q.val)
          (fun q : costaRegularExteriorSet ε => D.normal q.val)
          (fun q : costaRegularExteriorSet ε => costaChallengeWeightedValue H ε hε α u q.val)
          (fun q : costaRegularExteriorSet ε => D.theta q.val) p) →
      ‖costaWeightedHoleJacobi H ε hε htarget α hα (‖u‖⁻¹ • u)‖ ≤ M*‖u‖ ∧
      costaActualGTArticleRobinZData H ε hε hop α hα (‖u‖⁻¹ • u) ≤
        K*(ε/‖u‖) + B*ε^2 := by
  obtain ⟨s,hs,M,hM,hjac⟩ :=
    costaMeridian_jacobi_norm_quadratic_of_residual_equation H D ha α hα
  obtain ⟨K,hK,B,hB,d,hd,hrobin⟩ :=
    costaMeridian_robinZ_bound_of_transported_solution H D ha α hα
  refine ⟨s,hs,min s d,lt_min hs hd,M,hM,K,hK,B,hB,?_⟩
  intro ε hε heps hcut hnormal htarget hop hatlas
  letI := costaExteriorChartedSpace H ε hε hatlas
  letI := costaExteriorChartedSpace_isManifold H ε hε hatlas
  intro u hu0 hu hres hbc
  have hj := hjac ε hε (lt_of_lt_of_le heps (min_le_left _ _)) hcut hnormal htarget u hu hres
  have hz := hrobin ε hε (lt_of_lt_of_le heps (min_le_right _ _)) hop hatlas u hbc
  have hi : 0 ≤ ‖u‖⁻¹ := (inv_pos.mpr hu0).le
  constructor
  · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu0)]
    calc
      _ ≤ ‖u‖⁻¹ * (M*‖u‖^2) := mul_le_mul_of_nonneg_left hj hi
      _ = M*‖u‖ := by field_simp [ne_of_gt hu0] <;> ring
  · rw [costaActualGTArticleRobinZData_smul, abs_of_pos (inv_pos.mpr hu0)]
    calc
      _ ≤ ‖u‖⁻¹ * (K*ε + B*ε^2*‖u‖) := mul_le_mul_of_nonneg_left hz hi
      _ = K*(ε/‖u‖) + B*ε^2 := by field_simp [ne_of_gt hu0] <;> ring

end SteklovLean.Costa
