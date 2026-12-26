module

public import SteklovLean.Costa.MeridianUniformCollarQuadratic

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- Scale-independent weighted pointwise physical-Hessian bound on the true
low-weight collar, with quadratic source data. -/
theorem costaMeridian_actualLowWeightCollar_weightedHessian_norm_quadratic_data
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ η > 0, ∃ δ > 0, ∃ M ≥ 0, ∃ A > 0,
    ∀ ε (hε : 0 < ε), ε < δ → ∀ hr : ε < costaExteriorAtlasRadius H,
      ∀ hcut : ε < costaUniformSequenceCutoff H,
      letI := costaExteriorChartedSpace H ε hε hr
      letI := costaExteriorChartedSpace_isManifold H ε hε hr
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α), ‖u‖ < η →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      (∀ p : costaRegularExteriorSet ε, SurfaceModel.IsBoundaryPoint p →
        costaChallengeTransportedEquation D
          (fun q : costaRegularExteriorSet ε => D.position q.val)
          (fun q : costaRegularExteriorSet ε => D.normal q.val)
          (fun q : costaRegularExteriorSet ε => costaChallengeWeightedValue H ε hε α u q.val)
          (fun q : costaRegularExteriorSet ε => D.theta q.val) p) →
      ∀ q : CostaPhysicalHoleCarrier ε, costaPhysicalHoleWeight H ε q ≤ (1+θ)*ε →
      costaPhysicalHoleWeight H ε q * ‖costaActualGTPhysicalHessianCarrierField H ε hε α u q‖ ≤ A*(‖u.val.1‖+M*‖u‖^2+ε) := by
  obtain ⟨ρ,c,θ,hρ,hc,hθ,η,hη,δ,hδ,M,hM,A,hA,B,hB,hcollar⟩ :=
    costaMeridian_actualLowWeightCollar_uniformHessian_quadratic_data H D ha α hα hα1 O
  let C : ℝ := (1+θ)*A/ρ^2 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨θ,hθ,η,hη,δ,hδ,M,hM,C,hC,?_⟩
  intro ε hε heps hr hcut
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu hres hbc q hq
  have hw := costaPhysicalHoleWeight_pos H ε hε q
  have hqmem : q ∈ ball q (c*costaPhysicalHoleWeight H ε q) := mem_ball_self (mul_pos hc hw)
  have hh := (hcollar ε hε heps hr hcut u hu hres hbc q hq).1 q hqmem
  have hk : 0 ≤ (1+θ)/ρ^2 := by positivity
  have hweight := mul_le_mul_of_nonneg_right hq
    (norm_nonneg (costaActualGTPhysicalHessianCarrierField H ε hε α u q))
  have hscaled := mul_le_mul_of_nonneg_left hh hk
  have hdata : 0 ≤ ‖u.val.1‖+M*‖u‖^2+ε := by positivity
  calc
    _ ≤ ((1+θ)*ε) * ‖costaActualGTPhysicalHessianCarrierField H ε hε α u q‖ := hweight
    _ = ((1+θ)/ρ^2) * ((ε*ρ^2) * ‖costaActualGTPhysicalHessianCarrierField H ε hε α u q‖) := by
      field_simp [ne_of_gt hρ]
    _ ≤ ((1+θ)/ρ^2) * (A*(‖u.val.1‖+M*‖u‖^2+ε)) := hscaled
    _ = ((1+θ)*A/ρ^2)*(‖u.val.1‖+M*‖u‖^2+ε) := by ring
    _ ≤ C*(‖u.val.1‖+M*‖u‖^2+ε) := by
      apply mul_le_mul_of_nonneg_right _ hdata
      dsimp [C]
      linarith

end SteklovLean.Costa
