module

public import SteklovLean.Costa.ActualGTBoundaryBallInverse
public import SteklovLean.Costa.MeridianLinearPhysicalQuadratic

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- Conditional quadratic-data pointwise bound for the actual physical Hessian on its
physical boundary ball. -/
theorem costaMeridian_linearGT_physicalHessian_boundaryBall_quadratic_data
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (K : CostaGTFlatObliqueControls) (hK : K.alpha = α) (R : ℝ) (hR : 0 < R)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ η > 0, ∃ δ > 0, ∃ M ≥ 0, ∃ A > 0,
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
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H ε hε α u t₀ K), R ≤ W.rho →
      let carrier := costaGTPhysicalArticleCarrierMap ε W.rho W.delta
        W.rho_pos W.delta_pos W.rho_eq W.delta_small
        W.gamma t₀ W.chart W.level_closed
      ∀ q ∈ ball (carrier 0) (ε*W.rho/(512*Real.pi)),
        (ε*W.rho^2) * ‖costaActualGTPhysicalHessianCarrierField H ε hε α u q‖ ≤ A*(‖u.val.1‖+M*‖u‖^2+ε) := by
  obtain ⟨η,hη,δ,hδ,M,hM,A,hA,hchart⟩ :=
    costaMeridian_linearGT_physicalHessian_quadratic_data H D ha α hα hα1 K hK R hR O
  refine ⟨η,hη,δ,hδ,M,hM,A,hA,?_⟩
  intro ε hε heps hr hcut
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu hres hbc t₀ W hRW
  let carrier := costaGTPhysicalArticleCarrierMap ε W.rho W.delta
    W.rho_pos W.delta_pos W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed
  obtain ⟨inv,hinv,hlip⟩ := costaActualGTChart_innerBoundaryBall_inverse H ε hε α K u t₀ W
  have hsub : costaGTInnerHalfSquare ⊆ costaGTOuterHalfSquare := by
    intro p hp
    rcases hp with ⟨hx,hy⟩
    constructor
    · constructor <;> linarith [hx.1,hx.2]
    · constructor <;> linarith [hy.1,hy.2]
  dsimp only
  intro q hq
  have hrq := costaActualGTChart_physicalHessian_reading_eq_carrier H ε hε α K u t₀ W
    (inv q) (hsub (hinv q hq).1)
  rw [(hinv q hq).2] at hrq
  rw [← hrq]
  exact hchart ε hε heps hr hcut u hu hres hbc t₀ W hRW (inv q) (hinv q hq).1

end SteklovLean.Costa
