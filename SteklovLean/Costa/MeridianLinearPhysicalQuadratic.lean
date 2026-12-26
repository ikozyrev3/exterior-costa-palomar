module

public import SteklovLean.Costa.MeridianLinearGTQuadratic
public import SteklovLean.Costa.MeridianPhysicalHessianSharpNorm

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- The actual normalized physical Hessian on a boundary chart is controlled
by the value coordinate, quadratic interior forcing, and hole radius. -/
theorem costaMeridian_linearGT_physicalHessian_quadratic_data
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
      ∀ x ∈ costaGTInnerHalfSquare,
        (ε*W.rho^2)*‖costaActualGTPhysicalHessianReading H ε hε α u
          (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart x)‖ ≤
          A*(‖u.val.1‖+M*‖u‖^2+ε) := by
  obtain ⟨η,hη,δ,hδ,M,hM,A,hA,hflat⟩ :=
    costaMeridian_linearGT_hessian_quadratic_data H D ha α hα hα1 K hK R hR O
  obtain ⟨e,he,hphysical⟩ := costaActualGTChart_physicalHessian_le_flatJets H α hα1.le K
  let T : ℝ := (4*Real.pi)^2+8192*Real.pi^2
  let A' : ℝ := T*A+1
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hA' : 0 < A' := by dsimp [A']; positivity
  refine ⟨η,hη,min δ e,lt_min hδ he,M,hM,A',hA',?_⟩
  intro ε hε heps hr hcut
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu hres hbc t₀ W hRW x hx
  have hxo : x ∈ costaGTOuterHalfSquare := by
    rcases hx with ⟨hx,hy⟩
    constructor
    · constructor <;> linarith [hx.1,hx.2]
    · constructor <;> linarith [hy.1,hy.2]
  obtain ⟨hg,hh,hholder⟩ := hflat ε hε (lt_of_lt_of_le heps (min_le_left _ _)) hr hcut u hu hres hbc t₀ W hRW
  have hp := hphysical ε hε (lt_of_lt_of_le heps (min_le_right _ _)) u t₀ W x hxo
  let N : ℝ := ‖u.val.1‖+M*‖u‖^2+ε
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have h1 := mul_le_mul_of_nonneg_left (hh x hx) (sq_nonneg (4*Real.pi))
  have h2 := mul_le_mul_of_nonneg_left (hg x hx) (show 0 ≤ (8192:ℝ)*Real.pi^2 by positivity)
  calc
    _ ≤ (4*Real.pi)^2*‖W.problem.solutionHessian x‖ +
        (8192*Real.pi^2)*‖W.problem.solutionGradient x‖ := hp
    _ ≤ (4*Real.pi)^2*(A*N) + (8192*Real.pi^2)*(A*N) := add_le_add h1 h2
    _ = (T*A)*N := by dsimp only [T]; ring
    _ ≤ A'*N := mul_le_mul_of_nonneg_right (by dsimp [A']; linarith) hN

end SteklovLean.Costa
