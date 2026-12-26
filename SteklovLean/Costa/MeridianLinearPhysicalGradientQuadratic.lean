module

public import SteklovLean.Costa.MeridianChartGradientBound
public import SteklovLean.Costa.MeridianLinearGTQuadratic
public import SteklovLean.Costa.MeridianPhysicalGradientSharpHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- The actual physical source gradient on an assembled boundary chart is
controlled by the value coordinate, quadratic interior forcing and hole radius. -/
theorem costaMeridian_linearGT_physicalGradient_quadratic_data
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
      ∀ x ∈ costaGTInnerHalfSquare, ‖u.val.2.1 (carrier x)‖ ≤
        A*(‖u.val.1‖+M*‖u‖^2+ε) := by
  obtain ⟨η,hη,δ,hδ,M,hM,A,hA,hflat⟩ :=
    costaMeridian_linearGT_hessian_quadratic_data H D ha α hα hα1 K hK R hR O
  let A' : ℝ := (4*Real.pi/R)*A+1
  have hA' : 0 < A' := by dsimp [A']; positivity
  refine ⟨η,hη,δ,hδ,M,hM,A',hA',?_⟩
  intro ε hε heps hr hcut
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu hres hbc t₀ W hRW
  obtain ⟨hg,hh,_⟩ := hflat ε hε heps hr hcut u hu hres hbc t₀ W hRW
  let N : ℝ := ‖u.val.1‖+M*‖u‖^2+ε
  have hN : 0 ≤ N := by dsimp [N]; positivity
  let T : ℝ≥0 := Real.toNNReal (A*N)
  have hT : (T : ℝ) = A*N := Real.coe_toNNReal _ (mul_nonneg hA.le hN)
  obtain ⟨G,hGspec,hGbound,_⟩ :=
    costaActualGTChart_physicalGradient_holder_of_flatJets H α hα1.le K ε hε u t₀ W T
      (by simpa only [hT] using hg) (by simpa only [hT] using hh)
  dsimp only
  intro x hx
  have hxo : x ∈ costaGTOuterHalfSquare := by
    rcases hx with ⟨hx,hy⟩
    constructor <;> constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have hEq : G x = u.val.2.1 (costaGTPhysicalArticleCarrierMap ε W.rho W.delta
      W.rho_pos W.delta_pos W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed x) := by
    rw [hGspec x hxo,costaActualGTChart_physicalGradient_eq_source H α K ε hε u t₀ W x hxo]
    simp only [costaGTPhysicalArticleCarrierMap, dite_eq_left hxo]
    rfl
  have hrho : 4*Real.pi/W.rho ≤ 4*Real.pi/R :=
    div_le_div_of_nonneg_left (by positivity) hR hRW
  have hp := hGbound x hx
  rw [hEq,hT] at hp
  calc
    _ ≤ (4*Real.pi/W.rho)*(A*N) := hp
    _ ≤ (4*Real.pi/R)*(A*N) := mul_le_mul_of_nonneg_right hrho (mul_nonneg hA.le hN)
    _ ≤ A'*N := by dsimp [A']; nlinarith only [hN]

end SteklovLean.Costa
