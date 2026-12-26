module

public import SteklovLean.Costa.MeridianLinearGTQuadratic
public import SteklovLean.Costa.MeridianPhysicalHessianSharpHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8

/-- The actual normalized physical Hessian has a quadratic-data Hölder bound
on an assembled boundary chart, assuming the stated corrected Schauder theorem. -/
theorem costaMeridian_linearGT_physicalHessian_holder_quadratic_data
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
      HolderOnWith (Real.toNNReal (A*(‖u.val.1‖+M*‖u‖^2+ε))) α
        (fun x => (ε*W.rho^2) • costaActualGTPhysicalHessianReading H ε hε α u
          (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart x))
        costaGTInnerHalfSquare := by
  obtain ⟨η,hη,δ,hδ,M,hM,A,hA,hflat⟩ :=
    costaMeridian_linearGT_hessian_quadratic_data H D ha α hα hα1 K hK R hR O
  obtain ⟨C,e,he,hphysical⟩ :=
    costaActualGTChart_normalized_physicalHessian_holder_flatJets H α hα1.le K R hR
  let B : ℝ := (4*Real.pi)^2 + 2*(256*Real.pi)*(4*Real.pi) + (C : ℝ)
  let A' : ℝ := B*A+1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hA' : 0 < A' := by dsimp [A']; positivity
  refine ⟨η,hη,min δ e,lt_min hδ he,M,hM,A',hA',?_⟩
  intro ε hε heps hr hcut
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu hres hbc t₀ W hRW
  obtain ⟨hg,hh,hholder⟩ := hflat ε hε (lt_of_lt_of_le heps (min_le_left _ _))
    hr hcut u hu hres hbc t₀ W hRW
  let N : ℝ := ‖u.val.1‖+M*‖u‖^2+ε
  have hN : 0 ≤ N := by dsimp [N]; positivity
  let T : ℝ≥0 := Real.toNNReal (A*N)
  have hT : (T : ℝ) = A*N := Real.coe_toNNReal _ (mul_nonneg hA.le hN)
  have h := hphysical ε hε (lt_of_lt_of_le heps (min_le_right _ _)) u t₀ W hRW T
    hholder (by simpa only [hT] using hg) (by simpa only [hT] using hh)
  apply h.mono_const
  apply NNReal.coe_le_coe.mp
  simp only [norm_one, one_mul, NNReal.coe_mul, hT]
  rw [Real.coe_toNNReal _ (by positivity : 0 ≤ A*N*(4*Real.pi)^2 + A*N*2*(256*Real.pi)*(4*Real.pi))]
  rw [Real.coe_toNNReal _ (by positivity : 0 ≤ A*N*(4*Real.pi)^2 + A*N*2*(256*Real.pi)*(4*Real.pi) + (C : ℝ)*(A*N))]
  rw [Real.coe_toNNReal _ (mul_nonneg hA'.le hN)]
  change _ ≤ ((B*A+1)*N)
  dsimp [A',B]
  nlinarith only [hN]

end SteklovLean.Costa
