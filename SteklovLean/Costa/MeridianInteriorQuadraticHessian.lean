module

public import SteklovLean.Costa.ActualGTInteriorPhysicalHessian
public import SteklovLean.Costa.MeridianJacobiResidualQuadratic

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric
open scoped NNReal
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8

/-- On separated interior balls, the true nonlinear solution's physical
Hessian is bounded by its value coordinate plus a quadratic Jacobi forcing.
The interior Schauder estimate is a premise; it is proved in `InteriorSchauder`. -/
theorem costaMeridian_separatedInterior_hessian_quadratic_data
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (I : GilbargTrudinger1983InteriorSchauder) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ s > 0, ∃ M ≥ 0, ∃ A > 0, ∀ (ε : ℝ) (hε : 0 < ε), ε < s →
      ∀ (hcut : ε < costaUniformSequenceCutoff H)
        (hr : ε < costaBoundaryNormalRadius H)
        (hεscale : ε < costaArticleScaleRadius H)
        (hερ : ε < costaWeightedSourceValueHolderRadius H),
      ∀ u : CostaPhysicalHoleWeightedSource H ε hε α, ‖u‖ ≤ s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ q : CostaPhysicalHoleCarrier ε,
        (1+η)*ε ≤ costaPhysicalHoleWeight H ε q →
        costaPhysicalHoleWeight H ε q *
          ‖costaActualGTPhysicalHessianCarrierField H ε hε α u q‖ ≤
            A * (‖u.val.1‖ + M*‖u‖^2) ∧
        HolderOnWith (Real.toNNReal
          (A*(‖u.val.1‖ + M*‖u‖^2) /
            costaPhysicalHoleWeight H ε q ^ (1+(α:ℝ)))) α
          (costaActualGTPhysicalHessianCarrierField H ε hε α u)
          (ball q ((costaActualGTInteriorJacobiBallScaleOfWeightRatio H η *
            costaPhysicalHoleWeight H ε q)/2)) := by
  obtain ⟨s,hs,M,hM,hjac⟩ :=
    costaMeridian_jacobi_norm_quadratic_of_residual_equation H D ha α hα1.le
  obtain ⟨A₁,hA₁,hpoint⟩ :=
    costaActualGTInteriorChart_step1_hessian_weighted_pointwise_bound I H α hα1.le hα hα1 η hη hη1
  obtain ⟨A₂,hA₂,hholder⟩ :=
    costaActualGTInteriorChart_step1_hessian_holder I H α hα1.le hα hα1 η hη hη1
  let A : ℝ := max A₁ A₂ + 1
  have hA : 0 < A := by dsimp [A]; linarith [le_max_left A₁ A₂]
  refine ⟨s,hs,M,hM,A,hA,?_⟩
  intro ε hε he hcut hr hεscale hερ u hu heq q hq
  have hj := hjac ε hε he hcut hr hερ u hu heq
  have hdata : 0 ≤ ‖u.val.1‖ + M*‖u‖^2 := by positivity
  have hdata' : ‖u.val.1‖ + ‖costaWeightedHoleJacobi H ε hε hερ α hα1.le u‖ ≤
      ‖u.val.1‖ + M*‖u‖^2 := by
    apply add_le_add (le_refl _)
    exact hj
  have hA₁A : A₁ ≤ A := by dsimp [A]; linarith [le_max_left A₁ A₂]
  have hA₂A : A₂ ≤ A := by dsimp [A]; linarith [le_max_right A₁ A₂]
  have hnumer₁ : A₁*(‖u.val.1‖ + ‖costaWeightedHoleJacobi H ε hε hερ α hα1.le u‖) ≤
      A*(‖u.val.1‖+M*‖u‖^2) := by
    exact (mul_le_mul_of_nonneg_left hdata' hA₁.le).trans (mul_le_mul_of_nonneg_right hA₁A hdata)
  have hnumer₂ : A₂*(‖u.val.1‖ + ‖costaWeightedHoleJacobi H ε hε hερ α hα1.le u‖) ≤
      A*(‖u.val.1‖+M*‖u‖^2) := by
    exact (mul_le_mul_of_nonneg_left hdata' hA₂.le).trans (mul_le_mul_of_nonneg_right hA₂A hdata)
  obtain ⟨chart,hsurj,hdist,hformula,hh⟩ := hholder ε hε hεscale hερ u q hq
  constructor
  · exact (hpoint ε hε hεscale hερ u q hq).trans hnumer₁
  · apply hh.mono_const
    apply Real.toNNReal_le_toNNReal
    exact div_le_div_of_nonneg_right hnumer₂ (Real.rpow_nonneg (costaPhysicalHoleWeight_pos H ε hε q).le _)

end SteklovLean.Costa
