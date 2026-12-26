module

public import SteklovLean.Costa.ActualGTBoundaryHessianCover
public import SteklovLean.Costa.MeridianInteriorQuadraticHessian

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric
open scoped NNReal
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8

/-- The separated interior Schauder estimate controls exact article weighted
Hessian pairs with a quadratic nonlinear forcing term. -/
theorem costaMeridian_separatedInterior_weightedHessianPair_quadratic_data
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
        ∀ p : LocalWeightedHolderPairs (CostaPhysicalHoleCarrier ε)
          (fun z => costaPhysicalHoleWeight H ε z / (8*Real.pi)),
        p.val.1 = q →
        p.val.2.1 ∈ ball q ((costaActualGTInteriorJacobiBallScaleOfWeightRatio H η *
          costaPhysicalHoleWeight H ε q)/2) →
        p.val.2.2 ∈ ball q ((costaActualGTInteriorJacobiBallScaleOfWeightRatio H η *
          costaPhysicalHoleWeight H ε q)/2) →
        ‖localWeightedHolderDifference α
          (fun z => costaPhysicalHoleWeight H ε z ^ (1+(α:ℝ)))
          (fun z => costaPhysicalHoleWeight H ε z / (8*Real.pi))
          (costaActualGTPhysicalHessianCarrierField H ε hε α u) p‖ ≤
        A*(‖u.val.1‖+M*‖u‖^2) := by
  obtain ⟨s,hs,M,hM,A,hA,hinterior⟩ :=
    costaMeridian_separatedInterior_hessian_quadratic_data H D ha α hα hα1 I η hη hη1
  refine ⟨s,hs,M,hM,A,hA,?_⟩
  intro ε hε he hcut hr hεscale hερ u hu heq q hq p hp hx hy
  have hh := (hinterior ε hε he hcut hr hεscale hερ u hu heq q hq).2
  let w := costaPhysicalHoleWeight H ε q
  let r := costaActualGTInteriorJacobiBallScaleOfWeightRatio H η / 2
  let N := A*(‖u.val.1‖+M*‖u‖^2)
  have hw : 0 < w := costaPhysicalHoleWeight_pos H ε hε q
  have hn : 0 ≤ N := by dsimp [N]; positivity
  have hpw : 0 < w^(1+(α:ℝ)) := Real.rpow_pos_of_pos hw _
  have hqball : ball q (r*w) =
      ball q ((costaActualGTInteriorJacobiBallScaleOfWeightRatio H η*w)/2) := by
    congr 1
    dsimp [r]
    ring
  have hholder : HolderOnWith (Real.toNNReal (N/w^(1+(α:ℝ)))) α
      (costaActualGTPhysicalHessianCarrierField H ε hε α u) (ball q (r*w)) := by
    rw [hqball]
    exact hh
  have hb := costaActualGTPhysicalHessian_holder_ball_controls_weighted_pair H ε hε α u q r
    (Real.toNNReal (N/w^(1+(α:ℝ)))) hholder p hp (by rwa [hqball]) (by rwa [hqball])
  have hcoeff : (Real.toNNReal (N/w^(1+(α:ℝ))) : ℝ) = N/w^(1+(α:ℝ)) :=
    Real.coe_toNNReal _ (div_nonneg hn hpw.le)
  rw [hcoeff, div_mul_cancel₀ N (ne_of_gt hpw)] at hb
  exact hb

end SteklovLean.Costa
