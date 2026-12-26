module

public import SteklovLean.Costa.FlowSaddleResidual

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric
open scoped NNReal
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000

/-- A weighted target's norm is controlled by its regular-carrier pointwise
and local Hölder bounds, including at the compactified ends by density. -/
theorem costaPhysicalHoleHolderTarget_norm_le_of_regular_bound
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (t : CostaSmallParameter (costaUniformSequenceCutoff H))
    (hr : t.val < costaBoundaryNormalRadius H)
    (v : CostaPhysicalHoleHolderTarget H t.val α) (A : ℝ) (hA : 0 ≤ A)
    (h : CostaRegularResidualBound H t.val α
      (fun x => costaPhysicalHoleHolderTargetToContinuous H t.val t.property.1 α v x.val) A) :
    ‖v‖ ≤ A := by
  let f := costaPhysicalHoleHolderTargetToContinuous H t.val t.property.1 α v
  have hb := costaRegularResidualBound_transfer H α t hr f A h
  apply (costaPhysicalHoleHolderTarget_norm_iff H t.val t.property.1 α v A hA).mpr
  refine ⟨hb.1,?_⟩
  intro p
  have hw (x : CostaPhysicalHoleCarrier t.val) :
      0 ≤ costaPhysicalHoleWeight H t.val x ^ (1+(α:ℝ)) :=
    Real.rpow_nonneg (costaPhysicalHoleWeight_pos H t.val t.property.1 x).le _
  rw [localWeightedHolderDifference_norm _ _ _ hw]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr p.property.1) _)).mpr
  exact hb.2 _ _ p.property.2.1 _ p.property.2.2

/-- For an actual solution of the nonlinear interior equation, its genuine
weighted Jacobi image is quadratic in the source norm. The statement includes
the compactified ends in the target norm and assumes no boundary equation. -/
theorem costaMeridian_jacobi_norm_quadratic_of_residual_equation
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ s > 0, ∃ M ≥ 0, ∀ (ε : ℝ) (hε : 0 < ε), ε < s →
      ∀ (hcut : ε < costaUniformSequenceCutoff H)
        (hr : ε < costaBoundaryNormalRadius H)
        (hερ : ε < costaWeightedSourceValueHolderRadius H),
      ∀ u : CostaPhysicalHoleWeightedSource H ε hε α, ‖u‖ ≤ s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ‖costaWeightedHoleJacobi H ε hε hερ α hα u‖ ≤ M * ‖u‖^2 := by
  obtain ⟨s,hs,M,hM,hglobal⟩ := costaResidual_global_pair H α D ha hα
  refine ⟨s,hs,M,hM,?_⟩
  intro ε hε he hcut hr hερ u hu heq
  let t : CostaSmallParameter (costaUniformSequenceCutoff H) := ⟨ε,hε,hcut⟩
  let J := costaWeightedHoleJacobi H ε hε hερ α hα u
  have hzero (x : costaCarrierRegularSet ε) :
      costaRegularCarrierResidual D H ε hε α (0 : CostaPhysicalHoleWeightedSource H ε hε α) x = 0 :=
    costaRegularCarrierResidual_zero D H ε hε α x
  have h0norm : ‖(0 : CostaPhysicalHoleWeightedSource H ε hε α)‖ = 0 := norm_zero (E := CostaPhysicalHoleWeightedSource H ε hε α)
  have husub : u - (0 : CostaPhysicalHoleWeightedSource H ε hε α) = u := sub_zero u
  have hres := hglobal ε hε he u 0 (by rw [h0norm, add_zero]; exact hu)
  have hval (x : costaCarrierRegularSet ε) :
      costaPhysicalHoleHolderTargetToContinuous H ε hε α J x.val =
        -costaRegularCarrierResidual D H ε hε α u x := by
    rw [show J = costaWeightedHoleJacobi H ε hε hερ α hα u from rfl,
      costaWeightedHoleJacobi_read]
    exact eq_neg_of_add_eq_zero_left (heq x)
  have hreg : CostaRegularResidualBound H ε α
      (fun x => costaPhysicalHoleHolderTargetToContinuous H ε hε α J x.val) (M*‖u‖^2) := by
    rcases hres with ⟨hp,hpair⟩
    constructor
    · intro x
      have h := hp x
      dsimp only
      rw [hval x, norm_neg]
      simpa only [costaResidualDifference, hzero, sub_zero, h0norm, husub, add_zero,
        pow_two, mul_assoc] using h
    · intro p x y hx hy
      have h := hpair p x y hx hy
      dsimp only
      rw [hval x, hval y, neg_sub_neg, norm_sub_rev]
      simpa only [costaResidualDifference, hzero, sub_zero, h0norm, husub, add_zero,
        pow_two, mul_assoc] using h
  exact costaPhysicalHoleHolderTarget_norm_le_of_regular_bound H α t hr J
    (M*‖u‖^2) (by positivity) hreg

end SteklovLean.Costa
