module

public import SteklovLean.Costa.ActualGTSourceHolder

@[expose] public section

set_option maxHeartbeats 3000000

/-! C⁰,α control of the actual flattened Jacobi forcing by the full weighted
Jacobi target norm. -/

noncomputable section
namespace SteklovLean.Costa

open Set Metric
open scoped NNReal Topology

/-- The exact actual GT forcing has a uniform supremum bound by the norm of
the full weighted Jacobi target. The article weight lower bound cancels the
`epsilon` in the physical equation scale. -/
theorem costaGTActualJacobiEquationSource_weightedTarget_sup_bound
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε ρ δ : ℝ)
    (hε : 0 < ε) (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8) (hδ : 0 < δ)
    (hρeq : ρ = 16 * δ) (hδsmall : δ ≤ 1 / 128)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : ‖deriv γ t₀‖ ≤ 2)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x))
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (p : CostaGTPlane) :
    ‖costaGTActualJacobiEquationSource hHM ε ρ δ hε hρ hδ hρeq hδsmall
        γ t₀ c hclosed α u p‖ ≤
      (1 / (16 * Real.pi ^ 2)) *
        ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖ := by
  let carrier := costaGTPhysicalArticleCarrierMap ε ρ δ hρ hδ hρeq hδsmall
    γ t₀ c hclosed p
  let J := costaWeightedHoleJacobiContinuousOperator hHM ε hε α u
  let target := costaWeightedHoleJacobi hHM ε hε hερ α hα u
  let speed : ℝ := ‖deriv γ t₀‖
  let scale : ℝ := (ρ * speed) ^ 2 * ((ε / Real.pi) ^ 2 / ε)
  let D : ℝ := (ρ * speed) ^ 2 / Real.pi ^ 2
  have hfront : ε < costaPhysicalHoleFrontierRadius hHM :=
    lt_of_lt_of_le hερ (costa_exists_real_physical_boundary_normal_forms hHM).choose_spec.2.1
  have hεscale : ε < costaArticleScaleRadius hHM :=
    hfront.trans_le (costaPhysicalHoleFrontierRadius_le hHM)
  have hweightLower : ε ≤ costaPhysicalHoleWeight hHM ε carrier :=
    costaPhysicalHoleWeight_lower_bound hHM ε hεscale carrier
  have htargetPoint :
      costaPhysicalHoleWeight hHM ε carrier * ‖J carrier‖ ≤ ‖target‖ := by
    have hnorm := (costaPhysicalHoleHolderTarget_norm_iff hHM ε hε α target
      ‖target‖ (norm_nonneg target)).1 le_rfl
    have hpoint := hnorm.1 carrier
    have hread := costaWeightedHoleJacobi_read hHM ε hε hερ α hα u
    rw [hread] at hpoint
    simpa only [J, target] using hpoint
  have hεJ : ε * ‖J carrier‖ ≤ ‖target‖ := by
    calc
      ε * ‖J carrier‖ ≤ costaPhysicalHoleWeight hHM ε carrier * ‖J carrier‖ :=
        mul_le_mul_of_nonneg_right hweightLower (norm_nonneg _)
      _ ≤ ‖target‖ := htargetPoint
  have hρspeedNonneg : 0 ≤ ρ * speed := by dsimp [speed]; positivity
  have hρspeedUpper : ρ * speed ≤ 1 / 4 := by
    dsimp [speed]
    calc
      ρ * ‖deriv γ t₀‖ ≤ (1 / 8) * 2 :=
        mul_le_mul hρle hspeed (by norm_num) (by positivity)
      _ = 1 / 4 := by norm_num
  have hρspeedSq : (ρ * speed) ^ 2 ≤ 1 / 16 := by
    nlinarith [sq_nonneg (1 / 4 - ρ * speed)]
  have hDNonneg : 0 ≤ D := by dsimp [D]; positivity
  have hD : D ≤ 1 / (16 * Real.pi ^ 2) := by
    dsimp [D]
    calc
      (ρ * speed) ^ 2 / Real.pi ^ 2 ≤ (1 / 16) / Real.pi ^ 2 :=
        div_le_div_of_nonneg_right hρspeedSq (by positivity)
      _ = 1 / (16 * Real.pi ^ 2) := by ring
  have hscaleNonneg : 0 ≤ scale := by dsimp [scale]; positivity
  have hscaleIdentity : scale * ‖J carrier‖ = D * (ε * ‖J carrier‖) := by
    dsimp [scale, D]
    field_simp [ne_of_gt hε, ne_of_gt Real.pi_pos]
  have hsourceNorm : ‖scale * J carrier‖ ≤
      (1 / (16 * Real.pi ^ 2)) * ‖target‖ := by
    have hmulNorm : ‖scale * J carrier‖ = scale * ‖J carrier‖ := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hscaleNonneg]
    calc
      ‖scale * J carrier‖ = scale * ‖J carrier‖ := hmulNorm
      _ = D * (ε * ‖J carrier‖) := hscaleIdentity
      _ ≤ D * ‖target‖ := mul_le_mul_of_nonneg_left hεJ hDNonneg
      _ ≤ (1 / (16 * Real.pi ^ 2)) * ‖target‖ :=
        mul_le_mul_of_nonneg_right hD (norm_nonneg _)
  change ‖scale * J carrier‖ ≤ _
  simpa only [costaGTActualJacobiEquationSource, carrier, J, scale] using hsourceNorm

/-- The full actual GT forcing has a uniform Holder seminorm and supremum
bound, both controlled by the norm of the article's weighted Jacobi target.
All physical-side, chart, and carrier hypotheses remain explicit. -/
theorem costaGTActualJacobiEquationSource_weightedTarget_C0alpha
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε ρ δ : ℝ)
    (hε : 0 < ε) (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8) (hδ : 0 < δ)
    (hρeq : ρ = 16 * δ) (hδsmall : δ ≤ 1 / 128)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : ‖deriv γ t₀‖ ≤ 2)
    (hgraphSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv c.graphFunction x‖ ≤ 1)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x))
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    let T := ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖
    let C := 1 / (16 * Real.pi ^ 2) +
      (1 / (16 * Real.pi ^ 2)) * (3 / (2 * Real.pi)) ^ (α : ℝ)
    HolderOnWith (Real.toNNReal (C * T)) α
      (costaGTActualJacobiEquationSource hHM ε ρ δ hε hρ hδ hρeq hδsmall
        γ t₀ c hclosed α u) costaGTOuterHalfSquare ∧
    ∀ p ∈ costaGTOuterHalfSquare,
      ‖costaGTActualJacobiEquationSource hHM ε ρ δ hε hρ hδ hρeq hδsmall
        γ t₀ c hclosed α u p‖ ≤ C * T := by
  let T : ℝ := ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖
  let S : ℝ := 1 / (16 * Real.pi ^ 2)
  let H : ℝ := S * (3 / (2 * Real.pi)) ^ (α : ℝ)
  let C : ℝ := S + H
  change HolderOnWith (Real.toNNReal (C * T)) α
      (costaGTActualJacobiEquationSource hHM ε ρ δ hε hρ hδ hρeq hδsmall
        γ t₀ c hclosed α u) costaGTOuterHalfSquare ∧
    ∀ p ∈ costaGTOuterHalfSquare,
      ‖costaGTActualJacobiEquationSource hHM ε ρ δ hε hρ hδ hρeq hδsmall
        γ t₀ c hclosed α u p‖ ≤ C * T
  have hHnonneg : 0 ≤ H := by dsimp [H, S]; positivity
  have hSnonneg : 0 ≤ S := by dsimp [S]; positivity
  have hTnonneg : 0 ≤ T := norm_nonneg _
  have hHolder := costaGTActualJacobiEquationSource_weightedTarget_holderOn
    hHM ε ρ δ hε hρ hρle hδ hρeq hδsmall hερ γ t₀ c hspeed hgraphSlope
    hclosed α hα u
  have hHolderConst : Real.toNNReal (H * T) ≤ Real.toNNReal (C * T) := by
    apply Real.toNNReal_le_toNNReal
    dsimp [C]
    rw [add_mul]
    exact le_add_of_nonneg_left (mul_nonneg hSnonneg hTnonneg)
  refine ⟨hHolder.mono_const hHolderConst, ?_⟩
  intro p hp
  have hsup := costaGTActualJacobiEquationSource_weightedTarget_sup_bound
    hHM ε ρ δ hε hρ hρle hδ hρeq hδsmall hερ γ t₀ c hspeed hclosed
    α hα u p
  calc
    ‖costaGTActualJacobiEquationSource hHM ε ρ δ hε hρ hδ hρeq hδsmall
        γ t₀ c hclosed α u p‖ ≤
        S * T := by simpa only [S, T] using hsup
    _ ≤ C * T := by
      dsimp [C]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hHnonneg)
        hTnonneg

end SteklovLean.Costa


