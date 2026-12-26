module

public import SteklovLean.Costa.BoundedWeightedHoleJacobi
public import SteklovLean.Costa.PhysicalHoleInteriorWeightBalls
public import SteklovLean.Costa.RescaledMovingHoleJacobi

@[expose] public section

/-! Uniform interior Holder control for the actual Costa Jacobi forcing.
The estimate is taken from the full weighted target norm, on a ball contained
in the genuine moving-hole domain. -/

noncomputable section
namespace SteklovLean.Costa

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 100000

open Metric
open Complex InnerProductSpace Laplacian
open scoped ContDiff Laplacian NNReal

/-- The interior ball is also kept inside the local-pair radius used by the
actual weighted target. -/
noncomputable def costaActualGTInteriorJacobiBallScale
    (hHM : HoffmanMeeks1985CostaEmbeddedness) : ℝ :=
  min (costaActualGTInteriorWeightBallScale hHM) (1 / (64 * Real.pi))


/-- Uniform conversion factor from the local weighted Jacobi seminorm to the
rescaled forcing on an interior ball. -/
noncomputable def costaActualGTInteriorJacobiHolderFactor
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) : ℝ :=
  (8 / 7 : ℝ) ^ (1 + (α : ℝ)) *
    (max 1 (3 * costaArticleScaleRadius hHM)) ^ (1 - (α : ℝ))

/-- Holder factor after measuring distances in units of the center weight. -/
noncomputable def costaActualGTInteriorJacobiUnitScaleHolderFactor
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) : ℝ :=
  costaActualGTInteriorJacobiHolderFactor hHM α *
    (max 1 (3 * costaArticleScaleRadius hHM)) ^ (α : ℝ)

/-- Restricting the compactified potential to the actual physical-hole carrier
retains the same Holder constant, uniformly in the moving-hole scale. -/
lemma costaPhysicalHolePotential_uniform_holder
    (ε : ℝ) (α : ℝ≥0) (hα : α ≤ 1) :
    HolderWith (nnHolderNorm α costaCompactifiedPotential) α
      (costaPhysicalHolePotential ε) := by
  change HolderWith (nnHolderNorm α costaCompactifiedPotential) α
    (costaCompactifiedPotential ∘
      (Subtype.val : CostaPhysicalHoleCarrier ε → CostaParameterTorus))
  have hval : LipschitzWith 1
      (Subtype.val : CostaPhysicalHoleCarrier ε → CostaParameterTorus) :=
    isometry_subtype_coe.lipschitzWith
  have hh := (costaCompactifiedPotential_memHolder α hα).holderWith.comp
    hval.holderWith
  simpa using hh

/-- On the small actual interior ball, the geometric weight at any point is
at least seven eighths of its value at the center. -/
lemma costaActualGTInteriorJacobiBall_weight_bounds
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (q p : CostaPhysicalHoleCarrier ε)
    (hp : dist p q < costaActualGTInteriorJacobiBallScale hHM *
      costaPhysicalHoleWeight hHM ε q) :
    (7 / 8 : ℝ) * costaPhysicalHoleWeight hHM ε q ≤
      costaPhysicalHoleWeight hHM ε p ∧
    costaPhysicalHoleWeight hHM ε p ≤
      (9 / 8 : ℝ) * costaPhysicalHoleWeight hHM ε q := by
  let w := costaPhysicalHoleWeight hHM ε
  let L : ℝ := nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM)
  let S := costaActualGTInteriorWeightBallScale hHM
  let δ := costaActualGTInteriorJacobiBallScale hHM
  have hwq : 0 < w q := costaPhysicalHoleWeight_pos hHM ε hε q
  have hL : 0 ≤ L := NNReal.coe_nonneg _
  have hδS : δ ≤ S := by
    dsimp [δ, S, costaActualGTInteriorJacobiBallScale]
    exact min_le_left _ _
  have hLS : L * S ≤ 1 / 8 := by
    dsimp [S, costaActualGTInteriorWeightBallScale, L]
    rw [show (↑(nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM)) : ℝ) *
        (1 / (8 * (↑(nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) +
          3 * costaArticleScaleRadius hHM + 1))) =
        ↑(nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM)) /
          (8 * (↑(nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) +
            3 * costaArticleScaleRadius hHM + 1)) by ring]
    rw [div_le_iff₀ (by positivity [costaArticleScaleRadius_pos hHM])]
    nlinarith [NNReal.coe_nonneg (nnHolderNorm 1
      (costaArticleSaddleWeightCMap hHM)), costaArticleScaleRadius_pos hHM]
  have hLδ : L * δ ≤ 1 / 8 := by
    calc
      L * δ ≤ L * S := mul_le_mul_of_nonneg_left hδS hL
      _ ≤ 1 / 8 := hLS
  have hweightDiff : |w p - w q| ≤ L * dist p q := by
    have hh := (costaPhysicalHoleWeight_lipschitzWith hHM ε).dist_le_mul p q
    rw [Real.dist_eq] at hh
    simpa [w, L] using hh
  have herror : L * dist p q ≤ (1 / 8 : ℝ) * w q := by
    calc
      L * dist p q ≤ L * (δ * w q) := mul_le_mul_of_nonneg_left hp.le hL
      _ = (L * δ) * w q := by ring
      _ ≤ (1 / 8) * w q := mul_le_mul_of_nonneg_right hLδ hwq.le
  rcases abs_le.mp hweightDiff with ⟨hlo, hhi⟩
  constructor <;> linarith


lemma costaActualGTInteriorJacobiBallScaleOfWeightRatio_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (η : ℝ)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η ≤
      costaActualGTInteriorWeightBallScale hHM := by
  have hden : 0 < 1 + η := by linarith
  have hfrac : η / (1 + η) ≤ 1 / 2 := by
    apply (div_le_iff₀ hden).2
    nlinarith
  have hS : 0 ≤ costaActualGTInteriorWeightBallScale hHM := by
    dsimp [costaActualGTInteriorWeightBallScale]
    positivity [costaArticleScaleRadius_pos hHM]
  unfold costaActualGTInteriorJacobiBallScaleOfWeightRatio
  calc
    min (2 * costaActualGTInteriorWeightBallScale hHM * (η / (1 + η)))
        (1 / (64 * Real.pi)) ≤
      2 * costaActualGTInteriorWeightBallScale hHM * (η / (1 + η)) :=
        min_le_left _ _
    _ ≤ 2 * costaActualGTInteriorWeightBallScale hHM * (1 / 2) :=
      mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = costaActualGTInteriorWeightBallScale hHM := by ring

/-- Weight comparison on the chart ball for every relative separation ratio
in `(1,2]`. -/
lemma costaActualGTInteriorJacobiBallOfWeightRatio_weight_bounds
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (q p : CostaPhysicalHoleCarrier ε)
    (hp : dist p q < costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
      costaPhysicalHoleWeight hHM ε q) :
    (7 / 8 : ℝ) * costaPhysicalHoleWeight hHM ε q ≤
      costaPhysicalHoleWeight hHM ε p ∧
    costaPhysicalHoleWeight hHM ε p ≤
      (9 / 8 : ℝ) * costaPhysicalHoleWeight hHM ε q := by
  have hδ : costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η ≤
      costaActualGTInteriorJacobiBallScale hHM := by
    unfold costaActualGTInteriorJacobiBallScaleOfWeightRatio
      costaActualGTInteriorJacobiBallScale
    have hfirst : 2 * costaActualGTInteriorWeightBallScale hHM *
        (η / (1 + η)) ≤ costaActualGTInteriorWeightBallScale hHM := by
      have hden : 0 < 1 + η := by linarith
      have hfrac : η / (1 + η) ≤ 1 / 2 := by
        apply (div_le_iff₀ hden).2
        nlinarith
      have hS : 0 ≤ costaActualGTInteriorWeightBallScale hHM := by
        dsimp [costaActualGTInteriorWeightBallScale]
        positivity [costaArticleScaleRadius_pos hHM]
      calc
        2 * costaActualGTInteriorWeightBallScale hHM * (η / (1 + η)) ≤
            2 * costaActualGTInteriorWeightBallScale hHM * (1 / 2) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = costaActualGTInteriorWeightBallScale hHM := by ring
    exact min_le_min hfirst le_rfl
  have hwq : 0 ≤ costaPhysicalHoleWeight hHM ε q :=
    (costaPhysicalHoleWeight_pos hHM ε hε q).le
  have hp' : dist p q < costaActualGTInteriorJacobiBallScale hHM *
      costaPhysicalHoleWeight hHM ε q :=
    hp.trans_le (mul_le_mul_of_nonneg_right hδ hwq)
  exact costaActualGTInteriorJacobiBall_weight_bounds hHM ε hε q p hp'

/-- The actual weighted Jacobi target controls both the second-order-scaled
forcing increment and the first-order center-weighted increment in normalized
distance, on a genuine interior ball. All carriers, weights, and the Jacobi
realization remain explicit. -/
theorem costaWeightedHoleJacobi_interior_scaled_holder_bound_of_weight_ratio
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hε : 0 < ε) (hεscale : ε < costaArticleScaleRadius hHM)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q p t : CostaPhysicalHoleCarrier ε)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hweightRatio : (1 + η) * ε ≤ costaPhysicalHoleWeight hHM ε q)
    (hp : dist p q < costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
      costaPhysicalHoleWeight hHM ε q)
    (ht : dist t q < costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
      costaPhysicalHoleWeight hHM ε q) :
    p.val ∈ interior (costaPhysicalHoleDomain ε) ∧
      t.val ∈ interior (costaPhysicalHoleDomain ε) ∧
      costaPhysicalHoleWeight hHM ε q ^ 2 *
        ‖costaWeightedHoleJacobiContinuousOperator hHM ε hε α u p -
          costaWeightedHoleJacobiContinuousOperator hHM ε hε α u t‖ ≤
      costaActualGTInteriorJacobiHolderFactor hHM α *
        ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖ *
          dist p t ^ (α : ℝ) ∧
      costaPhysicalHoleWeight hHM ε q *
        ‖costaWeightedHoleJacobiContinuousOperator hHM ε hε α u p -
          costaWeightedHoleJacobiContinuousOperator hHM ε hε α u t‖ ≤
      (8 / 7 : ℝ) ^ (1 + (α : ℝ)) *
        ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖ *
          (dist p t / costaPhysicalHoleWeight hHM ε q) ^ (α : ℝ) := by
  let w := costaPhysicalHoleWeight hHM ε
  let W : ℝ := max 1 (3 * costaArticleScaleRadius hHM)
  let L : ℝ := nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM)
  let δ := costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η
  let target := costaWeightedHoleJacobi hHM ε hε hερ α hα u
  have hwq : 0 < w q := costaPhysicalHoleWeight_pos hHM ε hε q
  have hwp : 0 < w p := costaPhysicalHoleWeight_pos hHM ε hε p
  have hW : 0 < W := by
    dsimp [W]
    positivity [costaArticleScaleRadius_pos hHM]
  have hWq : w q ≤ W := by
    dsimp [W, w]
    exact (costaPhysicalHoleWeight_upper_bound hHM ε q).trans (le_max_right _ _)
  have hL : 0 ≤ L := NNReal.coe_nonneg _
  have hδS : δ ≤ costaActualGTInteriorWeightBallScale hHM := by
    exact costaActualGTInteriorJacobiBallScaleOfWeightRatio_le
      hHM η hη hη1
  have hinteriorBall := costaPhysicalHole_interior_ball_of_weight_ratio
    hHM ε hε hεscale η hη q hweightRatio
  have hpInterior : p.val ∈ interior (costaPhysicalHoleDomain ε) := by
    apply hinteriorBall
    simpa only [Metric.mem_ball, Subtype.dist_eq] using hp
  have htInterior : t.val ∈ interior (costaPhysicalHoleDomain ε) := by
    apply hinteriorBall
    simpa only [Metric.mem_ball, Subtype.dist_eq] using ht
  have hδpi : δ ≤ 1 / (64 * Real.pi) := by
    dsimp [δ, costaActualGTInteriorJacobiBallScaleOfWeightRatio]
    exact min_le_right _ _
  have hSL : L * costaActualGTInteriorWeightBallScale hHM ≤ 1 / 8 := by
    dsimp [costaActualGTInteriorWeightBallScale, L]
    rw [show (↑(nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM)) : ℝ) *
        (1 / (8 * (↑(nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM)) +
          3 * costaArticleScaleRadius hHM + 1))) =
        ↑(nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM)) /
          (8 * (↑(nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM)) +
            3 * costaArticleScaleRadius hHM + 1)) by ring]
    rw [div_le_iff₀ (by positivity [costaArticleScaleRadius_pos hHM])]
    nlinarith [NNReal.coe_nonneg (nnHolderNorm 1
      (costaArticleSaddleWeightCMap hHM)), costaArticleScaleRadius_pos hHM]
  have hLδ : L * δ ≤ 1 / 8 := by
    calc
      L * δ ≤ L * costaActualGTInteriorWeightBallScale hHM :=
        mul_le_mul_of_nonneg_left hδS hL
      _ ≤ 1 / 8 := hSL
  refine ⟨hpInterior, htInterior, ?_⟩
  have hwpLower : (7 / 8 : ℝ) * w q ≤ w p := by
    exact (costaActualGTInteriorJacobiBallOfWeightRatio_weight_bounds
      hHM ε hε η hη hη1 q p hp).1
  have hptsmall : dist p t < w p / (8 * Real.pi) := by
    have htriangle : dist p t < w q / (32 * Real.pi) := by
      have hsum : dist p t < δ * w q + δ * w q := by
        calc
          dist p t ≤ dist p q + dist q t := dist_triangle p q t
          _ < δ * w q + δ * w q := by
            exact add_lt_add hp (by simpa [dist_comm] using ht)
      have hδbound : 2 * (δ * w q) ≤ w q / (32 * Real.pi) := by
        have hmul : δ * w q ≤ (1 / (64 * Real.pi)) * w q :=
          mul_le_mul_of_nonneg_right hδpi hwq.le
        calc
          2 * (δ * w q) ≤ 2 * ((1 / (64 * Real.pi)) * w q) :=
            mul_le_mul_of_nonneg_left hmul (by norm_num)
          _ = w q / (32 * Real.pi) := by field_simp; ring
      calc
        dist p t < δ * w q + δ * w q := hsum
        _ = 2 * (δ * w q) := by ring
        _ ≤ w q / (32 * Real.pi) := hδbound
    have hden : 0 < 8 * Real.pi := by positivity
    have hcomp : (7 / 8 : ℝ) * w q / (8 * Real.pi) ≤
        w p / (8 * Real.pi) :=
      div_le_div_of_nonneg_right hwpLower hden.le
    have hnum : w q / (32 * Real.pi) <
        (7 / 8 : ℝ) * w q / (8 * Real.pi) := by
      have := Real.pi_pos
      have := hwq
      field_simp
      nlinarith
    exact lt_of_lt_of_le (lt_trans htriangle hnum) hcomp
  by_cases hptEq : p = t
  · subst t
    constructor
    · simp only [dist_self, sub_self, norm_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (by
        dsimp [costaActualGTInteriorJacobiHolderFactor]
        positivity) (norm_nonneg _))
          (Real.rpow_nonneg (by norm_num) _)
    · simp only [dist_self, sub_self, norm_zero, mul_zero, zero_div]
      exact mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 7) _)
          (norm_nonneg _))
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 0) (α : ℝ))
  ·
    let pair : LocalWeightedHolderPairs (CostaPhysicalHoleCarrier ε)
        (fun x => w x / (8 * Real.pi)) :=
      ⟨(p, (p, t)), ⟨hptEq, by
        have hden : 0 < 8 * Real.pi := by positivity
        simpa only [dist_self] using (div_pos hwp hden), by
        simpa [dist_comm] using hptsmall⟩⟩
    have hpairBound :=
      scaledLocalHolderSpace_pair_bound α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) target pair
    change w p ^ (1 + (α : ℝ)) *
        ‖costaPhysicalHoleHolderTargetToContinuous hHM ε hε α target p -
          costaPhysicalHoleHolderTargetToContinuous hHM ε hε α target t‖ ≤
      ‖target.val.2‖ * dist p t ^ (α : ℝ) at hpairBound
    rw [costaWeightedHoleJacobi_read hHM ε hε hερ α hα u] at hpairBound
    have htargetNorm : ‖target.val.2‖ ≤ ‖target‖ := by
      change ‖target.val.2‖ ≤ max ‖target.val.1‖ ‖target.val.2‖
      exact le_max_right _ _
    let β : ℝ := 1 + (α : ℝ)
    let γ : ℝ := 1 - (α : ℝ)
    have hβ : 0 ≤ β := by dsimp [β]; positivity
    have hγ : 0 ≤ γ := by
      dsimp [γ]
      exact sub_nonneg.mpr (by exact_mod_cast hα)
    have hratio : w q ≤ (8 / 7 : ℝ) * w p := by
      have h := hwpLower
      dsimp [w] at h ⊢
      nlinarith
    have hpowRatio : w q ^ β ≤ (8 / 7 : ℝ) ^ β * w p ^ β := by
      calc
        w q ^ β ≤ ((8 / 7 : ℝ) * w p) ^ β :=
          Real.rpow_le_rpow hwq.le hratio hβ
        _ = (8 / 7 : ℝ) ^ β * w p ^ β :=
          Real.mul_rpow (by norm_num) hwp.le
    have hpowUpper : w q ^ γ ≤ W ^ γ :=
      Real.rpow_le_rpow hwq.le hWq hγ
    have hweightScale : w q ^ 2 ≤
        ((8 / 7 : ℝ) ^ β * W ^ γ) * w p ^ β := by
      have hpowSplit : w q ^ 2 = w q ^ β * w q ^ γ := by
        rw [← Real.rpow_two, ← Real.rpow_add hwq]
        congr 1
        dsimp [β, γ]
        ring
      rw [hpowSplit]
      calc
        w q ^ β * w q ^ γ ≤ w q ^ β * W ^ γ :=
          mul_le_mul_of_nonneg_left hpowUpper (Real.rpow_nonneg hwq.le _)
        _ ≤ ((8 / 7 : ℝ) ^ β * w p ^ β) * W ^ γ :=
          mul_le_mul_of_nonneg_right hpowRatio (Real.rpow_nonneg hW.le _)
        _ = ((8 / 7 : ℝ) ^ β * W ^ γ) * w p ^ β := by ring
    have hfactor :
        costaActualGTInteriorJacobiHolderFactor hHM α =
          (8 / 7 : ℝ) ^ β * W ^ γ := by
      simp [costaActualGTInteriorJacobiHolderFactor, β, γ, W]
    have hfactorNN : 0 ≤
        costaActualGTInteriorJacobiHolderFactor hHM α := by
      rw [hfactor]
      positivity
    let jacobiIncrement : ℝ :=
      ‖costaWeightedHoleJacobiContinuousOperator hHM ε hε α u p -
        costaWeightedHoleJacobiContinuousOperator hHM ε hε α u t‖
    have htargetPair : w p ^ β *
        jacobiIncrement ≤
        ‖target‖ * dist p t ^ (α : ℝ) := by
      calc
        _ ≤ ‖target.val.2‖ * dist p t ^ (α : ℝ) := by
          simpa [β, jacobiIncrement] using hpairBound
        _ ≤ ‖target‖ * dist p t ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right htargetNorm
            (Real.rpow_nonneg dist_nonneg _)
    have hweightedPair : w q ^ β * jacobiIncrement ≤
        (8 / 7 : ℝ) ^ β * ‖target‖ * dist p t ^ (α : ℝ) := by
      calc
        w q ^ β * jacobiIncrement ≤
            (8 / 7 : ℝ) ^ β * (w p ^ β * jacobiIncrement) := by
          calc
            _ ≤ ((8 / 7 : ℝ) ^ β * w p ^ β) * jacobiIncrement :=
              mul_le_mul_of_nonneg_right hpowRatio (norm_nonneg _)
            _ = _ := by ring
        _ ≤ ((8 / 7 : ℝ) ^ β) *
            (‖target‖ * dist p t ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left htargetPair
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 7) β)
        _ = (8 / 7 : ℝ) ^ β * ‖target‖ * dist p t ^ (α : ℝ) := by ring
    have hbetaSplit : w q ^ β = w q ^ (α : ℝ) * w q := by
      have hbeta : β = (α : ℝ) + 1 := by
        dsimp [β]
        ring
      rw [hbeta, Real.rpow_add hwq]
      simp only [Real.rpow_one]
    have hscaledDistance : dist p t ^ (α : ℝ) =
        w q ^ (α : ℝ) * (dist p t / w q) ^ (α : ℝ) := by
      have hdivide : w q * (dist p t / w q) = dist p t := by
        field_simp [hwq.ne']
      calc
        dist p t ^ (α : ℝ) =
            (w q * (dist p t / w q)) ^ (α : ℝ) := by rw [hdivide]
        _ = w q ^ (α : ℝ) *
            (dist p t / w q) ^ (α : ℝ) :=
          Real.mul_rpow hwq.le (div_nonneg dist_nonneg hwq.le)
    have hnormalized : w q * jacobiIncrement ≤
        (8 / 7 : ℝ) ^ β * ‖target‖ *
          (dist p t / w q) ^ (α : ℝ) := by
      have hmul : w q ^ (α : ℝ) * (w q * jacobiIncrement) ≤
          w q ^ (α : ℝ) *
            ((8 / 7 : ℝ) ^ β * ‖target‖ *
              (dist p t / w q) ^ (α : ℝ)) := by
        calc
          w q ^ (α : ℝ) * (w q * jacobiIncrement) =
              w q ^ β * jacobiIncrement := by rw [hbetaSplit]; ring
          _ ≤ (8 / 7 : ℝ) ^ β * ‖target‖ * dist p t ^ (α : ℝ) :=
            hweightedPair
          _ = w q ^ (α : ℝ) *
              ((8 / 7 : ℝ) ^ β * ‖target‖ *
                (dist p t / w q) ^ (α : ℝ)) := by
            rw [hscaledDistance]
            ring
      exact (mul_le_mul_iff_of_pos_left (Real.rpow_pos_of_pos hwq _)).mp hmul
    constructor
    · change w q ^ 2 * jacobiIncrement ≤
        costaActualGTInteriorJacobiHolderFactor hHM α * ‖target‖ *
          dist p t ^ (α : ℝ)
      calc
        w q ^ 2 * jacobiIncrement ≤
            ((8 / 7 : ℝ) ^ β * W ^ γ * w p ^ β) * jacobiIncrement :=
          mul_le_mul_of_nonneg_right hweightScale (norm_nonneg _)
        _ = costaActualGTInteriorJacobiHolderFactor hHM α *
            (w p ^ β * jacobiIncrement) := by
          rw [hfactor]
          ring
        _ ≤ costaActualGTInteriorJacobiHolderFactor hHM α *
            (‖target‖ * dist p t ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left htargetPair hfactorNN
        _ = costaActualGTInteriorJacobiHolderFactor hHM α * ‖target‖ *
            dist p t ^ (α : ℝ) := by ring
    · change w q * jacobiIncrement ≤
        (8 / 7 : ℝ) ^ (1 + (α : ℝ)) * ‖target‖ *
          (dist p t / w q) ^ (α : ℝ)
      simpa [β] using hnormalized


/-- The same interior forcing estimate in unit-scale distance. The factor
`vartheta(q)^2` is the second-order rescaling of the Jacobi equation, while
`dist(p,t) / vartheta(q)` is the distance seen on the rescaled unit ball. -/
theorem costaWeightedHoleJacobi_unit_scale_holder_bound_of_weight_ratio
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hε : 0 < ε) (hεscale : ε < costaArticleScaleRadius hHM)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q p t : CostaPhysicalHoleCarrier ε)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hweightRatio : (1 + η) * ε ≤ costaPhysicalHoleWeight hHM ε q)
    (hp : dist p q < costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
      costaPhysicalHoleWeight hHM ε q)
    (ht : dist t q < costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
      costaPhysicalHoleWeight hHM ε q) :
    p.val ∈ interior (costaPhysicalHoleDomain ε) ∧
      t.val ∈ interior (costaPhysicalHoleDomain ε) ∧
      costaPhysicalHoleWeight hHM ε q ^ 2 *
        ‖costaWeightedHoleJacobiContinuousOperator hHM ε hε α u p -
          costaWeightedHoleJacobiContinuousOperator hHM ε hε α u t‖ ≤
      costaActualGTInteriorJacobiUnitScaleHolderFactor hHM α *
        ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖ *
          (dist p t / costaPhysicalHoleWeight hHM ε q) ^ (α : ℝ) := by
  let w := costaPhysicalHoleWeight hHM ε
  let W : ℝ := max 1 (3 * costaArticleScaleRadius hHM)
  let K := costaActualGTInteriorJacobiHolderFactor hHM α
  let Ku := costaActualGTInteriorJacobiUnitScaleHolderFactor hHM α
  let target := costaWeightedHoleJacobi hHM ε hε hερ α hα u
  have hwq : 0 < w q := costaPhysicalHoleWeight_pos hHM ε hε q
  have hW : 0 < W := by
    dsimp [W]
    positivity [costaArticleScaleRadius_pos hHM]
  have hWq : w q ≤ W := by
    dsimp [W, w]
    exact (costaPhysicalHoleWeight_upper_bound hHM ε q).trans (le_max_right _ _)
  have hbase := costaWeightedHoleJacobi_interior_scaled_holder_bound_of_weight_ratio
    hHM ε hε hεscale hερ α hα u q p t η hη hη1 hweightRatio hp ht
  have hbaseBound : w q ^ 2 *
      ‖costaWeightedHoleJacobiContinuousOperator hHM ε hε α u p -
        costaWeightedHoleJacobiContinuousOperator hHM ε hε α u t‖ ≤
      K * ‖target‖ * dist p t ^ (α : ℝ) := by
    simpa [w, K, target] using hbase.2.2.1
  have hpowW : w q ^ (α : ℝ) ≤ W ^ (α : ℝ) :=
    Real.rpow_le_rpow hwq.le hWq α.coe_nonneg
  have hKnonneg : 0 ≤ K := by
    dsimp [K, costaActualGTInteriorJacobiHolderFactor]
    positivity
  have hunitFactor : K * w q ^ (α : ℝ) ≤ Ku := by
    dsimp [Ku, costaActualGTInteriorJacobiUnitScaleHolderFactor]
    exact mul_le_mul_of_nonneg_left hpowW hKnonneg
  have hscaledDistance :
      dist p t ^ (α : ℝ) = w q ^ (α : ℝ) *
        (dist p t / w q) ^ (α : ℝ) := by
    have hdivide : w q * (dist p t / w q) = dist p t := by
      field_simp [hwq.ne']
    calc
      dist p t ^ (α : ℝ) = (w q * (dist p t / w q)) ^ (α : ℝ) := by
        rw [hdivide]
      _ = w q ^ (α : ℝ) * (dist p t / w q) ^ (α : ℝ) :=
        Real.mul_rpow hwq.le (div_nonneg dist_nonneg hwq.le)
  have hscaledPowerNonneg : 0 ≤ (dist p t / w q) ^ (α : ℝ) :=
    Real.rpow_nonneg (div_nonneg dist_nonneg hwq.le) _
  refine ⟨hbase.1, hbase.2.1, ?_⟩
  calc
    w q ^ 2 *
        ‖costaWeightedHoleJacobiContinuousOperator hHM ε hε α u p -
          costaWeightedHoleJacobiContinuousOperator hHM ε hε α u t‖ ≤
      K * ‖target‖ * dist p t ^ (α : ℝ) := hbaseBound
    _ = (K * w q ^ (α : ℝ)) * ‖target‖ *
        (dist p t / w q) ^ (α : ℝ) := by rw [hscaledDistance]; ring
    _ ≤ Ku * ‖target‖ * (dist p t / w q) ^ (α : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hunitFactor (norm_nonneg _))
        hscaledPowerNonneg
    _ = costaActualGTInteriorJacobiUnitScaleHolderFactor hHM α *
        ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖ *
          (dist p t / costaPhysicalHoleWeight hHM ε q) ^ (α : ℝ) := by
      rfl


/-- Every fixed positive relative clearance ratio has a surjective quotient-
torus chart from the Euclidean unit disk. The actual forcing, potential, and
rescaled equation retain their full controls on the ratio-dependent true
interior ball. -/
theorem costaWeightedHoleJacobi_unit_disk_chart_holder_of_weight_ratio
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hε : 0 < ε) (hεscale : ε < costaArticleScaleRadius hHM)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hweightRatio : (1 + η) * ε ≤ costaPhysicalHoleWeight hHM ε q) :
    ∃ chart : Metric.ball (0 : ℂ) 1 →
        Metric.ball q (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
          costaPhysicalHoleWeight hHM ε q),
      Function.Surjective chart ∧
      (∀ y z, dist (chart y) (chart z) =
        (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
          costaPhysicalHoleWeight hHM ε q) * dist y z) ∧
      HolderWith (Real.toNNReal
        (costaActualGTInteriorJacobiUnitScaleHolderFactor hHM α *
          ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖ *
          costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η ^ (α : ℝ))) α
        (fun y => (costaPhysicalHoleWeight hHM ε q) ^ 2 *
          costaWeightedHoleJacobiContinuousOperator hHM ε hε α u (chart y).val) ∧
      (∀ y, ‖costaPhysicalHoleWeight hHM ε q *
          costaWeightedHoleJacobiContinuousOperator hHM ε hε α u
            (chart y).val‖ ≤
        (8 / 7 : ℝ) *
          ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖) ∧
      HolderWith (Real.toNNReal
        ((8 / 7 : ℝ) ^ (1 + (α : ℝ)) *
          ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖ *
          costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η ^ (α : ℝ))) α
        (fun y => costaPhysicalHoleWeight hHM ε q *
          costaWeightedHoleJacobiContinuousOperator hHM ε hε α u (chart y).val) ∧
      (∀ y, ‖(costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
          costaPhysicalHoleWeight hHM ε q) ^ 2 *
            costaPhysicalHolePotential ε (chart y).val‖ ≤
          (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
            costaPhysicalHoleWeight hHM ε q) ^ 2 * costaCompactifiedPotentialSup) ∧
      HolderWith (Real.toNNReal
        ((costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
            costaPhysicalHoleWeight hHM ε q) ^ 2 *
          (nnHolderNorm α costaCompactifiedPotential : ℝ) *
          (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
            costaPhysicalHoleWeight hHM ε q) ^ (α : ℝ))) α
        (fun y => (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
            costaPhysicalHoleWeight hHM ε q) ^ 2 *
          costaPhysicalHolePotential ε (chart y).val) ∧
      (let z₀ : ℂ := Quotient.out q.val
       let r : ℝ := costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
         costaPhysicalHoleWeight hHM ε q
       let f : ℂ → ℝ := openLiftReading (costaPhysicalHoleInteriorLift ε)
         (costaPhysicalHoleInteriorReading ε)
         (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
       ∀ y : Metric.ball (0 : ℂ) 1,
         (Δ (fun z : ℂ => f (z₀ + r • z)) (y : ℂ) +
           r ^ 2 * costaPhysicalHolePotential ε (chart y).val *
             f (z₀ + r • y) =
           r ^ 2 * costaWeightedHoleJacobiContinuousOperator hHM ε hε α u
             (chart y).val) ∧
         (Δ (fun z : ℂ => (costaPhysicalHoleWeight hHM ε q)⁻¹ *
              f (z₀ + r • z)) (y : ℂ) +
           r ^ 2 * costaPhysicalHolePotential ε (chart y).val *
             ((costaPhysicalHoleWeight hHM ε q)⁻¹ * f (z₀ + r • y)) =
           costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η ^ 2 *
             costaPhysicalHoleWeight hHM ε q *
               costaWeightedHoleJacobiContinuousOperator hHM ε hε α u
                  (chart y).val) ∧
         ‖(costaPhysicalHoleWeight hHM ε q)⁻¹ * f (z₀ + r • y)‖ ≤
           (9 / 8 : ℝ) * ‖u.val.1‖) ∧
      (∀ y : Metric.ball (0 : ℂ) 1,
        (chart y).val = costaTorusProjection
          (Quotient.out q.val +
            (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
              costaPhysicalHoleWeight hHM ε q) • (y : ℂ))) := by
  let w := costaPhysicalHoleWeight hHM ε
  let W : ℝ := 3 * costaArticleScaleRadius hHM
  let L : ℝ := nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM)
  let S := costaActualGTInteriorWeightBallScale hHM
  let δ := costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η
  let r := δ * w q
  let target := costaWeightedHoleJacobi hHM ε hε hερ α hα u
  let J := costaWeightedHoleJacobiContinuousOperator hHM ε hε α u
  have hwq : 0 < w q := costaPhysicalHoleWeight_pos hHM ε hε q
  have hW : 0 < W := by
    dsimp [W]
    positivity [costaArticleScaleRadius_pos hHM]
  have hWq : w q ≤ W := by
    dsimp [W, w]
    exact costaPhysicalHoleWeight_upper_bound hHM ε q
  have hL : 0 ≤ L := NNReal.coe_nonneg _
  have hS : 0 < S := by
    dsimp [S, costaActualGTInteriorWeightBallScale]
    positivity [costaArticleScaleRadius_pos hHM]
  have hδS : δ ≤ S := by
    simpa [δ, S] using
      costaActualGTInteriorJacobiBallScaleOfWeightRatio_le hHM η hη hη1
  have hδpos : 0 < δ := by
    have hden : 0 < 1 + η := by linarith
    dsimp [δ, costaActualGTInteriorJacobiBallScaleOfWeightRatio]
    positivity [costaArticleScaleRadius_pos hHM, hη, hden]
  have hSWeight : S * w q < 1 / 8 := by
    calc
      S * w q ≤ S * W := mul_le_mul_of_nonneg_left hWq hS.le
      _ < 1 / 8 := by
        dsimp [S, costaActualGTInteriorWeightBallScale, L, W]
        rw [div_mul_eq_mul_div, one_mul]
        change (3 * costaArticleScaleRadius hHM) /
            (8 * ((nnHolderNorm 1
              (costaArticleSaddleWeightCMap hHM) : ℝ) +
              3 * costaArticleScaleRadius hHM + 1)) < 1 / 8
        rw [div_lt_iff₀ (by positivity [costaArticleScaleRadius_pos hHM])]
        nlinarith [costaArticleScaleRadius_pos hHM,
          NNReal.coe_nonneg (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM))]
  have hr : 0 < r := mul_pos hδpos hwq
  have hrsmall : r < 1 / 8 := by
    dsimp [r]
    exact (mul_le_mul_of_nonneg_right hδS hwq.le).trans_lt hSWeight
  have hinteriorBall := costaPhysicalHole_interior_ball_of_weight_ratio
    hHM ε hε hεscale η hη q hweightRatio
  let z₀ : ℂ := Quotient.out q.val
  have hz₀ : costaTorusProjection z₀ = q.val := by
    dsimp [z₀]
    exact Quotient.out_eq q.val
  have hcomplexCenterDist (y : Metric.ball (0 : ℂ) 1) :
      dist (z₀ + (r : ℝ) • (y : ℂ)) z₀ = r * dist (y : ℂ) 0 := by
    calc
      dist (z₀ + (r : ℝ) • (y : ℂ)) z₀ =
          dist ((r : ℝ) • (y : ℂ)) 0 := by
        rw [dist_eq_norm, dist_eq_norm]
        congr 1
        abel
      _ = r * dist (y : ℂ) 0 := by
        simpa [Real.norm_eq_abs, abs_of_pos hr] using
          (dist_smul₀ (r : ℝ) (y : ℂ) 0)
  have hcenterDist (y : Metric.ball (0 : ℂ) 1) :
    dist (costaTorusProjection (z₀ + (r : ℝ) • (y : ℂ))) q.val < r := by
    have hy : dist (y : ℂ) 0 < 1 := by
      exact Metric.mem_ball.mp y.property
    have htorus : dist (costaTorusProjection (z₀ + (r : ℝ) • (y : ℂ)))
        (costaTorusProjection z₀) =
        dist (z₀ + (r : ℝ) • (y : ℂ)) z₀ := by
      apply costaTorusProjection_dist_eq_of_norm_sub_le
      have hdist : dist (z₀ + (r : ℝ) • (y : ℂ)) z₀ < 1 / 8 := by
        rw [hcomplexCenterDist]
        calc
          r * dist (y : ℂ) 0 < r * 1 := mul_lt_mul_of_pos_left hy hr
          _ = r := by ring
          _ < 1 / 8 := hrsmall
      simpa only [dist_eq_norm] using hdist.le.trans (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2)
    rw [hz₀] at htorus
    rw [htorus, hcomplexCenterDist]
    calc
      r * dist (y : ℂ) 0 < r * 1 := mul_lt_mul_of_pos_left hy hr
      _ = r := by ring
  have hpointInterior (y : Metric.ball (0 : ℂ) 1) :
      costaTorusProjection (z₀ + (r : ℝ) • (y : ℂ)) ∈
        interior (costaPhysicalHoleDomain ε) := by
    apply hinteriorBall
    rw [Metric.mem_ball]
    simpa [r, δ] using hcenterDist y
  let chart : Metric.ball (0 : ℂ) 1 →
      Metric.ball q r := fun y =>
      ⟨⟨costaTorusProjection (z₀ + (r : ℝ) • (y : ℂ)),
        interior_subset (hpointInterior y)⟩,
      by
        simpa only [Metric.mem_ball, Subtype.dist_eq] using
          hcenterDist y⟩
  have hcomplexDistance (y z : Metric.ball (0 : ℂ) 1) :
      dist (z₀ + (r : ℝ) • (y : ℂ))
        (z₀ + (r : ℝ) • (z : ℂ)) = r * dist (y : ℂ) (z : ℂ) := by
    calc
      dist (z₀ + (r : ℝ) • (y : ℂ))
          (z₀ + (r : ℝ) • (z : ℂ)) =
        dist ((r : ℝ) • (y : ℂ)) ((r : ℝ) • (z : ℂ)) := by
          rw [dist_eq_norm, dist_eq_norm]
          congr 1
          abel
      _ = r * dist (y : ℂ) (z : ℂ) := by
        simpa [Real.norm_eq_abs, abs_of_pos hr] using
          (dist_smul₀ (r : ℝ) (y : ℂ) (z : ℂ))
  have hchartDistance (y z : Metric.ball (0 : ℂ) 1) :
      dist (chart y) (chart z) = r * dist y z := by
    change dist (costaTorusProjection (z₀ + (r : ℝ) • (y : ℂ)))
        (costaTorusProjection (z₀ + (r : ℝ) • (z : ℂ))) = _
    have hyz : dist (y : ℂ) (z : ℂ) < 2 := by
      have hy : dist (y : ℂ) 0 < 1 := by
        exact Metric.mem_ball.mp y.property
      have hz : dist (z : ℂ) 0 < 1 := by
        exact Metric.mem_ball.mp z.property
      calc
        dist (y : ℂ) (z : ℂ) ≤ dist (y : ℂ) 0 + dist 0 (z : ℂ) :=
          dist_triangle _ _ _
        _ < 1 + 1 := add_lt_add hy (by simpa [dist_comm] using hz)
        _ = 2 := by norm_num
    have hcomplexSmall :
        ‖(z₀ + (r : ℝ) • (y : ℂ)) - (z₀ + (r : ℝ) • (z : ℂ))‖ ≤ 1 / 2 := by
      have hdist := hcomplexDistance y z
      have hlt : r * dist (y : ℂ) (z : ℂ) < 1 / 4 := by
        calc
          r * dist (y : ℂ) (z : ℂ) < r * 2 :=
            mul_lt_mul_of_pos_left hyz hr
          _ < 1 / 4 := by linarith [hrsmall]
      have hdistLe :
          dist (z₀ + (r : ℝ) • (y : ℂ))
            (z₀ + (r : ℝ) • (z : ℂ)) ≤ 1 / 2 := by
        rw [hdist]
        exact hlt.le.trans (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
      simpa only [dist_eq_norm] using hdistLe
    calc
      _ = dist (z₀ + (r : ℝ) • (y : ℂ))
          (z₀ + (r : ℝ) • (z : ℂ)) :=
        costaTorusProjection_dist_eq_of_norm_sub_le hcomplexSmall
      _ = r * dist y z := by
        simpa only [Subtype.dist_eq] using hcomplexDistance y z
  have hchartSurjective : Function.Surjective chart := by
    intro x
    have hxball : dist (x.val : CostaPhysicalHoleCarrier ε) q < r :=
      Metric.mem_ball.mp x.property
    have hx' : dist (x.val : CostaParameterTorus)
        (costaTorusProjection z₀) < r := by
      simpa only [hz₀, Subtype.dist_eq] using hxball
    obtain ⟨z, hproj, hdist⟩ :=
      costaTorusProjection_exists_lift_in_ball x.val z₀ hx'
    let yval : ℂ := r⁻¹ • (z - z₀)
    have hdistY : dist yval 0 < 1 := by
      have hdistSub : dist (z - z₀) 0 = dist z z₀ := by
        rw [dist_eq_norm, dist_eq_norm]
        congr 1
        abel
      calc
        dist yval 0 = ‖r⁻¹‖ * dist (z - z₀) 0 := by
          dsimp [yval]
          rw [← Complex.real_smul]
          simpa only [smul_zero, Real.norm_eq_abs] using
            (dist_smul₀ (r⁻¹) (z - z₀) 0)
        _ = r⁻¹ * dist z z₀ := by
          rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hdistSub]
        _ = dist z z₀ / r := by ring
        _ < 1 := (div_lt_one hr).2 hdist
    let y : Metric.ball (0 : ℂ) 1 := ⟨yval, hdistY⟩
    have hcancel : z₀ + (r : ℝ) • (y : ℂ) = z := by
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      abel
    refine ⟨y, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change costaTorusProjection (z₀ + (r : ℝ) • (y : ℂ)) = x.val.val
    rw [hcancel]
    exact hproj
  have hscaledPointDistance (y z : Metric.ball (0 : ℂ) 1) :
      dist (chart y).val (chart z).val / w q = δ * dist y z := by
    change dist (chart y) (chart z) / w q = δ * dist y z
    rw [hchartDistance]
    dsimp [r]
    field_simp [hwq.ne']
  have hcoefficientNonneg : 0 ≤
      costaActualGTInteriorJacobiUnitScaleHolderFactor hHM α * ‖target‖ *
        δ ^ (α : ℝ) := by
    have hfactor : 0 ≤ costaActualGTInteriorJacobiUnitScaleHolderFactor hHM α := by
      dsimp [costaActualGTInteriorJacobiUnitScaleHolderFactor,
        costaActualGTInteriorJacobiHolderFactor]
      positivity
    exact mul_nonneg (mul_nonneg hfactor (norm_nonneg _))
      (Real.rpow_nonneg hδpos.le _)
  have hweightedForcingCoefficientNonneg : 0 ≤
      (8 / 7 : ℝ) ^ (1 + (α : ℝ)) * ‖target‖ * δ ^ (α : ℝ) := by
    positivity
  refine ⟨chart, hchartSurjective, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y z
    simpa [r, w] using hchartDistance y z
  · change HolderWith (Real.toNNReal
      (costaActualGTInteriorJacobiUnitScaleHolderFactor hHM α * ‖target‖ *
        δ ^ (α : ℝ))) α
      (fun y => (w q) ^ 2 * J (chart y).val)
    intro y z
    have hunit := costaWeightedHoleJacobi_unit_scale_holder_bound_of_weight_ratio
      hHM ε hε hεscale hερ α hα u q (chart y).val (chart z).val
      η hη hη1 hweightRatio
      (by
        simpa only [Metric.mem_ball] using (chart y).property)
      (by
        simpa only [Metric.mem_ball] using (chart z).property)
    have hunitBound := hunit.2.2
    have hforcingDistance :
        dist ((w q) ^ 2 * J (chart y).val) ((w q) ^ 2 * J (chart z).val) =
          (w q) ^ 2 * ‖J (chart y).val - J (chart z).val‖ := by
      rw [Real.dist_eq, Real.norm_eq_abs]
      rw [show (w q) ^ 2 * J (chart y).val - (w q) ^ 2 * J (chart z).val =
        (w q) ^ 2 * (J (chart y).val - J (chart z).val) by ring]
      rw [abs_mul, abs_of_nonneg (sq_nonneg (w q))]
    have hreal :
        dist ((w q) ^ 2 * J (chart y).val) ((w q) ^ 2 * J (chart z).val) ≤
          (costaActualGTInteriorJacobiUnitScaleHolderFactor hHM α * ‖target‖ *
            δ ^ (α : ℝ)) * dist y z ^ (α : ℝ) := by
      rw [hforcingDistance]
      calc
        (w q) ^ 2 * ‖J (chart y).val - J (chart z).val‖ ≤
            costaActualGTInteriorJacobiUnitScaleHolderFactor hHM α * ‖target‖ *
              ((dist (chart y).val (chart z).val / w q) ^ (α : ℝ)) :=
          hunitBound
        _ = (costaActualGTInteriorJacobiUnitScaleHolderFactor hHM α * ‖target‖ *
            δ ^ (α : ℝ)) * dist y z ^ (α : ℝ) := by
          rw [hscaledPointDistance, Real.mul_rpow hδpos.le dist_nonneg]
          ring
    rw [edist_dist, edist_dist, ENNReal.ofNNReal_toNNReal,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
      ← ENNReal.ofReal_mul hcoefficientNonneg]
    exact ENNReal.ofReal_le_ofReal hreal
  · intro y
    have hnorm :=
      (costaPhysicalHoleHolderTarget_norm_iff hHM ε hε α target ‖target‖
        (norm_nonneg target)).mp le_rfl
    have hpoint := hnorm.1 (chart y).val
    rw [costaWeightedHoleJacobi_read hHM ε hε hερ α hα u] at hpoint
    have hweightLower := (costaActualGTInteriorJacobiBallOfWeightRatio_weight_bounds
      hHM ε hε η hη hη1 q (chart y).val
      (by simpa only [Metric.mem_ball] using (chart y).property)).1
    have hweightRatio : w q ≤ (8 / 7 : ℝ) * w (chart y).val := by
      dsimp [w] at hweightLower ⊢
      nlinarith
    have hweightedValue : w (chart y).val * ‖J (chart y).val‖ ≤ ‖target‖ := by
      simpa [w, J] using hpoint
    calc
      ‖w q * J (chart y).val‖ = w q * ‖J (chart y).val‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos hwq]
      _ ≤ (8 / 7 : ℝ) *
          (w (chart y).val * ‖J (chart y).val‖) := by
        calc
          _ ≤ ((8 / 7 : ℝ) * w (chart y).val) *
              ‖J (chart y).val‖ :=
            mul_le_mul_of_nonneg_right hweightRatio
              (norm_nonneg (J (chart y).val))
          _ = _ := by ring
      _ ≤ (8 / 7 : ℝ) * ‖target‖ :=
        mul_le_mul_of_nonneg_left hweightedValue (by norm_num)
  · apply compactHolderWith_of_dist_bound α
      (Real.toNNReal
        ((8 / 7 : ℝ) ^ (1 + (α : ℝ)) * ‖target‖ * δ ^ (α : ℝ)))
    intro y z
    have hbase := costaWeightedHoleJacobi_interior_scaled_holder_bound_of_weight_ratio
      hHM ε hε hεscale hερ α hα u q (chart y).val (chart z).val
      η hη hη1 hweightRatio
      (by simpa only [Metric.mem_ball] using (chart y).property)
      (by simpa only [Metric.mem_ball] using (chart z).property)
    have hnormalizedBound := hbase.2.2.2
    have hforcingDistance :
        dist (w q * J (chart y).val) (w q * J (chart z).val) =
          w q * ‖J (chart y).val - J (chart z).val‖ := by
      rw [Real.dist_eq, Real.norm_eq_abs]
      rw [show w q * J (chart y).val - w q * J (chart z).val =
        w q * (J (chart y).val - J (chart z).val) by ring]
      rw [abs_mul, abs_of_pos hwq]
    have hreal :
        dist (w q * J (chart y).val) (w q * J (chart z).val) ≤
          ((8 / 7 : ℝ) ^ (1 + (α : ℝ)) * ‖target‖ *
            δ ^ (α : ℝ)) * dist y z ^ (α : ℝ) := by
      rw [hforcingDistance]
      calc
        w q * ‖J (chart y).val - J (chart z).val‖ ≤
            (8 / 7 : ℝ) ^ (1 + (α : ℝ)) * ‖target‖ *
              (dist (chart y).val (chart z).val / w q) ^ (α : ℝ) :=
          hnormalizedBound
        _ = ((8 / 7 : ℝ) ^ (1 + (α : ℝ)) * ‖target‖ *
            δ ^ (α : ℝ)) * dist y z ^ (α : ℝ) := by
          rw [hscaledPointDistance, Real.mul_rpow hδpos.le dist_nonneg]
          ring
    rw [Real.coe_toNNReal _ hweightedForcingCoefficientNonneg]
    exact hreal
  · intro y
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_left
      (costaPhysicalHolePotential_norm_le ε (chart y).val) (sq_nonneg r)
  · apply compactHolderWith_of_dist_bound α
      (Real.toNNReal ((r ^ 2) *
        (nnHolderNorm α costaCompactifiedPotential : ℝ) *
        r ^ (α : ℝ)))
    intro y z
    have hpotentialDiff :
        ‖costaPhysicalHolePotential ε (chart y).val -
          costaPhysicalHolePotential ε (chart z).val‖ ≤
        (nnHolderNorm α costaCompactifiedPotential : ℝ) *
          dist (chart y).val (chart z).val ^ (α : ℝ) := by
      simpa only [dist_eq_norm] using
        (costaPhysicalHolePotential_uniform_holder ε α hα).dist_le
          (chart y).val (chart z).val
    have hconstantNonneg : 0 ≤
        r ^ 2 * (nnHolderNorm α costaCompactifiedPotential : ℝ) *
          r ^ (α : ℝ) := by positivity
    have hchartCarrierDistance :
        dist (chart y).val (chart z).val = r * dist y z := by
      simpa only [Subtype.dist_eq] using hchartDistance y z
    change dist (r ^ 2 * costaPhysicalHolePotential ε (chart y).val)
        (r ^ 2 * costaPhysicalHolePotential ε (chart z).val) ≤ _
    rw [Real.dist_eq]
    rw [show r ^ 2 * costaPhysicalHolePotential ε (chart y).val -
        r ^ 2 * costaPhysicalHolePotential ε (chart z).val =
          r ^ 2 * (costaPhysicalHolePotential ε (chart y).val -
            costaPhysicalHolePotential ε (chart z).val) by ring]
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    calc
      r ^ 2 * ‖costaPhysicalHolePotential ε (chart y).val -
          costaPhysicalHolePotential ε (chart z).val‖ ≤
        r ^ 2 * (nnHolderNorm α costaCompactifiedPotential : ℝ) *
          dist (chart y).val (chart z).val ^ (α : ℝ) := by
          calc
            _ ≤ r ^ 2 * ((nnHolderNorm α costaCompactifiedPotential : ℝ) *
                dist (chart y).val (chart z).val ^ (α : ℝ)) :=
              mul_le_mul_of_nonneg_left hpotentialDiff (sq_nonneg r)
            _ = _ := by ring
      _ = ((Real.toNNReal (r ^ 2 *
            (nnHolderNorm α costaCompactifiedPotential : ℝ) *
            r ^ (α : ℝ)) : ℝ) * dist y z ^ (α : ℝ)) := by
          rw [hchartCarrierDistance, Real.mul_rpow hr.le dist_nonneg,
            Real.coe_toNNReal _ hconstantNonneg]
          ring
  · constructor
    · intro chartCenter chartRadius chartReadout yDisk
      let f : ℂ → ℝ := openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε)
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
      have hyLift : z₀ + (r : ℝ) • (yDisk : ℂ) ∈ costaPhysicalHoleInteriorLift ε := by
        change costaTorusProjection (z₀ + (r : ℝ) • (yDisk : ℂ)) ∈
          interior (costaPhysicalHoleDomain ε)
        exact hpointInterior yDisk
      have hf : ContDiffOn ℝ 2 f (costaPhysicalHoleInteriorLift ε) := by
        simpa only [f] using costaPhysicalHoleWeightedSource_contDiffOn
          hHM ε hε α u
      have hAt : ContDiffAt ℝ 2 f (z₀ + (r : ℝ) • (yDisk : ℂ)) :=
        (hf _ hyLift).contDiffAt
          ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hyLift)
      have hAffine : ContDiffAt ℝ 2 (fun z : ℂ => z₀ + (r : ℝ) • z)
          (yDisk : ℂ) :=
        (contDiff_const.add ((r : ℝ) • ContinuousLinearMap.id ℝ ℂ).contDiff).contDiffAt
      have hcompAt : ContDiffAt ℝ 2
          (fun z : ℂ => f (z₀ + (r : ℝ) • z)) (yDisk : ℂ) :=
        hAt.comp (yDisk : ℂ) hAffine
      have hscale := costaLaplacian_comp_affine_real_smul_on f
        (costaPhysicalHoleInteriorLift_isOpen ε) hf z₀ r (yDisk : ℂ) hyLift
      have hactual := costaWeightedHoleJacobiContinuousOperator_actual
        hHM ε hε α u ⟨z₀ + (r : ℝ) • (yDisk : ℂ), hyLift⟩
      have hEq : Δ (fun z : ℂ => f (z₀ + (r : ℝ) • z)) (yDisk : ℂ) +
          r ^ 2 * costaPhysicalHolePotential ε (chart yDisk).val *
            f (z₀ + (r : ℝ) • (yDisk : ℂ)) =
        r ^ 2 * J (chart yDisk).val := by
        rw [hscale]
        have hchartPoint : (chart yDisk).val =
            costaPhysicalHoleInteriorReading ε
              ⟨z₀ + (r : ℝ) • (yDisk : ℂ), hyLift⟩ := rfl
        have hactual' : J (chart yDisk).val =
            Δ f (z₀ + (r : ℝ) • (yDisk : ℂ)) +
              costaPhysicalHolePotential ε (chart yDisk).val *
                f (z₀ + (r : ℝ) • (yDisk : ℂ)) := by
          rw [← hchartPoint] at hactual
          have hpot : costaCompactifiedPotential
              (costaTorusProjection (z₀ + (r : ℝ) • (yDisk : ℂ))) =
              costaPhysicalHolePotential ε (chart yDisk).val := by
            rfl
          rw [hpot] at hactual
          simpa [J, f, costaPhysicalHolePotential, costaPhysicalHoleInteriorReading] using hactual
        rw [hactual']
        ring
      constructor
      · exact hEq
      · constructor
        · have hscaledLap :
            Δ (fun z : ℂ => (w q)⁻¹ * f (z₀ + (r : ℝ) • z)) (yDisk : ℂ) =
              (w q)⁻¹ * Δ (fun z : ℂ => f (z₀ + (r : ℝ) • z)) (yDisk : ℂ) := by
            change Δ ((w q)⁻¹ • fun z : ℂ => f (z₀ + (r : ℝ) • z))
                (yDisk : ℂ) = _
            rw [laplacian_smul (w q)⁻¹ hcompAt]
            simp only [smul_eq_mul]
          change Δ (fun z : ℂ => (w q)⁻¹ * f (z₀ + (r : ℝ) • z)) (yDisk : ℂ) +
              r ^ 2 * costaPhysicalHolePotential ε (chart yDisk).val *
                ((w q)⁻¹ * f (z₀ + (r : ℝ) • (yDisk : ℂ))) =
            δ ^ 2 * w q * J (chart yDisk).val
          rw [hscaledLap]
          calc
            (w q)⁻¹ * Δ (fun z : ℂ => f (z₀ + (r : ℝ) • z)) (yDisk : ℂ) +
                r ^ 2 * costaPhysicalHolePotential ε (chart yDisk).val *
                  ((w q)⁻¹ * f (z₀ + (r : ℝ) • (yDisk : ℂ))) =
              (w q)⁻¹ *
                (Δ (fun z : ℂ => f (z₀ + (r : ℝ) • z)) (yDisk : ℂ) +
                  r ^ 2 * costaPhysicalHolePotential ε (chart yDisk).val *
                    f (z₀ + (r : ℝ) • (yDisk : ℂ))) := by ring
            _ = (w q)⁻¹ * (r ^ 2 * J (chart yDisk).val) := by rw [hEq]
            _ = δ ^ 2 * w q * J (chart yDisk).val := by
              dsimp [r]
              field_simp [hwq.ne']
        · have hchartPoint : (chart yDisk).val =
              costaPhysicalHoleInteriorReading ε
                ⟨z₀ + (r : ℝ) • (yDisk : ℂ), hyLift⟩ := rfl
          have hvalue : f (z₀ + (r : ℝ) • (yDisk : ℂ)) =
              w (chart yDisk).val * u.val.1 (chart yDisk).val := by
            change openLiftReading (costaPhysicalHoleInteriorLift ε)
                (costaPhysicalHoleInteriorReading ε)
                (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
                  u.val.1)
                (↑(⟨z₀ + (r : ℝ) • (yDisk : ℂ), hyLift⟩ :
                  {z : ℂ // z ∈ costaPhysicalHoleInteriorLift ε})) = _
            rw [openLiftReading_mem _ _ _
              ⟨z₀ + (r : ℝ) • (yDisk : ℂ), hyLift⟩]
            rw [← hchartPoint, localWeightedHolderScalarMultiplier_apply,
              smul_eq_mul]
          have hweightUpper := (costaActualGTInteriorJacobiBallOfWeightRatio_weight_bounds
            hHM ε hε η hη hη1 q (chart yDisk).val
            (by simpa only [Metric.mem_ball] using (chart yDisk).property)).2
          have hratio : w (chart yDisk).val / w q ≤ 9 / 8 :=
            (div_le_iff₀ hwq).2 hweightUpper
          have hsourceSup : ‖u.val.1 (chart yDisk).val‖ ≤ ‖u.val.1‖ :=
            u.val.1.norm_coe_le_norm (chart yDisk).val
          change ‖(w q)⁻¹ * f (z₀ + (r : ℝ) • (yDisk : ℂ))‖ ≤
            (9 / 8 : ℝ) * ‖u.val.1‖
          rw [hvalue]
          calc
            ‖(w q)⁻¹ * (w (chart yDisk).val * u.val.1 (chart yDisk).val)‖ =
                (w (chart yDisk).val / w q) *
                  ‖u.val.1 (chart yDisk).val‖ := by
              rw [norm_mul, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr hwq), norm_mul,
                Real.norm_eq_abs,
                abs_of_pos (costaPhysicalHoleWeight_pos hHM ε hε
                  (chart yDisk).val)]
              field_simp [hwq.ne']
              ring
            _ ≤ (9 / 8 : ℝ) * ‖u.val.1‖ :=
              mul_le_mul hratio hsourceSup (norm_nonneg _) (by norm_num)

    · intro y
      rfl

end SteklovLean.Costa
