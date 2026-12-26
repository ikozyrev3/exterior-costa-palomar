module

public import SteklovLean.Costa.ActualGTUniformReconstructedHessian

@[expose] public section

/-! A local Hessian estimate on balls proportional to the actual article
weight controls every article Holder pair. Nearby endpoints use the local
estimate at one endpoint; separated endpoints use the weighted pointwise
bound and the exact article-ball weight comparison. -/

noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa

open Metric
open scoped NNReal

/-- Globalize a weight-scaled local Holder estimate to the exact local pairs
used by the article's weighted Holder norm. The endpoint weights are those of
the actual pair center's article ball; the only geometric comparison required
is the proved factor-two estimate on that ball. -/
theorem costaActualGT_local_weighted_hessian_holder_controls_article_pairs
    {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ≥0) (w : X → ℝ) (H : X → F)
    (c K N : ℝ) (hα : 0 < α)
    (hc : 0 < c) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hw : ∀ x, 0 < w x)
    (hweight : ∀ q x, dist x q < w q / (8 * Real.pi) → w q ≤ 2 * w x)
    (hpoint : ∀ x, w x * ‖H x‖ ≤ N)
    (hlocal : ∀ q x y,
      x ∈ ball q (c * w q) → y ∈ ball q (c * w q) →
        ‖H x - H y‖ ≤
          (K * N / w q ^ (1 + (α : ℝ))) * dist x y ^ (α : ℝ)) :
    ∀ p : LocalWeightedHolderPairs X (fun x => w x / (8 * Real.pi)),
      ‖localWeightedHolderDifference α
        (fun x => w x ^ (1 + (α : ℝ)))
        (fun x => w x / (8 * Real.pi)) H p‖ ≤
        max (K * 2 ^ (1 + (α : ℝ)))
          (4 * (2 / c) ^ (α : ℝ)) * N := by
  intro p
  let q := p.val.1
  let x := p.val.2.1
  let y := p.val.2.2
  have hp := p.property
  have hxy : x ≠ y := by simpa [x, y] using hp.1
  have hxArticle : dist x q < w q / (8 * Real.pi) := by
    simpa [q, x] using hp.2.1
  have hyArticle : dist y q < w q / (8 * Real.pi) := by
    simpa [q, y] using hp.2.2
  have hwq : 0 < w q := hw q
  have hwx : 0 < w x := hw x
  have hwy : 0 < w y := hw y
  have hqx : w q ≤ 2 * w x := hweight q x hxArticle
  have hqy : w q ≤ 2 * w y := hweight q y hyArticle
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have hdα : 0 < dist x y ^ (α : ℝ) := Real.rpow_pos_of_pos hd _
  have hqβ : 0 < w q ^ (1 + (α : ℝ)) :=
    Real.rpow_pos_of_pos hwq _
  have hxβ : 0 < w x ^ (1 + (α : ℝ)) :=
    Real.rpow_pos_of_pos hwx _
  have hqβnonneg : 0 ≤ w q ^ (1 + (α : ℝ)) := hqβ.le
  have hratioX : w q / w x ≤ 2 := (div_le_iff₀ hwx).2 (by nlinarith)
  have hratioY : w q / w y ≤ 2 := (div_le_iff₀ hwy).2 (by nlinarith)
  have hratioXPow : (w q / w x) ^ (1 + (α : ℝ)) ≤
      2 ^ (1 + (α : ℝ)) :=
    Real.rpow_le_rpow (div_nonneg hwq.le hwx.le) hratioX (by positivity)
  have hnormFormula :
      ‖localWeightedHolderDifference α
        (fun z => w z ^ (1 + (α : ℝ)))
        (fun z => w z / (8 * Real.pi)) H p‖ =
        w q ^ (1 + (α : ℝ)) * ‖H x - H y‖ /
          dist x y ^ (α : ℝ) := by
    simpa [q, x, y] using localWeightedHolderDifference_norm α
      (fun z => w z ^ (1 + (α : ℝ)))
      (fun z => w z / (8 * Real.pi))
      (by intro z; exact Real.rpow_nonneg (hw z).le _)
      H p
  by_cases hnear : dist x y < c * w x
  · have hxball : x ∈ ball x (c * w x) := mem_ball_self (mul_pos hc hwx)
    have hyball : y ∈ ball x (c * w x) := by
      simpa only [mem_ball, dist_comm] using hnear
    have hlocalxy := hlocal x x y hxball hyball
    have hratioPow :
        w q ^ (1 + (α : ℝ)) / w x ^ (1 + (α : ℝ)) ≤
          2 ^ (1 + (α : ℝ)) := by
      rw [← Real.div_rpow hwq.le hwx.le]
      exact hratioXPow
    rw [hnormFormula]
    have hlocalNum : w q ^ (1 + (α : ℝ)) * ‖H x - H y‖ ≤
        w q ^ (1 + (α : ℝ)) *
          ((K * N / w x ^ (1 + (α : ℝ))) *
            dist x y ^ (α : ℝ)) :=
      mul_le_mul_of_nonneg_left hlocalxy hqβnonneg
    calc
      w q ^ (1 + (α : ℝ)) * ‖H x - H y‖ /
          dist x y ^ (α : ℝ) ≤
        w q ^ (1 + (α : ℝ)) *
          ((K * N / w x ^ (1 + (α : ℝ))) *
            dist x y ^ (α : ℝ)) /
          dist x y ^ (α : ℝ) :=
        div_le_div_of_nonneg_right hlocalNum hdα.le
      _ = (K * N) *
          (w q ^ (1 + (α : ℝ)) / w x ^ (1 + (α : ℝ))) := by
        field_simp [ne_of_gt hdα, ne_of_gt hxβ]
      _ ≤ (K * N) * 2 ^ (1 + (α : ℝ)) :=
        mul_le_mul_of_nonneg_left hratioPow (mul_nonneg hK hN)
      _ ≤ max (K * 2 ^ (1 + (α : ℝ)))
            (4 * (2 / c) ^ (α : ℝ)) * N := by
        calc
          (K * N) * 2 ^ (1 + (α : ℝ)) =
              (K * 2 ^ (1 + (α : ℝ))) * N := by ring
          _ ≤ max (K * 2 ^ (1 + (α : ℝ)))
                (4 * (2 / c) ^ (α : ℝ)) * N :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hN
  · have hfar : c * w x ≤ dist x y := le_of_not_gt hnear
    have hratioDist : w q / dist x y ≤ 2 / c := by
      rw [div_le_div_iff₀ hd hc]
      nlinarith [hfar, hqx]
    have hratioDistPow : (w q / dist x y) ^ (α : ℝ) ≤
        (2 / c) ^ (α : ℝ) :=
      Real.rpow_le_rpow (div_nonneg hwq.le hd.le) hratioDist hα.le
    have hxNorm : ‖H x‖ ≤ N / w x :=
      (le_div_iff₀ hwx).2 (by nlinarith [hpoint x])
    have hyNorm : ‖H y‖ ≤ N / w y :=
      (le_div_iff₀ hwy).2 (by nlinarith [hpoint y])
    have hxInv : N / w x ≤ 2 * N / w q := by
      rw [div_le_div_iff₀ hwx hwq]
      nlinarith [hN]
    have hyInv : N / w y ≤ 2 * N / w q := by
      rw [div_le_div_iff₀ hwy hwq]
      nlinarith [hN]
    have hnormDiff : ‖H x - H y‖ ≤ 4 * N / w q := by
      calc
        ‖H x - H y‖ ≤ ‖H x‖ + ‖H y‖ := norm_sub_le _ _
        _ ≤ 2 * N / w q + 2 * N / w q := add_le_add
          (hxNorm.trans hxInv) (hyNorm.trans hyInv)
        _ = 4 * N / w q := by ring
    have hpowSplit : w q ^ (1 + (α : ℝ)) =
        w q * w q ^ (α : ℝ) := by
      rw [Real.rpow_add hwq, Real.rpow_one]
    rw [hnormFormula]
    have hnum : w q ^ (1 + (α : ℝ)) * ‖H x - H y‖ ≤
        w q ^ (1 + (α : ℝ)) * (4 * N / w q) :=
      mul_le_mul_of_nonneg_left hnormDiff hqβnonneg
    calc
      w q ^ (1 + (α : ℝ)) * ‖H x - H y‖ /
          dist x y ^ (α : ℝ) ≤
        w q ^ (1 + (α : ℝ)) * (4 * N / w q) /
          dist x y ^ (α : ℝ) :=
        div_le_div_of_nonneg_right hnum hdα.le
      _ = 4 * N * (w q / dist x y) ^ (α : ℝ) := by
        rw [hpowSplit]
        calc
          w q * w q ^ (α : ℝ) * (4 * N / w q) /
            dist x y ^ (α : ℝ) =
            4 * N * (w q ^ (α : ℝ) / dist x y ^ (α : ℝ)) := by
              field_simp [ne_of_gt hwq, ne_of_gt hdα]
          _ = 4 * N * (w q / dist x y) ^ (α : ℝ) := by
            rw [← Real.div_rpow hwq.le hd.le]
      _ ≤ 4 * N * (2 / c) ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_left hratioDistPow (by positivity)
      _ ≤ max (K * 2 ^ (1 + (α : ℝ)))
            (4 * (2 / c) ^ (α : ℝ)) * N := by
        calc
          4 * N * (2 / c) ^ (α : ℝ) =
              (4 * (2 / c) ^ (α : ℝ)) * N := by ring
          _ ≤ max (K * 2 ^ (1 + (α : ℝ)))
                (4 * (2 / c) ^ (α : ℝ)) * N :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hN


/-- The six-slot GT data size has one chart-independent majorant: the actual
weighted-value supremum, the actual weighted Jacobi-target norm, and the
intrinsic article Robin Z datum. The boundary slot is independent of the
chosen GT chart by the exact identity carried by its assembly witness. -/
theorem costaActualGTReconstructedPhysicalHessianArticleDataSize_le_common_XYZ_data
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (t₀ : ℝ) (K : CostaGTFlatObliqueControls)
    (W : CostaActualGTChartAssembly hHM ε hε α u t₀ K) :
    (costaActualGTReconstructedPhysicalHessianArticleDataSize
      hHM ε hε K α u t₀ W : ℝ) ≤
      ((1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
          (3 / (32 * Real.pi))) +
        1 / (4 * Real.pi ^ 2) + 22) *
        (‖u.val.1‖ +
          ‖costaWeightedHoleJacobi hHM ε hε W.epsilon_target α
            (W.alpha_eq ▸ K.alpha_lt_one).le u‖ +
          costaActualGTArticleRobinZData hHM ε hε W.epsilon_robin α
            (W.alpha_eq ▸ K.alpha_lt_one).le u) := by
  let U : ℝ := ‖u.val.1‖
  let T : ℝ := ‖costaWeightedHoleJacobi hHM ε hε W.epsilon_target α
    (W.alpha_eq ▸ K.alpha_lt_one).le u‖
  let Z : ℝ := costaActualGTArticleRobinZData hHM ε hε W.epsilon_robin α
    (W.alpha_eq ▸ K.alpha_lt_one).le u
  let A : ℝ := 1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
    (3 / (32 * Real.pi))
  let B : ℝ := 1 / (4 * Real.pi ^ 2)
  let D : ℝ := A + B + 22
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hZ : 0 ≤ Z := by
    dsimp [Z, costaActualGTArticleRobinZData]
    positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hDA : A ≤ D := by dsimp [D]; linarith [hB]
  have hDB : B ≤ D := by dsimp [D]; linarith [hA]
  have hD22 : 22 ≤ D := by dsimp [D]; linarith [hA, hB]
  have hboundary : (W.problem.boundarySup : ℝ) = Z := by
    simpa [Z] using W.problem_boundary_sup_eq_robin_data
  have hdataCast :
      (costaActualGTReconstructedPhysicalHessianArticleDataSize
        hHM ε hε K α u t₀ W : ℝ) = A * U + B * T + 22 * Z := by
    unfold costaActualGTReconstructedPhysicalHessianArticleDataSize
    rw [Real.coe_toNNReal _ (by rw [hboundary]; positivity)]
    simp only [U, T, Z, A, B, hboundary]
  rw [hdataCast]
  dsimp [D]
  calc
    A * U + B * T + 22 * Z ≤ D * U + D * T + D * Z := by
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right hDA hU)
        (mul_le_mul_of_nonneg_right hDB hT))
        (mul_le_mul_of_nonneg_right hD22 hZ)
    _ = (A + B + 22) * (U + T + Z) := by ring


end SteklovLean.Costa
