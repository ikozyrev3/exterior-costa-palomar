module

public import SteklovLean.Costa.ArticleWeightLipschitz

@[expose] public section

/-! Quantitative interior balls for the actual moving Costa-hole domain.
The radius is expressed in the article weight and its actual Lipschitz
constant; no Euclidean model of the parameter torus is substituted. -/

noncomputable section
namespace SteklovLean.Costa

open Set Metric
open scoped Topology

/-- Fixed fraction of the article weight used for uniform interior balls.
The denominator includes both the global weight Lipschitz constant and the
compact carrier weight bound. -/
noncomputable def costaActualGTInteriorWeightBallScale
    (hHM : HoffmanMeeks1985CostaEmbeddedness) : ℝ :=
  1 / (8 * ((nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) +
    3 * costaArticleScaleRadius hHM + 1))

/-- A point whose article weight is strictly above the physical-hole level
is an interior point of the genuine physical-hole carrier. -/
theorem costaPhysicalHole_strict_weight_mem_interior
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hεscale : ε < costaArticleScaleRadius hHM)
    (p : CostaParameterTorus)
    (hweight : ε < costaArticleSaddleWeight hHM p) :
    p ∈ interior (costaPhysicalHoleDomain ε) := by
  have hscale : ε < costaInvariantTorusSaddleScale p := by
    by_cases hs : costaInvariantTorusSaddleScale p ≤
        2 * costaArticleScaleRadius hHM
    · have heq : costaArticleSaddleWeight hHM p =
        costaInvariantTorusSaddleScale p := by
        change costaScaleProfile (costaArticleScaleRadius hHM)
          (costaArticleScaleRadius_pos hHM)
          (costaInvariantTorusSaddleScale p) = _
        exact costaScaleProfile_eq_self _ _ _
          (costaInvariantTorusSaddleScale_bounds p).1 hs
      rw [heq] at hweight
      exact hweight
    · have hs' : 2 * costaArticleScaleRadius hHM <
        costaInvariantTorusSaddleScale p := lt_of_not_ge hs
      have hR := costaArticleScaleRadius_pos hHM
      linarith [hεscale, hR]
  have hopen : IsOpen {q : CostaParameterTorus |
      ε < costaInvariantTorusSaddleScale q} :=
    isOpen_lt continuous_const costaInvariantTorusSaddleScale_continuous
  have hsubset : {q : CostaParameterTorus |
      ε < costaInvariantTorusSaddleScale q} ⊆ costaPhysicalHoleDomain ε := by
    intro q hq
    change ε < costaInvariantTorusSaddleScale q at hq
    exact le_of_lt hq
  exact (hopen.subset_interior_iff.mpr hsubset) hscale

/-- The actual torus ball around a point with positive clearance from the
physical hole lies in the interior. Its scale is uniform in epsilon and the
center; it depends only on the fixed article weight and its global Lipschitz
constant. -/
theorem costaPhysicalHole_interior_ball_of_weight_gap
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hεscale : ε < costaArticleScaleRadius hHM)
    (q : CostaPhysicalHoleCarrier ε)
    (hweight : ε < costaPhysicalHoleWeight hHM ε q) :
    ball q.val (2 * costaActualGTInteriorWeightBallScale hHM *
        (costaPhysicalHoleWeight hHM ε q - ε)) ⊆
      interior (costaPhysicalHoleDomain ε) := by
  let w : CostaParameterTorus → ℝ := costaArticleSaddleWeight hHM
  let L : ℝ := nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM)
  let W : ℝ := 3 * costaArticleScaleRadius hHM
  let c : ℝ := 2 * costaActualGTInteriorWeightBallScale hHM
  have hL : 0 ≤ L := NNReal.coe_nonneg _
  have hW : 0 < W := by
    dsimp [W]
    positivity [costaArticleScaleRadius_pos hHM]
  have hc : 0 < c := by
    dsimp [c, costaActualGTInteriorWeightBallScale]
    positivity
  have hcdef : c = 1 / (4 * (L + W + 1)) := by
    dsimp [c, costaActualGTInteriorWeightBallScale, L, W]
    field_simp
    ring
  have hcL : c * L ≤ 1 / 2 := by
    rw [hcdef, div_mul_eq_mul_div]
    rw [one_mul]
    change L / (4 * (L + W + 1)) ≤ 1 / 2
    rw [div_le_iff₀ (by positivity [hW])]
    nlinarith [hL, hW]
  have hweight' : ε < w q.val := by
    simpa [w, costaPhysicalHoleWeight] using hweight
  have hweightLip := costaArticleSaddleWeight_lipschitzWith hHM
  intro p hp
  have hweightDiff : |w p - w q.val| ≤ L * dist p q.val := by
    have h := hweightLip.dist_le_mul p q.val
    rw [Real.dist_eq] at h
    change |w p - w q.val| ≤ L * dist p q.val
    simpa [w, L] using h
  have hpweight : ε < w p := by
    by_cases hLzero : L = 0
    · have hdiff0 : |w p - w q.val| = 0 := by
        have hle := hweightDiff
        rw [hLzero, zero_mul] at hle
        exact le_antisymm hle (abs_nonneg _)
      have heq : w p = w q.val := by
        have := abs_eq_zero.mp hdiff0
        linarith
      rw [heq]
      exact hweight'
    · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hLzero)
      have hgap : 0 < w q.val - ε := sub_pos.mpr hweight'
      have hdist : dist p q.val < c * (w q.val - ε) := by
        simpa [Metric.mem_ball, c, w, costaPhysicalHoleWeight] using hp
      have herror : L * dist p q.val < (1 / 2) * (w q.val - ε) := by
        calc
          L * dist p q.val < L * (c * (w q.val - ε)) :=
            mul_lt_mul_of_pos_left hdist hLpos
          _ = (L * c) * (w q.val - ε) := by ring
          _ ≤ (1 / 2) * (w q.val - ε) :=
            mul_le_mul_of_nonneg_right (by nlinarith [hcL]) hgap.le
      have habs := abs_le.mp hweightDiff
      have hsmall : L * dist p q.val < w q.val - ε := by
        calc
          L * dist p q.val < (1 / 2) * (w q.val - ε) := herror
          _ ≤ w q.val - ε := by linarith [hgap]
      have habs' : w q.val - w p < w q.val - ε := by
        have hleft := habs.1
        have hright := habs.2
        linarith [hsmall]
      linarith
  exact costaPhysicalHole_strict_weight_mem_interior hHM ε hεscale p
    (by simpa [w, costaPhysicalHoleWeight] using hpweight)

/-- Interior chart scale for any fixed relative gap above the physical-hole
level. At relative gap `eta = 1`, this is the current Jacobi chart scale. -/
noncomputable def costaActualGTInteriorJacobiBallScaleOfWeightRatio
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (η : ℝ) : ℝ :=
  min (2 * costaActualGTInteriorWeightBallScale hHM * (η / (1 + η)))
    (1 / (64 * Real.pi))

/-- A fixed relative clearance ratio gives an interior ball on the true
physical-hole carrier. The radius is expressed in the actual article weight. -/
theorem costaPhysicalHole_interior_ball_of_weight_ratio
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hε : 0 < ε) (hεscale : ε < costaArticleScaleRadius hHM)
    (η : ℝ) (hη : 0 < η)
    (q : CostaPhysicalHoleCarrier ε)
    (hweight : (1 + η) * ε ≤ costaPhysicalHoleWeight hHM ε q) :
    ball q.val
        (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
          costaPhysicalHoleWeight hHM ε q) ⊆
      interior (costaPhysicalHoleDomain ε) := by
  let w := costaPhysicalHoleWeight hHM ε
  let S := costaActualGTInteriorWeightBallScale hHM
  let c := costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η
  have hden : 0 < 1 + η := by linarith
  have hscale : 0 ≤ S := by
    dsimp [S, costaActualGTInteriorWeightBallScale]
    positivity [costaArticleScaleRadius_pos hHM]
  have hwq : 0 < w q := by
    have hfactor : 0 < 1 + η := hden
    have hprod : 0 < (1 + η) * ε := mul_pos hfactor hε
    exact lt_of_lt_of_le hprod (by simpa [w] using hweight)
  have hweight' : ε < w q := by
    have hprod : ε < (1 + η) * ε := by nlinarith
    exact lt_of_lt_of_le hprod (by simpa [w] using hweight)
  have hgapRatio : (η / (1 + η)) * w q ≤ w q - ε := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).2
    have hweight'' : (1 + η) * ε ≤ w q := by simpa [w] using hweight
    nlinarith
  have hscaleRadius :
      c * w q ≤ 2 * S * (w q - ε) := by
    have hc : c ≤ 2 * S * (η / (1 + η)) := by
      dsimp [c, costaActualGTInteriorJacobiBallScaleOfWeightRatio]
      exact min_le_left _ _
    calc
      c * w q ≤ (2 * S * (η / (1 + η))) * w q :=
        mul_le_mul_of_nonneg_right hc hwq.le
      _ = 2 * S * ((η / (1 + η)) * w q) := by ring
      _ ≤ 2 * S * (w q - ε) :=
        mul_le_mul_of_nonneg_left hgapRatio (by positivity)
  have hgapBall := costaPhysicalHole_interior_ball_of_weight_gap
    hHM ε hεscale q hweight'
  intro p hp
  exact hgapBall (Metric.ball_subset_ball hscaleRadius hp)


end SteklovLean.Costa
