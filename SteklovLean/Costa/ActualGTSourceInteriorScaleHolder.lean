module

public import SteklovLean.Costa.PhysicalHoleInteriorWeightBalls
public import SteklovLean.Costa.WeightedHoleJacobiReading

@[expose] public section

/-! Uniform local Holder control at interior points whose actual article
weight is separated from the physical boundary level. -/

noncomputable section
namespace SteklovLean.Costa

open Set Metric
open scoped Topology ContDiff NNReal
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup
  boundaryHessianCovectorNormedSpace boundaryHessianTensorNormedAddCommGroup
  boundaryHessianTensorNormedSpace

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 8000000

/-- Any carrier point whose true article weight exceeds the physical level
has an interior ball whose radius is a fixed fraction of its weight clearance.
The actual weighted source-value reading is Lipschitz there. The ball lies
in the genuine interior lift; its estimate comes from the derivative
component of the weighted C2 source norm and the flat square-torus quotient
metric. -/
theorem costaActualWeightedSourceValue_lipschitzOnWith_interior_weight_gap_ball
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε)
    (hweight : ε < costaPhysicalHoleWeight hHM ε q) :
    LipschitzOnWith (Real.toNNReal ‖u‖)
      (costaWeightedSourceValueContinuousOperator hHM ε hε α u)
      (ball q (2 * costaActualGTInteriorWeightBallScale hHM *
        (costaPhysicalHoleWeight hHM ε q - ε))) := by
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
  have hWq : costaPhysicalHoleWeight hHM ε q ≤ W :=
    costaPhysicalHoleWeight_upper_bound hHM ε q
  have hrad : c * costaPhysicalHoleWeight hHM ε q < 1 / 4 := by
    calc
      c * costaPhysicalHoleWeight hHM ε q ≤ c * W :=
        mul_le_mul_of_nonneg_left hWq hc.le
      _ < 1 / 4 := by
        rw [hcdef, div_mul_eq_mul_div]
        rw [one_mul]
        change W / (4 * (L + W + 1)) < 1 / 4
        rw [div_lt_iff₀ (by positivity [hW])]
        nlinarith [hL, hW]
  let z₀ : ℂ := Quotient.out q.val
  have hz₀ : costaTorusProjection z₀ = q.val := Quotient.out_eq q.val
  have hweight' : ε < w q.val := by
    simpa [w, costaPhysicalHoleWeight] using hweight
  have hgradientNorm : ‖u.val.2.1‖ ≤ ‖u‖ := by
    change ‖u.val.2.1‖ ≤
      max ‖u.val.1‖ (max ‖u.val.2.1‖ ‖u.val.2.2‖)
    calc
      ‖u.val.2.1‖ ≤ max ‖u.val.2.1‖ ‖u.val.2.2‖ := le_max_left _ _
      _ ≤ max ‖u.val.1‖ (max ‖u.val.2.1‖ ‖u.val.2.2‖) := le_max_right _ _
  have hballInterior : ∀ z : ℂ,
      z ∈ ball z₀ (c * (costaPhysicalHoleWeight hHM ε q - ε)) →
      z ∈ costaPhysicalHoleInteriorLift ε := by
    intro z hz
    have hzdist : dist (costaTorusProjection z) q.val ≤ dist z z₀ := by
      rw [show q.val = costaTorusProjection z₀ from hz₀.symm]
      change dist (z : CostaParameterTorus) (z₀ : CostaParameterTorus) ≤ dist z z₀
      rw [costaTorus_dist_coe]
      calc
        infDist (z - z₀) (squareLattice : Set ℂ) ≤ dist (z - z₀) 0 :=
          infDist_le_dist_of_mem (x := z - z₀)
            (show (0 : ℂ) ∈ (squareLattice : Set ℂ) from zero_mem _)
        _ = dist z z₀ := by
          rw [dist_eq_norm, dist_eq_norm]
          congr 1
          ring
    have htorusdist : dist (costaTorusProjection z) q.val <
        c * (costaPhysicalHoleWeight hHM ε q - ε) := hzdist.trans_lt hz
    have hpball : costaTorusProjection z ∈
        ball q.val (2 * costaActualGTInteriorWeightBallScale hHM *
          (costaPhysicalHoleWeight hHM ε q - ε)) := by
      simpa only [Metric.mem_ball, c] using htorusdist
    have hpinterior := costaPhysicalHole_interior_ball_of_weight_gap
      hHM ε hεscale q hweight' hpball
    exact hpinterior
  let f := localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1
  let F := openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε) f
  have hregular : ContDiffOn ℝ 2 F (costaPhysicalHoleInteriorLift ε) := by
    simpa only [F, f] using costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u
  have hdiff : ∀ z : ℂ,
      z ∈ ball z₀ (c * (costaPhysicalHoleWeight hHM ε q - ε)) →
      DifferentiableAt ℝ F z := by
    intro z hz
    have hzS := hballInterior z hz
    exact (hregular.contDiffAt
      ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hzS)).differentiableAt
        (by norm_num)
  have hderiv : ∀ z : ℂ,
      z ∈ ball z₀ (c * (costaPhysicalHoleWeight hHM ε q - ε)) →
      ‖fderiv ℝ F z‖ ≤ ‖u‖ := by
    intro z hz
    have hzS := hballInterior z hz
    let z' : costaPhysicalHoleInteriorLift ε := ⟨z, hzS⟩
    change ‖fderiv ℝ
      (openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε)
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)) z‖ ≤ ‖u‖
    rw [weightedOpenC2Graph_fderiv α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε)
      (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε) u z']
    exact (u.val.2.1.norm_coe_le_norm
      (costaPhysicalHoleInteriorReading ε z')).trans hgradientNorm
  have hFLip : LipschitzOnWith (Real.toNNReal ‖u‖) F
      (ball z₀ (c * (costaPhysicalHoleWeight hHM ε q - ε))) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz t ht
    rw [dist_eq_norm]
    simpa only [dist_eq_norm, Real.coe_toNNReal _ (norm_nonneg u), norm_sub_rev] using
      (convex_ball z₀ (c * (costaPhysicalHoleWeight hHM ε q - ε))).norm_image_sub_le_of_norm_fderiv_le
        hdiff hderiv hz ht
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp t ht
  have hpball : dist p.val q.val <
      c * (costaPhysicalHoleWeight hHM ε q - ε) := by
    simpa only [Metric.mem_ball, Subtype.dist_eq] using hp
  have htball : dist t.val q.val <
      c * (costaPhysicalHoleWeight hHM ε q - ε) := by
    simpa only [Metric.mem_ball, Subtype.dist_eq] using ht
  obtain ⟨z, hzp, hzd⟩ := costaTorusProjection_exists_lift_in_ball
    p.val z₀ (by simpa only [hz₀] using hpball)
  obtain ⟨v, hvp, hvd⟩ := costaTorusProjection_exists_lift_in_ball
    t.val z₀ (by simpa only [hz₀] using htball)
  have hzball : z ∈ ball z₀ (c * (costaPhysicalHoleWeight hHM ε q - ε)) := hzd
  have hvball : v ∈ ball z₀ (c * (costaPhysicalHoleWeight hHM ε q - ε)) := hvd
  have hzS := hballInterior z hzball
  have hvS := hballInterior v hvball
  have hreadz : F z = costaWeightedSourceValueContinuousOperator hHM ε hε α u p := by
    change openLiftReading _ _ f z = f p
    rw [openLiftReading_mem _ _ f ⟨z, hzS⟩]
    congr 1
    apply Subtype.ext
    exact hzp
  have hreadv : F v = costaWeightedSourceValueContinuousOperator hHM ε hε α u t := by
    change openLiftReading _ _ f v = f t
    rw [openLiftReading_mem _ _ f ⟨v, hvS⟩]
    congr 1
    apply Subtype.ext
    exact hvp
  have hnorm : ‖z - v‖ ≤ 1 / 2 := by
    have hvd' : dist z₀ v <
        c * (costaPhysicalHoleWeight hHM ε q - ε) := by
      rw [dist_comm]
      exact hvd
    have hsum : dist z z₀ + dist z₀ v <
        2 * (c * costaPhysicalHoleWeight hHM ε q) := by
      calc
        dist z z₀ + dist z₀ v <
            2 * (c * (costaPhysicalHoleWeight hHM ε q - ε)) := by
              simpa [two_mul] using add_lt_add hzd hvd'
        _ ≤ 2 * (c * costaPhysicalHoleWeight hHM ε q) := by
          gcongr
          linarith [hε]
    have htri := dist_triangle z z₀ v
    have hdist : dist z v < 1 / 2 := by
      calc
        dist z v ≤ dist z z₀ + dist z₀ v := htri
        _ < 2 * (c * costaPhysicalHoleWeight hHM ε q) := hsum
        _ < 1 / 2 := by linarith [hrad]
    rw [dist_eq_norm] at hdist
    exact hdist.le
  have hprojDist :
      dist (costaTorusProjection z) (costaTorusProjection v) = dist z v :=
    costaTorusProjection_dist_eq_of_norm_sub_le hnorm
  have hquot : dist p.val t.val = dist z v := by
    rw [← hzp, ← hvp]
    exact hprojDist
  calc
    dist (costaWeightedSourceValueContinuousOperator hHM ε hε α u p)
        (costaWeightedSourceValueContinuousOperator hHM ε hε α u t) =
        dist (F z) (F v) := by rw [hreadz, hreadv]
    _ ≤ (Real.toNNReal ‖u‖ : ℝ) * dist z v :=
      hFLip.dist_le_mul z hzball v hvball
    _ = (Real.toNNReal ‖u‖ : ℝ) * dist p t := by
      rw [Subtype.dist_eq, ← hquot]


end SteklovLean.Costa
