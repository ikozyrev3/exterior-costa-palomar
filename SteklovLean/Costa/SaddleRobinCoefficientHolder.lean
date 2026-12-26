module

public import SteklovLean.Costa.SaddleRobinCoefficientC2

@[expose] public section

/-! Hölder control of the actual rescaled Robin coefficient on fixed saddle
disks, deduced from its value and derivative estimates. -/

noncomputable section
namespace SteklovLean.Costa

open Filter
open scoped Topology NNReal

/-- The rescaled actual Robin coefficient is C² at every point of a fixed
disk once the scale is small enough to keep the whole disk in the saddle
chart. -/
theorem costaSaddleNormalizedRobinCoefficient_rescaled_contDiffAt_on_fixed_ball
    (R : ℝ) (hR : 0 < R) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ ≤ R →
      ContDiffAt ℝ 2 (costaSaddleNormalizedRobinCoefficientRescaled ε) y := by
  have hC2event : ∀ᶠ q : ℂ in 𝓝 0,
      ContDiffAt ℝ 2 costaSaddleNormalizedRobinCoefficient q :=
    costaSaddleNormalizedRobinCoefficient_contDiffAt_zero.eventually (by norm_num)
  obtain ⟨δ, hδ, hC2local⟩ := Metric.eventually_nhds_iff_ball.mp hC2event
  let ε₀ : ℝ := δ * Real.pi / R
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hc : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  let q : ℂ := (ε / Real.pi) • y
  have hqnorm : ‖q‖ = (ε / Real.pi) * ‖y‖ := by
    dsimp [q]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have hqsmall : ‖q‖ < δ := by
    calc
      ‖q‖ = (ε / Real.pi) * ‖y‖ := hqnorm
      _ ≤ (ε / Real.pi) * R := mul_le_mul_of_nonneg_left hy hc.le
      _ = ε * R / Real.pi := by ring
      _ < δ := by
        apply (div_lt_iff₀ Real.pi_pos).2
        have hm := mul_lt_mul_of_pos_right (by simpa [ε₀] using hεsmall) hR
        field_simp [ne_of_gt hR] at hm
        nlinarith
  have hq : q ∈ Metric.ball 0 δ := by
    change dist q 0 < δ
    rw [dist_eq_norm_sub, sub_zero]
    exact hqsmall
  have hbase : ContDiffAt ℝ 2 costaSaddleNormalizedRobinCoefficient q := hC2local q hq
  have hscale : ContDiffAt ℝ 2 (fun z : ℂ ↦ (ε / Real.pi) • z) y := by
    fun_prop
  have hcomp := hbase.comp y hscale
  change ContDiffAt ℝ 2
    (fun z : ℂ ↦ costaSaddleNormalizedRobinCoefficient ((ε / Real.pi) • z)) y
  exact hcomp

/-- The actual normalized Robin coefficient differs from one by a Hölder
error of order `epsilon²` on every fixed closed saddle disk. The Hölder
exponent is explicit and may be any `0 < alpha < 1`. -/
theorem costaSaddleNormalizedRobinCoefficient_rescaled_error_holder
    (R : ℝ) (hR : 0 < R) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      HolderWith (Real.toNNReal (C * ε ^ 2)) α
        (fun y : Metric.closedBall (0 : ℂ) R ↦
          costaSaddleNormalizedRobinCoefficientRescaled ε y - 1) ∧
      (∀ y : Metric.closedBall (0 : ℂ) R,
        |costaSaddleNormalizedRobinCoefficientRescaled ε y - 1| ≤ C * ε ^ 2) := by
  obtain ⟨Kvalue, hKvalue, Kfirst, hKfirst, _Ksecond, _hKsecond,
      εC2, hεC2, hC2bound⟩ :=
    costaSaddleNormalizedRobinCoefficient_rescaled_C2_uniform_bound R hR
  obtain ⟨εreg, hεreg, hregular⟩ :=
    costaSaddleNormalizedRobinCoefficient_rescaled_contDiffAt_on_fixed_ball R hR
  let C : ℝ := max Kfirst (2 * Kvalue)
  have hC : 0 < C := by dsimp [C]; exact lt_of_lt_of_le hKfirst (le_max_left _ _)
  have hCfirst : Kfirst ≤ C := by dsimp [C]; exact le_max_left _ _
  have hCvalue : 2 * Kvalue ≤ C := by dsimp [C]; exact le_max_right _ _
  let ε₀ : ℝ := min εC2 εreg
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  refine ⟨C, hC, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall
  have hεC2' : ε < εC2 := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεreg' : ε < εreg := lt_of_lt_of_le hεsmall (min_le_right _ _)
  let F : ℂ → ℝ := costaSaddleNormalizedRobinCoefficientRescaled ε
  let S : Set ℂ := Metric.closedBall 0 R
  have hFregular (z : ℂ) (hz : z ∈ S) : ContDiffAt ℝ 2 F z := by
    have hz' : ‖z‖ ≤ R := by
      simpa [S, Metric.mem_closedBall, dist_zero_right] using hz
    simpa [F] using hregular ε hε hεreg' z hz'
  have hFdiff : ∀ z : ℂ, z ∈ S → DifferentiableAt ℝ F z := by
    intro z hz
    exact (hFregular z hz).differentiableAt (by norm_num)
  have hFderivBound : ∀ z : ℂ, z ∈ S → ‖fderiv ℝ F z‖ ≤ Kfirst * ε ^ 2 := by
    intro z hz
    have hz' : ‖z‖ ≤ R := by
      simpa [S, Metric.mem_closedBall, dist_zero_right] using hz
    have hest := hC2bound ε z hε hεC2' hz'
    simpa [F, norm_iteratedFDeriv_one] using hest.2.1
  have hFvalueBound (z : ℂ) (hz : ‖z‖ ≤ R) : |F z - 1| ≤ Kvalue * ε ^ 2 := by
    have hest := hC2bound ε z hε hεC2' hz
    simpa [F] using hest.1
  have hLipschitz : ∀ x y : Metric.closedBall (0 : ℂ) R,
      |F x - F y| ≤ Kfirst * ε ^ 2 * dist x y := by
    intro x y
    have hx : x.val ∈ S := x.property
    have hy : y.val ∈ S := y.property
    have hmv := (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_fderiv_le
      (f := F) (C := Kfirst * ε ^ 2) hFdiff hFderivBound hx hy
    have hdist : dist x y = ‖x.val - y.val‖ := by
      change dist x.val y.val = ‖x.val - y.val‖
      exact dist_eq_norm x.val y.val
    calc
      |F x.val - F y.val| = ‖F y.val - F x.val‖ := by
        rw [← Real.norm_eq_abs, norm_sub_rev]
      _ ≤ Kfirst * ε ^ 2 * ‖y.val - x.val‖ := hmv
      _ = Kfirst * ε ^ 2 * dist x y := by rw [hdist, norm_sub_rev]
  have herrorDist : ∀ x y : Metric.closedBall (0 : ℂ) R,
      dist (F x - 1) (F y - 1) = |F x - F y| := by
    intro x y
    rw [dist_eq_norm, Real.norm_eq_abs]
    congr 1
    ring
  let f : Metric.closedBall (0 : ℂ) R → ℝ := fun y ↦ F y - 1
  have hbound : ∀ x y : Metric.closedBall (0 : ℂ) R,
      dist (f x) (f y) ≤ (C * ε ^ 2) * dist x y ^ (α : ℝ) := by
    intro x y
    have hd : 0 ≤ dist x y := dist_nonneg
    by_cases hsmall : dist x y ≤ 1
    · have hpow : dist x y ≤ dist x y ^ (α : ℝ) := by
        by_cases heq : dist x y = 0
        · rw [heq, Real.zero_rpow (by exact_mod_cast hα.ne')]
        · have hpos : 0 < dist x y := lt_of_le_of_ne hd (Ne.symm heq)
          simpa only [Real.rpow_one] using
            (Real.rpow_le_rpow_of_exponent_ge hpos hsmall
              (show (α : ℝ) ≤ 1 by exact_mod_cast hα1.le))
      rw [herrorDist]
      calc
        |F x - F y| ≤ Kfirst * ε ^ 2 * dist x y := hLipschitz x y
        _ ≤ Kfirst * ε ^ 2 * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ (C * ε ^ 2) * dist x y ^ (α : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCfirst (sq_nonneg ε))
            (Real.rpow_nonneg hd _)
    · have hpow : 1 ≤ dist x y ^ (α : ℝ) := by
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hsmall) α.coe_nonneg
      have hx : ‖x.val‖ ≤ R := by
        have hxmem : x.val ∈ S := x.property
        have hx' : dist x.val 0 ≤ R := by
          simpa only [S, Metric.mem_closedBall] using hxmem
        simpa only [dist_zero_right] using hx'
      have hy : ‖y.val‖ ≤ R := by
        have hymem : y.val ∈ S := y.property
        have hy' : dist y.val 0 ≤ R := by
          simpa only [S, Metric.mem_closedBall] using hymem
        simpa only [dist_zero_right] using hy'
      rw [herrorDist]
      calc
        |F x - F y| = |(F x - 1) - (F y - 1)| := by congr 1; ring
        _ ≤ |F x - 1| + |F y - 1| := by
          calc
            _ = |(F x - 1) + -(F y - 1)| := by congr 1
            _ ≤ |F x - 1| + |-(F y - 1)| := abs_add_le _ _
            _ = |F x - 1| + |F y - 1| := by rw [abs_neg]
        _ ≤ Kvalue * ε ^ 2 + Kvalue * ε ^ 2 :=
          add_le_add (hFvalueBound x.val hx) (hFvalueBound y.val hy)
        _ = (2 * Kvalue) * ε ^ 2 := by ring
        _ ≤ C * ε ^ 2 := mul_le_mul_of_nonneg_right hCvalue (sq_nonneg ε)
        _ ≤ (C * ε ^ 2) * dist x y ^ (α : ℝ) :=
          le_mul_of_one_le_right (by positivity) hpow
  have hCcast : (Real.toNNReal (C * ε ^ 2) : ℝ) = C * ε ^ 2 :=
    Real.coe_toNNReal _ (by positivity)
  refine ⟨?_, ?_⟩
  · apply compactHolderWith_of_dist_bound α (Real.toNNReal (C * ε ^ 2)) f
    intro x y
    change dist (f x) (f y) ≤ (Real.toNNReal (C * ε ^ 2) : ℝ) * dist x y ^ (α : ℝ)
    rw [hCcast]
    exact hbound x y
  · intro y
    have hy : ‖y.val‖ ≤ R := by
      have hymem : y.val ∈ S := y.property
      have hy' : dist y.val 0 ≤ R := by
        simpa only [S, Metric.mem_closedBall] using hymem
      simpa only [dist_zero_right] using hy'
    have hvalue := hC2bound ε y.val hε hεC2' hy
    have hKle : Kvalue ≤ C := by linarith [hCvalue, hKvalue]
    calc
      |costaSaddleNormalizedRobinCoefficientRescaled ε y.val - 1| ≤
          Kvalue * ε ^ 2 := hvalue.1
      _ ≤ C * ε ^ 2 := mul_le_mul_of_nonneg_right hKle (sq_nonneg ε)

end SteklovLean.Costa
