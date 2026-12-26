module

public import SteklovLean.Costa.SaddleArticleGraphSide
public import SteklovLean.Costa.SaddleScaleSquaredRegularity

@[expose] public section

/-! The scale-squared Hessian estimate in the article's genuine affine
tangent-normal chart. -/

noncomputable section
namespace SteklovLean.Costa

open Metric
open scoped ContDiff

/-- The actual tangent-normal frame has operator norm at most twice its
speed factor when both frame directions have norm at most one. -/
theorem costaArticleGraphFrameLinearMap_norm_le
    (v : ℝ) (u n : ℂ) (hu : ‖u‖ ≤ 1) (hn : ‖n‖ ≤ 1) :
    ‖costaArticleGraphFrameLinearMap v u n‖ ≤ 2 * |v| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  rw [costaArticleGraphFrameLinearMap_apply]
  have hp₁ : |p.1| ≤ ‖p‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_fst_le p
  have hp₂ : |p.2| ≤ ‖p‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_snd_le p
  have hterm₁ : ‖(v * p.1) • u‖ ≤ |v * p.1| := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |v * p.1| * ‖u‖ ≤ |v * p.1| * 1 :=
        mul_le_mul_of_nonneg_left hu (abs_nonneg _)
      _ = |v * p.1| := mul_one _
  have hterm₂ : ‖(v * p.2) • n‖ ≤ |v * p.2| := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |v * p.2| * ‖n‖ ≤ |v * p.2| * 1 :=
        mul_le_mul_of_nonneg_left hn (abs_nonneg _)
      _ = |v * p.2| := mul_one _
  calc
    ‖(v * p.1) • u + (v * p.2) • n‖ ≤
        ‖(v * p.1) • u‖ + ‖(v * p.2) • n‖ := norm_add_le _ _
    _ ≤ |v * p.1| + |v * p.2| := add_le_add hterm₁ hterm₂
    _ = |v| * |p.1| + |v| * |p.2| := by rw [abs_mul, abs_mul]
    _ ≤ |v| * ‖p‖ + |v| * ‖p‖ := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hp₁ (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hp₂ (abs_nonneg _))
    _ = (2 * |v|) * ‖p‖ := by ring

/-- For the actual normalized tangent and normal, the article chart
differential is bounded by `4 epsilon / pi` whenever the physical boundary
speed is at most two. -/
theorem costaArticleGraphAffineMap_linear_norm_le_of_speed
    (γ : ℝ → ℂ) (t₀ ε : ℝ) (hε : 0 < ε)
    (hspeed : 0 < ‖deriv γ t₀‖)
    (hspeedUpper : ‖deriv γ t₀‖ ≤ 2) :
    ‖(ε / Real.pi) • costaArticleGraphFrameLinearMap
      (‖deriv γ t₀‖)
      ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀)
      (Complex.I * ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀))‖ ≤
        (4 / Real.pi) * ε := by
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n : ℂ := Complex.I * u
  have hv : 0 < v := hspeed
  have hvle : v ≤ 2 := hspeedUpper
  have hu : ‖u‖ = 1 := by
    calc
      ‖u‖ = |v⁻¹| * ‖deriv γ t₀‖ := norm_smul _ _
      _ = v⁻¹ * v := by rw [abs_of_pos (inv_pos.mpr hv), show ‖deriv γ t₀‖ = v from rfl]
      _ = 1 := inv_mul_cancel₀ hv.ne'
  have hn : ‖n‖ = 1 := by
    dsimp [n]
    rw [norm_mul, Complex.norm_I, hu]
    norm_num
  have hframe := costaArticleGraphFrameLinearMap_norm_le v u n hu.le hn.le
  have hκ : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  have hκnorm : |ε / Real.pi| = ε / Real.pi := abs_of_pos hκ
  have hvabs : |v| ≤ 2 := by rw [abs_of_pos hv]; exact hvle
  calc
    ‖(ε / Real.pi) • costaArticleGraphFrameLinearMap v u n‖ =
        |ε / Real.pi| * ‖costaArticleGraphFrameLinearMap v u n‖ := norm_smul _ _
    _ = (ε / Real.pi) * ‖costaArticleGraphFrameLinearMap v u n‖ := by rw [hκnorm]
    _ ≤ (ε / Real.pi) * (2 * |v|) :=
      mul_le_mul_of_nonneg_left hframe hκ.le
    _ ≤ (ε / Real.pi) * (2 * 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hvabs (show 0 ≤ (2 : ℝ) by norm_num)) hκ.le
    _ = (ε / Real.pi) * 4 := by norm_num
    _ = (4 / Real.pi) * ε := by ring

/-- A bounded article chart lies in the fixed saddle disk once its scale is
small compared with the base point and coordinate bounds. The source point
and the actual tangent-normal differential are both retained in the estimate. -/
theorem costaArticleGraphAffineMap_mem_ball_of_bounds
    (γ : ℝ → ℂ) (t₀ ε M R δ : ℝ) (p : ℝ × ℝ)
    (hε : 0 < ε) (hspeed : 0 < ‖deriv γ t₀‖)
    (hspeedUpper : ‖deriv γ t₀‖ ≤ 2)
    (hbase : ‖γ t₀‖ ≤ M) (hp : ‖p‖ ≤ R)
    (hsmall : ε * (M + 4 * R) / Real.pi < δ) :
    costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega p ∈
      Metric.ball omega δ := by
  have hκ : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  have hκabs : |ε / Real.pi| = ε / Real.pi := abs_of_pos hκ
  let A : (ℝ × ℝ) →L[ℝ] ℂ :=
    (ε / Real.pi) • costaArticleGraphFrameLinearMap
      (‖deriv γ t₀‖)
      ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀)
      (Complex.I * ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀))
  have hA : ‖A‖ ≤ (4 / Real.pi) * ε := by
    exact costaArticleGraphAffineMap_linear_norm_le_of_speed
      γ t₀ ε hε hspeed hspeedUpper
  have hbaseNorm : ‖(ε / Real.pi) • γ t₀‖ ≤ (ε / Real.pi) * M := by
    rw [norm_smul, Real.norm_eq_abs, hκabs]
    exact mul_le_mul_of_nonneg_left hbase hκ.le
  have hlinearNorm : ‖A p‖ ≤ ((4 / Real.pi) * ε) * R := by
    calc
      ‖A p‖ ≤ ‖A‖ * ‖p‖ := A.le_opNorm p
      _ ≤ ((4 / Real.pi) * ε) * R :=
        mul_le_mul hA hp (norm_nonneg p) (by positivity)
  have hdiff :
      costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega p - omega =
        (ε / Real.pi) • γ t₀ + A p := by
    simp [A, costaArticleGraphAffineMap, costaArticleGraphFrameLinearMap,
      ContinuousLinearMap.smulRight_apply]
    abel
  rw [Metric.mem_ball, dist_eq_norm, hdiff]
  calc
    ‖(ε / Real.pi) • γ t₀ + A p‖ ≤
        ‖(ε / Real.pi) • γ t₀‖ + ‖A p‖ := norm_add_le _ _
    _ ≤ (ε / Real.pi) * M + ((4 / Real.pi) * ε) * R :=
      add_le_add hbaseNorm hlinearNorm
    _ = ε * (M + 4 * R) / Real.pi := by ring
    _ < δ := hsmall

/-- In the actual article tangent-normal chart, the squared Costa physical
level has an `O(epsilon^2)` Hessian wherever the affine chart stays in the
fixed saddle neighborhood. The chart differential bound is explicit input;
the estimate itself follows from the actual Costa immersion germ. -/
theorem costaArticleGraphSquaredLevel_hessian_bound :
    ∃ C > 0, ∃ δ > 0, ∀ (γ : ℝ → ℂ) (t₀ ε D : ℝ),
      0 < ε → 0 < D → ∀ p : ℝ × ℝ,
      costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega p ∈
          Metric.ball omega δ →
      ‖(ε / Real.pi) • costaArticleGraphFrameLinearMap
          (‖deriv γ t₀‖)
          ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀)
          (Complex.I * ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀))‖ ≤ D * ε →
      ‖iteratedFDeriv ℝ 2
          (fun q : ℝ × ℝ ↦ costaInvariantSaddleScaleLiftSquared
            (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega q)) p‖ ≤
        C * D ^ 2 * ε ^ 2 := by
  obtain ⟨C, hC, δH, hδH, hHessian⟩ :=
    costaInvariantSaddleScaleLiftSquared_hessian_locally_bounded
  obtain ⟨δS, hδS, hsmooth⟩ :=
    costaInvariantSaddleScaleLiftSquared_contDiffOn_saddle_ball
  let δ : ℝ := min δH δS
  have hδ : 0 < δ := by dsimp [δ]; exact lt_min hδH hδS
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro γ t₀ ε D hε hD p hpoint hA
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n : ℂ := Complex.I * u
  let A : (ℝ × ℝ) →L[ℝ] ℂ :=
    (ε / Real.pi) • costaArticleGraphFrameLinearMap v u n
  let b : ℂ := omega + (ε / Real.pi) • γ t₀
  have hchart (q : ℝ × ℝ) :
      costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega q = b + A q := by
    change omega + (ε / Real.pi) • γ t₀ +
        ((ε / Real.pi) • costaArticleGraphFrameLinearMap v u n) q =
      (omega + (ε / Real.pi) • γ t₀) +
        ((ε / Real.pi) • costaArticleGraphFrameLinearMap v u n) q
    rfl
  have hpoint' : b + A p ∈ Metric.ball omega δ := by
    have h := hpoint
    rw [hchart p] at h
    exact h
  have hpointH : b + A p ∈ Metric.ball omega δH :=
    (Metric.ball_subset_ball (min_le_left _ _)) hpoint'
  have hpointS : b + A p ∈ Metric.ball omega δS :=
    (Metric.ball_subset_ball (min_le_right _ _)) hpoint'
  have hf : ContDiffAt ℝ 2 costaInvariantSaddleScaleLiftSquared (b + A p) := by
    have hsmoothAt := (Metric.isOpen_ball.contDiffOn_iff.mp hsmooth) hpointS
    exact hsmoothAt.of_le (by norm_num)
  have hbound :
      ‖iteratedFDeriv ℝ 2 costaInvariantSaddleScaleLiftSquared (b + A p)‖ ≤ C :=
    hHessian (b + A p) hpointH
  have hA' : ‖A‖ ≤ D * ε := by
    change ‖(ε / Real.pi) • costaArticleGraphFrameLinearMap
      (‖deriv γ t₀‖) ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀)
      (Complex.I * ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀))‖ ≤ D * ε
    exact hA
  have hpull := norm_iteratedFDeriv_two_affine_pullback_le
    costaInvariantSaddleScaleLiftSquared b A p C hf hbound
  have hfun : (fun q : ℝ × ℝ ↦
      costaInvariantSaddleScaleLiftSquared
        (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega q)) =
      fun q ↦ costaInvariantSaddleScaleLiftSquared (b + A q) := by
    funext q
    rw [hchart q]
  rw [hfun]
  calc
    ‖iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ ↦
        costaInvariantSaddleScaleLiftSquared (b + A q)) p‖ ≤
        C * ‖A‖ ^ 2 := hpull
    _ ≤ C * (D * ε) ^ 2 := by
      exact mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hA') hC.le
    _ = C * D ^ 2 * ε ^ 2 := by ring

/-- On any fixed bounded piece of the actual article chart, the squared
physical level has an `O(epsilon^2)` Hessian bound once the base point stays
bounded and the actual boundary speed is at most two. The chart image is
proved to remain inside the fixed saddle neighborhood by the affine
displacement estimate. -/
theorem costaArticleGraphSquaredLevel_hessian_bound_of_speed_and_bounds :
    ∃ C > 0, ∃ δ > 0, ∀ (γ : ℝ → ℂ) (t₀ ε M R : ℝ),
      0 < ε → 0 < ‖deriv γ t₀‖ → ‖deriv γ t₀‖ ≤ 2 →
      ‖γ t₀‖ ≤ M → ∀ p : ℝ × ℝ, ‖p‖ ≤ R →
      ε * (M + 4 * R) / Real.pi < δ →
      ‖iteratedFDeriv ℝ 2
          (fun q : ℝ × ℝ ↦ costaInvariantSaddleScaleLiftSquared
            (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega q)) p‖ ≤
        C * (4 / Real.pi) ^ 2 * ε ^ 2 := by
  obtain ⟨C, hC, δ, hδ, hbound⟩ :=
    costaArticleGraphSquaredLevel_hessian_bound
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro γ t₀ ε M R hε hspeed hspeedUpper hbase p hp hsmall
  have hpoint := costaArticleGraphAffineMap_mem_ball_of_bounds
    γ t₀ ε M R δ p hε hspeed hspeedUpper hbase hp hsmall
  have hA := costaArticleGraphAffineMap_linear_norm_le_of_speed
    γ t₀ ε hε hspeed hspeedUpper
  exact hbound γ t₀ ε (4 / Real.pi) hε (by positivity) p hpoint hA

end SteklovLean.Costa
