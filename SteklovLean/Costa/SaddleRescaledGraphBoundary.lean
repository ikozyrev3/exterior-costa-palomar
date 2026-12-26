module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import SteklovLean.Costa.SaddleGraphTangentTransport
public import SteklovLean.Costa.SaddleSourceExpansions

@[expose] public section

/-! Quantitative flattening of the actual Costa saddle graph at the scale of
the sphere hole. The coordinates here are the actual horizontal projection
coordinates used by the article's saddle graph, not a model surface. -/
noncomputable section
namespace SteklovLean.Costa

open Filter
open scoped Topology ContDiff

/-- The actual saddle graph has zero value and first jet, hence its height is
quadratic in the horizontal coordinate. -/
lemma saddleGraphHeight_quadratic_remainder :
    (fun q : ℂ ↦ saddleGraphHeight q) =O[𝓝 0] (fun q ↦ ‖q‖ ^ (2 : ℝ)) := by
  have hC2 : ContDiffAt ℝ 2 saddleGraphHeight 0 := contDiffAt_saddleGraphHeight 2
  have hC1deriv : ContDiffAt ℝ 1 (fderiv ℝ saddleGraphHeight) 0 :=
    hC2.fderiv_right (by norm_num)
  have hderivDiff : DifferentiableAt ℝ (fderiv ℝ saddleGraphHeight) 0 :=
    hC1deriv.differentiableAt (by norm_num)
  have hderivO := hderivDiff.isBigO_sub
  have hzero : fderiv ℝ saddleGraphHeight 0 = 0 := fderiv_saddleGraphHeight_zero
  have hderivO' : (fderiv ℝ saddleGraphHeight) =O[𝓝 0] (fun q ↦ q) := by
    simpa [hzero] using hderivO
  obtain ⟨C, hC⟩ := hderivO'.bound
  have hC' : ∀ᶠ q in 𝓝 0,
      ‖fderiv ℝ saddleGraphHeight q‖ ≤ C * ‖q‖ := by
    simpa using hC
  have hderivO'' : (fderiv ℝ saddleGraphHeight) =O[𝓝 0]
      (fun q ↦ ‖q - 0‖ ^ (1 : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [hC'] with q hq
    simpa [sub_zero] using hq
  have hdiffEventually : ∀ᶠ q in 𝓝 0, DifferentiableAt ℝ saddleGraphHeight q := by
    filter_upwards [hC2.eventually (by norm_num)] with q hq
    exact hq.differentiableAt (by norm_num)
  have hquad := sub_isBigO_norm_rpow_add_one_of_fderiv (f := saddleGraphHeight)
    (a := 0) (r := 1) (by norm_num) hdiffEventually hderivO''
  have hpow : (1 : ℝ) + 1 = 2 := by norm_num
  simpa [saddleGraphHeight_zero, hpow] using hquad

/-- On every fixed disk of horizontal coordinates, the graph height divided by
the hole radius is uniformly `O(epsilon)`. -/
lemma saddleGraphHeight_rescaled_uniform_bound (R : ℝ) (hR : 0 < R) :
    ∃ K > 0, ∃ ε₀ > 0, ∀ ε : ℝ, ∀ y : ℂ,
      0 < ε → ε < ε₀ → ‖y‖ ≤ R →
      ‖ε⁻¹ * saddleGraphHeight (ε • y)‖ ≤ K * ε := by
  obtain ⟨C, hCpos, hCwith⟩ := saddleGraphHeight_quadratic_remainder.exists_pos
  rw [Asymptotics.IsBigOWith_def] at hCwith
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff_ball.mp hCwith
  let ε₀ : ℝ := δ / R
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  refine ⟨C * R ^ 2, by positivity, ε₀, hε₀, ?_⟩
  intro ε y hε hεsmall hy
  let q : ℂ := ε • y
  have hqnorm : ‖q‖ = ε * ‖y‖ := by
    dsimp [q]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  have hsmall : ‖q‖ < δ := by
    rw [hqnorm]
    calc
      ε * ‖y‖ ≤ ε * R := mul_le_mul_of_nonneg_left hy hε.le
      _ < δ := by
        have hm := mul_lt_mul_of_pos_right hεsmall hR
        dsimp [ε₀] at hm
        calc
          ε * R < (δ / R) * R := hm
          _ = δ := by field_simp [ne_of_gt hR]
  have hpoint := hbound q (by simpa [Metric.mem_ball, dist_eq_norm] using hsmall)
  have hlocal : ‖saddleGraphHeight q‖ ≤ C * ‖q‖ ^ 2 := by
    simpa only [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg ‖q‖)] using hpoint
  have hqle : ‖q‖ ≤ ε * R := by rw [hqnorm]; exact mul_le_mul_of_nonneg_left hy hε.le
  have hsq : ‖q‖ ^ 2 ≤ (ε * R) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hqle
  have hscaledNorm : ‖ε⁻¹ * saddleGraphHeight q‖ = ε⁻¹ * ‖saddleGraphHeight q‖ := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
  rw [hscaledNorm]
  calc
    ε⁻¹ * ‖saddleGraphHeight q‖ ≤ ε⁻¹ * (C * ‖q‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hlocal (inv_nonneg.mpr hε.le)
    _ ≤ ε⁻¹ * (C * (ε * R) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hε.le)
      exact mul_le_mul_of_nonneg_left hsq hCpos.le
    _ = (C * R ^ 2) * ε := by field_simp [ne_of_gt hε]

/-- The first derivative of the actual saddle graph vanishes linearly at the
origin. -/
lemma saddleGraphHeight_derivative_linear_remainder :
    (fderiv ℝ saddleGraphHeight) =O[𝓝 0] (fun q : ℂ ↦ ‖q‖) := by
  have hC2 : ContDiffAt ℝ 2 saddleGraphHeight 0 := contDiffAt_saddleGraphHeight 2
  have hC1deriv : ContDiffAt ℝ 1 (fderiv ℝ saddleGraphHeight) 0 :=
    hC2.fderiv_right (by norm_num)
  have hderivDiff : DifferentiableAt ℝ (fderiv ℝ saddleGraphHeight) 0 :=
    hC1deriv.differentiableAt (by norm_num)
  have hderivO := hderivDiff.isBigO_sub
  have hzero : fderiv ℝ saddleGraphHeight 0 = 0 := fderiv_saddleGraphHeight_zero
  have hderivO' : (fderiv ℝ saddleGraphHeight) =O[𝓝 0] (fun q : ℂ ↦ q) := by
    simpa [hzero] using hderivO
  obtain ⟨C, hC⟩ := hderivO'.bound
  have hC' : ∀ᶠ q in 𝓝 0,
      ‖fderiv ℝ saddleGraphHeight q‖ ≤ C * ‖q‖ := by
    simpa using hC
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [hC'] with q hq
  simpa using hq

/-- On the horizontal chart, the derivative in the real direction agrees
with the actual Weierstrass differential read in the two horizontal
coordinates. -/
lemma saddleHorizontalCoordinate_fderiv_one_eventuallyEq :
    (fun w : ℂ ↦ fderiv ℝ saddleHorizontalCoordinate (omega + w) 1) =ᶠ[𝓝 0]
      (fun w ↦ (saddleDifferential (omega + w) 0).re +
        Complex.I * (saddleDifferential (omega + w) 1).re) := by
  have ht : Tendsto (fun w : ℂ ↦ omega + w) (𝓝 0) (𝓝 omega) := by
    have hc : Continuous (fun w : ℂ ↦ omega + w) := continuous_const.add continuous_id
    simpa only [add_zero] using hc.tendsto (0 : ℂ)
  have htrans := saddleHorizontalCoordinate_derivative_transport
  have htrans' := ht.eventually htrans
  filter_upwards [htrans']
    with w htransport
  have h := htransport 1
  simpa [horizontalProjection, saddleRealDifferential, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.pi_apply, Complex.mul_re] using h

/-- The corresponding differential formula in the imaginary direction. -/
lemma saddleHorizontalCoordinate_fderiv_I_eventuallyEq :
    (fun w : ℂ ↦ fderiv ℝ saddleHorizontalCoordinate (omega + w) Complex.I) =ᶠ[𝓝 0]
      (fun w ↦ -((saddleDifferential (omega + w) 0).im : ℂ) +
        -(Complex.I * (saddleDifferential (omega + w) 1).im)) := by
  have ht : Tendsto (fun w : ℂ ↦ omega + w) (𝓝 0) (𝓝 omega) := by
    have hc : Continuous (fun w : ℂ ↦ omega + w) := continuous_const.add continuous_id
    simpa only [add_zero] using hc.tendsto (0 : ℂ)
  have htrans := saddleHorizontalCoordinate_derivative_transport
  have htrans' := ht.eventually htrans
  filter_upwards [htrans'] with w htransport
  have h := htransport Complex.I
  simpa [horizontalProjection, saddleRealDifferential, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.pi_apply, Complex.mul_re, Complex.mul_im] using h

/-- The first derivative of the actual horizontal coordinate has no linear
error term at the saddle: its difference from `pi` is `O(|w|^2)`. -/
lemma saddleHorizontalCoordinate_fderiv_one_quadratic_remainder :
    (fun w : ℂ ↦ fderiv ℝ saddleHorizontalCoordinate (omega + w) 1 - Real.pi)
      =O[𝓝 0] (fun w : ℂ ↦ ‖w‖ ^ 2) := by
  have h0 : (fun w : ℂ ↦ saddleDifferential (omega + w) 0 - (Real.pi : ℂ))
      =O[𝓝 0] (fun w : ℂ ↦ ‖w‖ ^ 2) := by
    simpa [saddleDifferential_omega] using saddleDifferential_linear_taylor 0
  have h1 : (fun w : ℂ ↦ saddleDifferential (omega + w) 1 + Complex.I * Real.pi)
      =O[𝓝 0] (fun w : ℂ ↦ ‖w‖ ^ 2) := by
    simpa [saddleDifferential_omega] using saddleDifferential_linear_taylor 1
  obtain ⟨C₀, hC₀, hC₀with⟩ := h0.exists_pos
  obtain ⟨C₁, hC₁, hC₁with⟩ := h1.exists_pos
  rw [Asymptotics.IsBigOWith_def] at hC₀with hC₁with
  obtain ⟨δ₀, hδ₀, hbound₀⟩ := Metric.eventually_nhds_iff_ball.mp hC₀with
  obtain ⟨δ₁, hδ₁, hbound₁⟩ := Metric.eventually_nhds_iff_ball.mp hC₁with
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hpoint : ∀ᶠ w in 𝓝 (0 : ℂ),
      ‖fderiv ℝ saddleHorizontalCoordinate (omega + w) 1 - Real.pi‖ ≤
        (C₀ + C₁) * ‖w‖ ^ 2 := by
    filter_upwards [saddleHorizontalCoordinate_fderiv_one_eventuallyEq,
      Metric.ball_mem_nhds (0 : ℂ) hδ] with w hformula hw
    have hw₀ : w ∈ Metric.ball (0 : ℂ) δ₀ :=
      Metric.ball_subset_ball (min_le_left _ _) hw
    have hw₁ : w ∈ Metric.ball (0 : ℂ) δ₁ :=
      Metric.ball_subset_ball (min_le_right _ _) hw
    have h0bound := hbound₀ w hw₀
    have h1bound := hbound₁ w hw₁
    have h0bound' : ‖saddleDifferential (omega + w) 0 - (Real.pi : ℂ)‖ ≤
        C₀ * ‖w‖ ^ 2 := by simpa using h0bound
    have h1bound' : ‖saddleDifferential (omega + w) 1 + Complex.I * Real.pi‖ ≤
        C₁ * ‖w‖ ^ 2 := by simpa using h1bound
    have hreal₀ : |(saddleDifferential (omega + w) 0).re - Real.pi| ≤ C₀ * ‖w‖ ^ 2 := by
      calc
        |(saddleDifferential (omega + w) 0).re - Real.pi| =
            |(saddleDifferential (omega + w) 0 - (Real.pi : ℂ)).re| := by simp
        _ ≤ ‖saddleDifferential (omega + w) 0 - (Real.pi : ℂ)‖ := Complex.abs_re_le_norm _
        _ ≤ C₀ * ‖w‖ ^ 2 := h0bound'
    have hreal₁ : |(saddleDifferential (omega + w) 1).re| ≤ C₁ * ‖w‖ ^ 2 := by
      have he : (saddleDifferential (omega + w) 1).re =
          (saddleDifferential (omega + w) 1 + Complex.I * Real.pi).re := by simp
      rw [he]
      calc
        |(saddleDifferential (omega + w) 1 + Complex.I * Real.pi).re| ≤
        ‖saddleDifferential (omega + w) 1 + Complex.I * Real.pi‖ := Complex.abs_re_le_norm _
        _ ≤ C₁ * ‖w‖ ^ 2 := h1bound'
    rw [hformula]
    have hnorm : ‖(saddleDifferential (omega + w) 0).re +
        Complex.I * (saddleDifferential (omega + w) 1).re - Real.pi‖ ≤
        |(saddleDifferential (omega + w) 0).re - Real.pi| +
          |(saddleDifferential (omega + w) 1).re| := by
      calc
        _ = ‖((saddleDifferential (omega + w) 0).re - Real.pi) +
            Complex.I * (saddleDifferential (omega + w) 1).re‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
        _ = _ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          simp [Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ |(saddleDifferential (omega + w) 0).re - Real.pi| +
          |(saddleDifferential (omega + w) 1).re| := hnorm
      _ ≤ C₀ * ‖w‖ ^ 2 + C₁ * ‖w‖ ^ 2 := add_le_add hreal₀ hreal₁
      _ = (C₀ + C₁) * ‖w‖ ^ 2 := by ring
  apply Asymptotics.IsBigO.of_bound (C₀ + C₁)
  filter_upwards [hpoint] with w hw
  simpa using hw

/-- The derivative of the horizontal chart in the imaginary direction also
has a quadratic remainder from its saddle value `I * pi`. -/
lemma saddleHorizontalCoordinate_fderiv_I_quadratic_remainder :
    (fun w : ℂ ↦ fderiv ℝ saddleHorizontalCoordinate (omega + w) Complex.I -
      Complex.I * Real.pi) =O[𝓝 0] (fun w : ℂ ↦ ‖w‖ ^ 2) := by
  have h0 : (fun w : ℂ ↦ saddleDifferential (omega + w) 0 - (Real.pi : ℂ))
      =O[𝓝 0] (fun w : ℂ ↦ ‖w‖ ^ 2) := by
    simpa [saddleDifferential_omega] using saddleDifferential_linear_taylor 0
  have h1 : (fun w : ℂ ↦ saddleDifferential (omega + w) 1 + Complex.I * Real.pi)
      =O[𝓝 0] (fun w : ℂ ↦ ‖w‖ ^ 2) := by
    simpa [saddleDifferential_omega] using saddleDifferential_linear_taylor 1
  obtain ⟨C₀, hC₀, hC₀with⟩ := h0.exists_pos
  obtain ⟨C₁, hC₁, hC₁with⟩ := h1.exists_pos
  rw [Asymptotics.IsBigOWith_def] at hC₀with hC₁with
  obtain ⟨δ₀, hδ₀, hbound₀⟩ := Metric.eventually_nhds_iff_ball.mp hC₀with
  obtain ⟨δ₁, hδ₁, hbound₁⟩ := Metric.eventually_nhds_iff_ball.mp hC₁with
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hpoint : ∀ᶠ w in 𝓝 (0 : ℂ),
      ‖fderiv ℝ saddleHorizontalCoordinate (omega + w) Complex.I -
          Complex.I * Real.pi‖ ≤ (C₀ + C₁) * ‖w‖ ^ 2 := by
    filter_upwards [saddleHorizontalCoordinate_fderiv_I_eventuallyEq,
      Metric.ball_mem_nhds (0 : ℂ) hδ] with w hformula hw
    have hw₀ : w ∈ Metric.ball (0 : ℂ) δ₀ :=
      Metric.ball_subset_ball (min_le_left _ _) hw
    have hw₁ : w ∈ Metric.ball (0 : ℂ) δ₁ :=
      Metric.ball_subset_ball (min_le_right _ _) hw
    have h0bound := hbound₀ w hw₀
    have h1bound := hbound₁ w hw₁
    have h0bound' : ‖saddleDifferential (omega + w) 0 - (Real.pi : ℂ)‖ ≤
        C₀ * ‖w‖ ^ 2 := by simpa using h0bound
    have h1bound' : ‖saddleDifferential (omega + w) 1 + Complex.I * Real.pi‖ ≤
        C₁ * ‖w‖ ^ 2 := by simpa using h1bound
    have himag₀ : |(saddleDifferential (omega + w) 0).im| ≤ C₀ * ‖w‖ ^ 2 := by
      calc
        |(saddleDifferential (omega + w) 0).im| =
            |(saddleDifferential (omega + w) 0 - (Real.pi : ℂ)).im| := by simp
        _ ≤ ‖saddleDifferential (omega + w) 0 - (Real.pi : ℂ)‖ := Complex.abs_im_le_norm _
        _ ≤ C₀ * ‖w‖ ^ 2 := h0bound'
    have himag₁ : |(saddleDifferential (omega + w) 1).im + Real.pi| ≤
        C₁ * ‖w‖ ^ 2 := by
      calc
        |(saddleDifferential (omega + w) 1).im + Real.pi| =
            |(saddleDifferential (omega + w) 1 + Complex.I * Real.pi).im| := by simp
        _ ≤ ‖saddleDifferential (omega + w) 1 + Complex.I * Real.pi‖ :=
          Complex.abs_im_le_norm _
        _ ≤ C₁ * ‖w‖ ^ 2 := h1bound'
    rw [hformula]
    have hrewrite :
        -((saddleDifferential (omega + w) 0).im : ℂ) +
            -(Complex.I * (saddleDifferential (omega + w) 1).im) -
            Complex.I * Real.pi =
          -((saddleDifferential (omega + w) 0).im : ℂ) -
            Complex.I * ((saddleDifferential (omega + w) 1).im + Real.pi) := by
      ring
    rw [hrewrite]
    have hnorm :
        ‖-((saddleDifferential (omega + w) 0).im : ℂ) -
            Complex.I * ((saddleDifferential (omega + w) 1).im + Real.pi : ℂ)‖ ≤
          |(saddleDifferential (omega + w) 0).im| +
            |(saddleDifferential (omega + w) 1).im + Real.pi| := by
      calc
        _ = ‖-((saddleDifferential (omega + w) 0).im : ℂ) +
            -(Complex.I * ((saddleDifferential (omega + w) 1).im + Real.pi : ℂ))‖ := by
              congr 1
        _ ≤ _ := norm_add_le _ _
        _ = _ := by
          simp only [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            ← Complex.ofReal_add, Real.norm_eq_abs]
    calc
      _ ≤ |(saddleDifferential (omega + w) 0).im| +
          |(saddleDifferential (omega + w) 1).im + Real.pi| := hnorm
      _ ≤ C₀ * ‖w‖ ^ 2 + C₁ * ‖w‖ ^ 2 := add_le_add himag₀ himag₁
      _ = (C₀ + C₁) * ‖w‖ ^ 2 := by ring
  apply Asymptotics.IsBigO.of_bound (C₀ + C₁)
  filter_upwards [hpoint] with w hw
  simpa using hw

/-- Rescaling the graph height by epsilon gives a function whose first
derivative is uniformly `O(epsilon)` on each fixed disk. This is the first
derivative part of the article's smooth convergence of the rescaled boundary
geometry. -/
theorem saddleGraphHeight_rescaled_derivative_uniform_bound (R : ℝ) (hR : 0 < R) :
    ∃ K > 0, ∃ ε₀ > 0, ∀ ε : ℝ, ∀ y : ℂ,
      0 < ε → ε < ε₀ → ‖y‖ ≤ R →
      ‖fderiv ℝ (fun v : ℂ ↦ ε⁻¹ * saddleGraphHeight (ε • v)) y‖ ≤ K * ε := by
  obtain ⟨C, hCpos, hCwith⟩ := saddleGraphHeight_derivative_linear_remainder.exists_pos
  rw [Asymptotics.IsBigOWith_def] at hCwith
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff_ball.mp hCwith
  have hC2near : ∀ᶠ q in 𝓝 (0 : ℂ), ContDiffAt ℝ 2 saddleGraphHeight q :=
    (contDiffAt_saddleGraphHeight 2).eventually (by norm_num)
  obtain ⟨δ₂, hδ₂, hC2ball⟩ := Metric.eventually_nhds_iff_ball.mp hC2near
  let δ₀ : ℝ := min δ δ₂
  let ε₀ : ℝ := δ₀ / R
  let K : ℝ := C * R
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; exact lt_min hδ hδ₂
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ε₀, hε₀, ?_⟩
  intro ε y hε hεsmall hy
  let q : ℂ := ε • y
  have hqnorm : ‖q‖ = ε * ‖y‖ := by
    dsimp [q]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  have hqsmall : ‖q‖ < δ₀ := by
    rw [hqnorm]
    calc
      ε * ‖y‖ ≤ ε * R := mul_le_mul_of_nonneg_left hy hε.le
      _ < δ₀ := by
        have hm := mul_lt_mul_of_pos_right hεsmall hR
        dsimp [ε₀] at hm
        calc
          ε * R < (δ₀ / R) * R := hm
          _ = δ₀ := by field_simp [ne_of_gt hR]
  have hqball₁ : q ∈ Metric.ball (0 : ℂ) δ := by
    simpa [Metric.mem_ball, dist_eq_norm] using
      lt_of_lt_of_le hqsmall (min_le_left δ δ₂)
  have hqball₂ : q ∈ Metric.ball (0 : ℂ) δ₂ := by
    simpa [Metric.mem_ball, dist_eq_norm] using
      lt_of_lt_of_le hqsmall (min_le_right δ δ₂)
  have hboundq := hbound q hqball₁
  have hboundq' : ‖fderiv ℝ saddleGraphHeight q‖ ≤ C * ‖q‖ := by
    simpa using hboundq
  have hqdiff : DifferentiableAt ℝ saddleGraphHeight q :=
    (hC2ball q hqball₂).differentiableAt (by norm_num)
  have hscale : HasFDerivAt (fun v : ℂ ↦ ε • v)
      (ε • ContinuousLinearMap.id ℝ ℂ) y := by
    exact (hasFDerivAt_id y).const_smul ε
  have houter : HasFDerivAt saddleGraphHeight
      (fderiv ℝ saddleGraphHeight q) q := hqdiff.hasFDerivAt
  have hcomp := houter.comp y hscale
  have hscaled := hcomp.const_mul (ε⁻¹)
  have hlinear : ε⁻¹ •
      ((fderiv ℝ saddleGraphHeight q).comp (ε • ContinuousLinearMap.id ℝ ℂ)) =
      fderiv ℝ saddleGraphHeight q := by
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
    rw [map_smul]
    simp [smul_eq_mul]
    field_simp [ne_of_gt hε]
  have hformula : fderiv ℝ (fun v : ℂ ↦ ε⁻¹ * saddleGraphHeight (ε • v)) y =
      fderiv ℝ saddleGraphHeight q := by
    have hderiv := hscaled.fderiv
    change fderiv ℝ (fun v : ℂ ↦ ε⁻¹ * saddleGraphHeight (ε • v)) y =
      ε⁻¹ • ((fderiv ℝ saddleGraphHeight q).comp
        (ε • ContinuousLinearMap.id ℝ ℂ)) at hderiv
    rw [hlinear] at hderiv
    exact hderiv
  rw [hformula]
  have hqnormle : ‖q‖ ≤ ε * R := by
    rw [hqnorm]
    exact mul_le_mul_of_nonneg_left hy hε.le
  calc
    ‖fderiv ℝ saddleGraphHeight q‖ ≤ C * ‖q‖ := hboundq'
    _ ≤ C * (ε * R) := mul_le_mul_of_nonneg_left hqnormle hCpos.le
    _ = K * ε := by simp [K]; ring


/-- Every fixed iterated derivative of the actual graph height is bounded on
some neighborhood of the saddle. The radius and bound may depend on its order. -/
theorem saddleGraphHeight_iteratedFDeriv_locally_bounded (n : ℕ) :
    ∃ C > 0, ∃ δ > 0, ∀ q : ℂ, q ∈ Metric.ball 0 δ →
      ‖iteratedFDeriv ℝ n saddleGraphHeight q‖ ≤ C := by
  let H := iteratedFDeriv ℝ n saddleGraphHeight
  have hcont : ContinuousAt H 0 :=
    (contDiffAt_saddleGraphHeight n).continuousAt_iteratedFDeriv le_rfl
  have hnorm : ContinuousAt (fun q : ℂ ↦ ‖H q‖) 0 := hcont.norm
  have hnear := hnorm.eventually (gt_mem_nhds (lt_add_one ‖H 0‖))
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine ⟨‖H 0‖ + 1, by positivity, δ, hδ, ?_⟩
  intro q hq
  exact (hbound q hq).le

/-- Exact iterated-derivative scaling under a scalar dilation, on any open
source domain where the unscaled function is smooth. -/
lemma iteratedFDeriv_scalar_rescale_on {n : ℕ} {s : Set ℂ} (hs : IsOpen s)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ (n + 1) f s) (ε : ℝ) (y : ℂ)
    (hy : ε • y ∈ s) :
    iteratedFDeriv ℝ (n + 1) (fun x : ℂ ↦ ε⁻¹ * f (ε • x)) y =
      ε⁻¹ • ((iteratedFDeriv ℝ (n + 1) f (ε • y)).compContinuousLinearMap
        (fun _ : Fin (n + 1) ↦ ε • (1 : ℂ →L[ℝ] ℂ))) := by
  let A : ℂ →L[ℝ] ℂ := ε • (1 : ℂ →L[ℝ] ℂ)
  let t : Set ℂ := A ⁻¹' s
  have ht : IsOpen t := hs.preimage A.continuous
  have hty : y ∈ t := hy
  have hcompOn : ContDiffOn ℝ (n + 1) (f ∘ A) t :=
    hf.comp_continuousLinearMap A
  have hcompAt : ContDiffAt ℝ (n + 1) (f ∘ A) y :=
    (hcompOn y hty).contDiffAt (ht.mem_nhds hty)
  have hfAt : ContDiffAt ℝ (n + 1) f (A y) :=
    (hf (A y) hy).contDiffAt (hs.mem_nhds hy)
  have hderivComp : iteratedFDeriv ℝ (n + 1) (f ∘ A) y =
      (iteratedFDeriv ℝ (n + 1) f (A y)).compContinuousLinearMap
        (fun _ : Fin (n + 1) ↦ A) := by
    calc
      _ = iteratedFDerivWithin ℝ (n + 1) (f ∘ A) t y :=
        (iteratedFDerivWithin_eq_iteratedFDeriv ht.uniqueDiffOn hcompAt hty).symm
      _ = (iteratedFDerivWithin ℝ (n + 1) f s (A y)).compContinuousLinearMap
          (fun _ : Fin (n + 1) ↦ A) :=
        A.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn ht.uniqueDiffOn hy
          (i := n + 1) (by simp)
      _ = (iteratedFDeriv ℝ (n + 1) f (A y)).compContinuousLinearMap
          (fun _ : Fin (n + 1) ↦ A) := by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn hfAt hy]
  have hfun : (fun x : ℂ ↦ ε⁻¹ * f (ε • x)) = ε⁻¹ • (f ∘ A) := by
    funext x
    simp [A, smul_eq_mul]
  calc
    _ = iteratedFDeriv ℝ (n + 1) (ε⁻¹ • (f ∘ A)) y := by rw [hfun]
    _ = ε⁻¹ • iteratedFDeriv ℝ (n + 1) (f ∘ A) y :=
      iteratedFDeriv_const_smul_apply hcompAt
    _ = ε⁻¹ • ((iteratedFDeriv ℝ (n + 1) f (ε • y)).compContinuousLinearMap
        (fun _ : Fin (n + 1) ↦ ε • (1 : ℂ →L[ℝ] ℂ))) := by
      rw [hderivComp]
      simp [A]

/-- For every derivative order `n + 1`, the rescaled actual graph height has
uniform `O(ε^n)` multilinear derivative bounds on each fixed disk. The
constants may depend on the derivative order and disk, but not on ε. -/
theorem saddleGraphHeight_rescaled_iteratedFDeriv_uniform_bound (n : ℕ)
    (R : ℝ) (hR : 0 < R) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, ∀ y : ℂ,
      0 < ε → ε < ε₀ → ‖y‖ ≤ R →
      ‖iteratedFDeriv ℝ (n + 1)
        (fun x : ℂ ↦ ε⁻¹ * saddleGraphHeight (ε • x)) y‖ ≤ C * ε ^ n := by
  obtain ⟨C, hC, δH, hδH, hH⟩ :=
    saddleGraphHeight_iteratedFDeriv_locally_bounded (n + 1)
  have hAnalyticNear : ∀ᶠ q in 𝓝 (0 : ℂ), AnalyticAt ℝ saddleGraphHeight q :=
    analyticAt_saddleGraphHeight.eventually_analyticAt
  obtain ⟨δA, hδA, hAnalytic⟩ := Metric.eventually_nhds_iff_ball.mp hAnalyticNear
  let s : Set ℂ := Metric.ball 0 δA
  have hs : IsOpen s := Metric.isOpen_ball
  have hheight : ContDiffOn ℝ (n + 1) saddleGraphHeight s := by
    rw [hs.contDiffOn_iff]
    intro q hq
    exact (hAnalytic q hq).contDiffAt.of_le le_top
  let δ' : ℝ := min δH δA
  have hδ' : 0 < δ' := lt_min hδH hδA
  refine ⟨C, hC, δ' / R, div_pos hδ' hR, ?_⟩
  intro ε y hε hεsmall hy
  let q : ℂ := ε • y
  have hqnorm : ‖q‖ = ε * ‖y‖ := by
    change ‖ε • y‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  have hqsmall : ‖q‖ < δ' := by
    rw [hqnorm]
    calc
      ε * ‖y‖ ≤ ε * R := mul_le_mul_of_nonneg_left hy hε.le
      _ < (δ' / R) * R := mul_lt_mul_of_pos_right hεsmall hR
      _ = δ' := by field_simp
  have hqH : q ∈ Metric.ball 0 δH := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le hqsmall (min_le_left _ _)
  have hqA : q ∈ s := by
    change q ∈ Metric.ball 0 δA
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le hqsmall (min_le_right _ _)
  have hHq : ‖iteratedFDeriv ℝ (n + 1) saddleGraphHeight q‖ ≤ C := hH q hqH
  have hformula := iteratedFDeriv_scalar_rescale_on hs hheight ε y hqA
  let A : ℂ →L[ℝ] ℂ := ε • (1 : ℂ →L[ℝ] ℂ)
  have hA : ‖A‖ = ε := by
    change ‖ε • (1 : ℂ →L[ℝ] ℂ)‖ = ε
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    simp
  have hcompositionBound :
      ‖(iteratedFDeriv ℝ (n + 1) saddleGraphHeight q).compContinuousLinearMap
        (fun _ : Fin (n + 1) ↦ A)‖ ≤
        ‖iteratedFDeriv ℝ (n + 1) saddleGraphHeight q‖ * ε ^ (n + 1) := by
    calc
      _ ≤ ‖iteratedFDeriv ℝ (n + 1) saddleGraphHeight q‖ *
          ∏ i : Fin (n + 1), ‖A‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ (n + 1) saddleGraphHeight q‖ * ε ^ (n + 1) := by
        simp [hA]
  rw [hformula]
  calc
    _ = ‖ε⁻¹‖ *
        ‖(iteratedFDeriv ℝ (n + 1) saddleGraphHeight q).compContinuousLinearMap
          (fun _ : Fin (n + 1) ↦ A)‖ := norm_smul _ _
    _ = ε⁻¹ *
        ‖(iteratedFDeriv ℝ (n + 1) saddleGraphHeight q).compContinuousLinearMap
          (fun _ : Fin (n + 1) ↦ A)‖ := by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    _ ≤ ε⁻¹ * (‖iteratedFDeriv ℝ (n + 1) saddleGraphHeight q‖ * ε ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left hcompositionBound (inv_nonneg.mpr hε.le)
    _ ≤ ε⁻¹ * (C * ε ^ (n + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hε.le)
      exact mul_le_mul_of_nonneg_right hHq (pow_nonneg hε.le _)
    _ = C * ε ^ n := by
      rw [pow_succ]
      field_simp [ne_of_gt hε]

/-- Up to any prescribed finite order, one constant controls every iterated
derivative of the rescaled graph height by `K*ε` on a fixed disk. The value
and first derivative use their saddle vanishing; higher orders use the
multilinear scaling estimate above and `ε ≤ 1`. -/
theorem saddleGraphHeight_rescaled_finite_iteratedFDeriv_uniform_bound (m : ℕ)
    (R : ℝ) (hR : 0 < R) :
    ∃ K > 0, ∃ ε₀ > 0, ∀ ε : ℝ, ∀ i : ℕ, ∀ y : ℂ,
      0 < ε → ε < ε₀ → i ≤ m → ‖y‖ ≤ R →
      ‖iteratedFDeriv ℝ i
        (fun x : ℂ ↦ ε⁻¹ * saddleGraphHeight (ε • x)) y‖ ≤ K * ε := by
  induction m with
  | zero =>
      obtain ⟨K, hK, ε₀, hε₀, hvalue⟩ :=
        saddleGraphHeight_rescaled_uniform_bound R hR
      refine ⟨K, hK, ε₀, hε₀, ?_⟩
      intro ε i y hε hεsmall hi hy
      have hi0 : i = 0 := by omega
      subst i
      simpa only [norm_iteratedFDeriv_zero] using hvalue ε y hε hεsmall hy
  | succ m ih =>
      obtain ⟨K₁, hK₁, ε₁, hε₁, hprev⟩ := ih
      by_cases hm : m = 0
      · subst m
        obtain ⟨K₂, hK₂, ε₂, hε₂, hfirst⟩ :=
          saddleGraphHeight_rescaled_derivative_uniform_bound R hR
        let K : ℝ := K₁ + K₂
        let ε₀ : ℝ := min ε₁ ε₂
        have hK : 0 < K := by dsimp [K]; positivity
        have hε₀ : 0 < ε₀ := by dsimp [ε₀]; exact lt_min hε₁ hε₂
        refine ⟨K, hK, ε₀, hε₀, ?_⟩
        intro ε i y hε hεsmall hi hy
        by_cases hi0 : i ≤ 0
        · have hbound := hprev ε i y hε
            (lt_of_lt_of_le hεsmall (min_le_left _ _)) hi0 hy
          calc
            _ ≤ K₁ * ε := hbound
            _ ≤ K * ε := by dsimp [K]; nlinarith [mul_nonneg hK₂.le hε.le]
        · have hi1 : i = 1 := by omega
          subst i
          have hbound := hfirst ε y hε
            (lt_of_lt_of_le hεsmall (min_le_right _ _)) hy
          simpa only [norm_iteratedFDeriv_one] using
            (le_trans hbound (by dsimp [K]; nlinarith [mul_nonneg hK₁.le hε.le]))
      · obtain ⟨K₂, hK₂, ε₂, hε₂, hnext⟩ :=
          saddleGraphHeight_rescaled_iteratedFDeriv_uniform_bound m R hR
        let K : ℝ := K₁ + K₂
        let ε₀ : ℝ := min ε₁ (min ε₂ 1)
        have hK : 0 < K := by dsimp [K]; positivity
        have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
        refine ⟨K, hK, ε₀, hε₀, ?_⟩
        intro ε i y hε hεsmall hi hy
        have hε₂small : ε < ε₂ :=
          lt_of_lt_of_le hεsmall (le_trans (min_le_right _ _) (min_le_left _ _))
        have hεone : ε ≤ 1 :=
          le_of_lt (lt_of_lt_of_le hεsmall
            (le_trans (min_le_right _ _) (min_le_right _ _)))
        by_cases hiprev : i ≤ m
        · have hbound := hprev ε i y hε
            (lt_of_lt_of_le hεsmall (min_le_left _ _)) hiprev hy
          calc
            _ ≤ K₁ * ε := hbound
            _ ≤ K * ε := by dsimp [K]; nlinarith [mul_nonneg hK₂.le hε.le]
        · have hieq : i = m + 1 := by omega
          subst i
          have hbound := hnext ε y hε hε₂small hy
          have hpow : ε ^ m ≤ ε := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
            rw [pow_succ]
            calc
              ε ^ k * ε ≤ 1 * ε :=
                mul_le_mul_of_nonneg_right (pow_le_one₀ hε.le hεone) hε.le
              _ = ε := one_mul _
          calc
            _ ≤ K₂ * ε ^ m := hbound
            _ ≤ K₂ * ε := mul_le_mul_of_nonneg_left hpow hK₂.le
            _ ≤ K * ε := by dsimp [K]; nlinarith [mul_nonneg hK₁.le hε.le]


/-- The correction term in the rescaled graph sphere equation tends to zero
in `C¹` on each fixed disk. The exact level function is
`‖y‖^2 + saddleRescaledSphereDefect ε y`. -/
def saddleRescaledSphereDefect (ε : ℝ) (y : ℂ) : ℝ :=
  (ε⁻¹ * saddleGraphHeight (ε • y)) ^ 2

/-- The exact graph sphere equation, after horizontal rescaling, is the unit
circle equation with the defect term above. -/
lemma saddleGraphSphere_rescaled_level_equation {ε : ℝ} (hε : 0 < ε) (y : ℂ) :
    ‖ε • y‖ ^ 2 + saddleGraphHeight (ε • y) ^ 2 = ε ^ 2 ↔
      ‖y‖ ^ 2 + saddleRescaledSphereDefect ε y = 1 := by
  have hnorm : ‖ε • y‖ = ε * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  rw [hnorm]
  dsimp [saddleRescaledSphereDefect]
  constructor <;> intro h <;> field_simp [ne_of_gt hε] at h ⊢ <;> nlinarith

theorem saddleRescaledSphereDefect_C1_uniform_bound (R : ℝ) (hR : 0 < R) :
    ∃ K > 0, ∃ ε₀ > 0, ∀ ε : ℝ, ∀ y : ℂ,
      0 < ε → ε < ε₀ → ‖y‖ ≤ R →
      ‖saddleRescaledSphereDefect ε y‖ ≤ K * ε ^ 2 ∧
        ‖fderiv ℝ (saddleRescaledSphereDefect ε) y‖ ≤ K * ε ^ 2 := by
  obtain ⟨Kv, hKv, εv, hεv, hvalue⟩ :=
    saddleGraphHeight_rescaled_uniform_bound R hR
  obtain ⟨Kd, hKd, εd, hεd, hderiv⟩ :=
    saddleGraphHeight_rescaled_derivative_uniform_bound R hR
  have hC2near : ∀ᶠ q in 𝓝 (0 : ℂ), ContDiffAt ℝ 2 saddleGraphHeight q :=
    (contDiffAt_saddleGraphHeight 2).eventually (by norm_num)
  obtain ⟨δ, hδ, hC2ball⟩ := Metric.eventually_nhds_iff_ball.mp hC2near
  let ε₀ : ℝ := min εv (min εd (δ / R))
  let K : ℝ := Kv ^ 2 + 2 * Kv * Kd
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ε₀, hε₀, ?_⟩
  intro ε y hε hεsmall hy
  have hεv' : ε < εv := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεd' : ε < εd :=
    lt_of_lt_of_le hεsmall (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεchart : ε < δ / R :=
    lt_of_lt_of_le hεsmall (le_trans (min_le_right _ _) (min_le_right _ _))
  have hHval := hvalue ε y hε hεv' hy
  have hHderiv := hderiv ε y hε hεd' hy
  let H : ℂ → ℝ := fun v ↦ ε⁻¹ * saddleGraphHeight (ε • v)
  have hHval' : ‖H y‖ ≤ Kv * ε := by simpa [H] using hHval
  have hHderiv' : ‖fderiv ℝ H y‖ ≤ Kd * ε := by simpa [H] using hHderiv
  let q : ℂ := ε • y
  have hqnorm : ‖q‖ = ε * ‖y‖ := by
    dsimp [q]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  have hqsmall : ‖q‖ < δ := by
    rw [hqnorm]
    calc
      ε * ‖y‖ ≤ ε * R := mul_le_mul_of_nonneg_left hy hε.le
      _ < δ := by
        calc
          ε * R < (δ / R) * R := mul_lt_mul_of_pos_right hεchart hR
          _ = δ := by field_simp [ne_of_gt hR]
  have hqball : q ∈ Metric.ball (0 : ℂ) δ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hqsmall
  have hqdiff : DifferentiableAt ℝ saddleGraphHeight q :=
    (hC2ball q hqball).differentiableAt (by norm_num)
  have hscale : HasFDerivAt (fun v : ℂ ↦ ε • v)
      (ε • ContinuousLinearMap.id ℝ ℂ) y := (hasFDerivAt_id y).const_smul ε
  have houter : HasFDerivAt saddleGraphHeight
      (fderiv ℝ saddleGraphHeight q) q := hqdiff.hasFDerivAt
  have hHdiff : DifferentiableAt ℝ H y := by
    have hscaled := (houter.comp y hscale).const_mul (ε⁻¹)
    change DifferentiableAt ℝ (fun v : ℂ ↦ ε⁻¹ * saddleGraphHeight (ε • v)) y
    exact hscaled.differentiableAt
  have hdefFormula : fderiv ℝ (saddleRescaledSphereDefect ε) y =
      (2 * H y) • fderiv ℝ H y := by
    have hfun : (fun v : ℂ ↦ saddleRescaledSphereDefect ε v) =
        (fun v ↦ H v * H v) := by
      ext v
      simp [saddleRescaledSphereDefect, H, pow_two]
    change fderiv ℝ (fun v : ℂ ↦ saddleRescaledSphereDefect ε v) y = _
    rw [hfun, fderiv_fun_mul hHdiff hHdiff]
    ext v
    simp only [add_apply, smul_apply]
    ring
  have hdefValue : ‖saddleRescaledSphereDefect ε y‖ ≤ K * ε ^ 2 := by
    calc
      ‖saddleRescaledSphereDefect ε y‖ = ‖H y‖ ^ 2 := by simp [saddleRescaledSphereDefect, H, norm_pow]
      _ ≤ (Kv * ε) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) hHval' 2
      _ = Kv ^ 2 * ε ^ 2 := by ring
      _ ≤ K * ε ^ 2 := by
        have hnonneg : 0 ≤ 2 * Kv * Kd * ε ^ 2 := by positivity
        dsimp [K]
        nlinarith
  have hdefDeriv : ‖fderiv ℝ (saddleRescaledSphereDefect ε) y‖ ≤ K * ε ^ 2 := by
    rw [hdefFormula, norm_smul]
    calc
      ‖2 * H y‖ * ‖fderiv ℝ H y‖ ≤ (2 * (Kv * ε)) * (Kd * ε) := by
        apply mul_le_mul
        · rw [norm_mul, Real.norm_ofNat]
          exact mul_le_mul_of_nonneg_left hHval' (by norm_num)
        · exact hHderiv'
        · exact norm_nonneg _
        · positivity
      _ = 2 * Kv * Kd * ε ^ 2 := by ring
      _ ≤ K * ε ^ 2 := by
        have hnonneg : 0 ≤ Kv ^ 2 * ε ^ 2 := by positivity
        dsimp [K]
        nlinarith
  exact ⟨hdefValue, hdefDeriv⟩

/-- Every fixed iterated derivative of the exact rescaled graph-sphere defect
is uniformly `O(ε²)` on compact disks. Thus the defining functions converge
to `‖y‖² - 1` in every finite `C^m` norm, not only in `C¹`. -/
theorem saddleRescaledSphereDefect_iteratedFDeriv_uniform_bound (m : ℕ)
    (R : ℝ) (hR : 0 < R) :
    ∃ K > 0, ∃ ε₀ > 0, ∀ ε : ℝ, ∀ y : ℂ,
      0 < ε → ε < ε₀ → ‖y‖ ≤ R →
      ‖iteratedFDeriv ℝ m (saddleRescaledSphereDefect ε) y‖ ≤ K * ε ^ 2 := by
  let RR : ℝ := R + 1
  have hRR : 0 < RR := by dsimp [RR]; linarith
  obtain ⟨K₀, hK₀, ε₀', hε₀', hfinite⟩ :=
    saddleGraphHeight_rescaled_finite_iteratedFDeriv_uniform_bound m RR hRR
  have hAnalyticNear : ∀ᶠ q in 𝓝 (0 : ℂ), AnalyticAt ℝ saddleGraphHeight q :=
    analyticAt_saddleGraphHeight.eventually_analyticAt
  obtain ⟨δA, hδA, hAnalytic⟩ := Metric.eventually_nhds_iff_ball.mp hAnalyticNear
  let s : Set ℂ := Metric.ball 0 δA
  have hs : IsOpen s := Metric.isOpen_ball
  have hheight : ContDiffOn ℝ m saddleGraphHeight s := by
    rw [hs.contDiffOn_iff]
    intro q hq
    exact (hAnalytic q hq).contDiffAt.of_le le_top
  let U : Set ℂ := Metric.ball 0 RR
  have hU : IsOpen U := Metric.isOpen_ball
  let ε₀ : ℝ := min ε₀' (δA / RR)
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  refine ⟨((∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * K₀ ^ 2) + 1,
    ?_, ε₀, hε₀, ?_⟩
  · have hsum : 0 ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) := by positivity
    positivity
  intro ε y hε hεsmall hy
  have hεfinite : ε < ε₀' := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεchart : ε < δA / RR := lt_of_lt_of_le hεsmall (min_le_right _ _)
  have hyU : y ∈ U := by
    change dist y 0 < RR
    rw [dist_zero_right]
    exact lt_of_le_of_lt hy (by dsimp [RR]; linarith)
  let A : ℂ →L[ℝ] ℂ := ε • (1 : ℂ →L[ℝ] ℂ)
  let t : Set ℂ := A ⁻¹' s
  have ht : IsOpen t := hs.preimage A.continuous
  have hUsub : U ⊆ t := by
    intro z hz
    have hzNorm : ‖z‖ < RR := by
      change dist z 0 < RR at hz
      simpa only [dist_zero_right] using hz
    have hAqNorm : ‖A z‖ = ε * ‖z‖ := by
      change ‖ε • z‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    have hAqSmall : ‖A z‖ < δA := by
      rw [hAqNorm]
      calc
        ε * ‖z‖ < ε * RR := mul_lt_mul_of_pos_left hzNorm hε
        _ < (δA / RR) * RR := mul_lt_mul_of_pos_right hεchart hRR
        _ = δA := by field_simp
    change A z ∈ Metric.ball 0 δA
    rw [Metric.mem_ball, dist_zero_right]
    exact hAqSmall
  let H : ℂ → ℝ := fun z ↦ ε⁻¹ * saddleGraphHeight (ε • z)
  have hHOnT : ContDiffOn ℝ m H t := by
    have hcomp := hheight.comp_continuousLinearMap A
    have hscaled := hcomp.const_smul (ε⁻¹)
    change ContDiffOn ℝ m (fun z : ℂ ↦ ε⁻¹ * saddleGraphHeight (ε • z))
      (A ⁻¹' s)
    simpa [H, A, smul_eq_mul] using hscaled
  have hHOn : ContDiffOn ℝ m H U := hHOnT.mono hUsub
  have hHWithin (i : ℕ) (hi : i ≤ m) :
      ‖iteratedFDerivWithin ℝ i H U y‖ ≤ K₀ * ε := by
    have hAtM : ContDiffAt ℝ m H y :=
      (hHOn y hyU).contDiffAt (hU.mem_nhds hyU)
    have hAt : ContDiffAt ℝ i H y := hAtM.of_le (by exact_mod_cast hi)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hAt hyU]
    apply hfinite ε i y hε hεfinite hi
    exact le_trans hy (le_of_lt (by dsimp [RR]; linarith))
  have hprodWithin := norm_iteratedFDerivWithin_mul_le hHOn hHOn
    hU.uniqueDiffOn hyU (n := m) le_rfl
  have hproduct : (fun z : ℂ ↦ saddleRescaledSphereDefect ε z) =
      fun z ↦ H z * H z := by
    funext z
    simp [saddleRescaledSphereDefect, H, pow_two]
  have hprodDefWithin :
      ‖iteratedFDerivWithin ℝ m (fun z : ℂ ↦ saddleRescaledSphereDefect ε z) U y‖ ≤
        ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i H U y‖ *
            ‖iteratedFDerivWithin ℝ (m - i) H U y‖ := by
    rw [hproduct]
    exact hprodWithin
  let S : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let K : ℝ := S * K₀ ^ 2 + 1
  have hK : 0 < K := by
    dsimp [K]
    nlinarith [mul_nonneg hS (sq_nonneg K₀)]
  have htermBound (i : ℕ) (hi : i ∈ Finset.range (m + 1)) :
      (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i H U y‖ *
          ‖iteratedFDerivWithin ℝ (m - i) H U y‖ ≤
        (m.choose i : ℝ) * (K₀ * ε) * (K₀ * ε) := by
    have hiLe : i ≤ m := by simp only [Finset.mem_range] at hi; omega
    have hremLe : m - i ≤ m := Nat.sub_le _ _
    have hleft := hHWithin i hiLe
    have hright := hHWithin (m - i) hremLe
    have hchoose : 0 ≤ (m.choose i : ℝ) := Nat.cast_nonneg _
    calc
      _ ≤ (m.choose i : ℝ) * (K₀ * ε) *
          ‖iteratedFDerivWithin ℝ (m - i) H U y‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hleft hchoose) (norm_nonneg _)
      _ ≤ (m.choose i : ℝ) * (K₀ * ε) * (K₀ * ε) := by
        apply mul_le_mul_of_nonneg_left hright
        exact mul_nonneg hchoose (mul_nonneg hK₀.le hε.le)
  have hsumBound :
      (∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i H U y‖ *
          ‖iteratedFDerivWithin ℝ (m - i) H U y‖) ≤
        S * (K₀ ^ 2 * ε ^ 2) := by
    calc
      _ ≤ ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * (K₀ * ε) * (K₀ * ε) :=
        Finset.sum_le_sum (fun i hi ↦ htermBound i hi)
      _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) *
          ((K₀ * ε) * (K₀ * ε)) := by
        calc
          _ = ∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * ((K₀ * ε) * (K₀ * ε)) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
          _ = _ := by rw [← Finset.sum_mul]
      _ = S * (K₀ ^ 2 * ε ^ 2) := by dsimp [S]; ring
  have hdefAt : ContDiffAt ℝ m (fun z : ℂ ↦ saddleRescaledSphereDefect ε z) y := by
    have hprodOn : ContDiffOn ℝ m (fun z : ℂ ↦ H z * H z) U := hHOn.mul hHOn
    have hprodAt := (hprodOn y hyU).contDiffAt (hU.mem_nhds hyU)
    simpa only [← hproduct] using hprodAt
  have hglobalWithin :
      iteratedFDerivWithin ℝ m (fun z : ℂ ↦ saddleRescaledSphereDefect ε z) U y =
        iteratedFDeriv ℝ m (saddleRescaledSphereDefect ε) y :=
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hdefAt hyU
  rw [← hglobalWithin]
  exact hprodDefWithin.trans (hsumBound.trans (by
    nlinarith [sq_nonneg ε, hS, sq_nonneg K₀]))

/-- The Euclidean squared radius of the actual primitive parametrization is
the graph-coordinate radius squared on the horizontal chart. -/
lemma saddleParametrization_euclidean_norm_sq_eq_graph
    {z : ℂ} (hz : z ∈ saddleHorizontalChart.source) :
    ‖WithLp.toLp 2 (saddleParametrization z)‖ ^ 2 =
      ‖saddleHorizontalCoordinate z‖ ^ 2 +
        saddleGraphHeight (saddleHorizontalCoordinate z) ^ 2 := by
  rw [saddleParametrization_eq_graph hz]
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm,
    Complex.normSq_apply]
  ring


/-- In the actual horizontal graph coordinates, the sphere intersection has
rescaled horizontal radius `1 + O(epsilon^2)`. The hypothesis is exactly the
Euclidean radius equation for the graph `(q, saddleGraphHeight q)`. -/
theorem saddleGraphSphereBoundary_rescaled_radius_bound :
    ∃ K > 0, ∃ ε₀ > 0, ∀ ε : ℝ, ∀ q : ℂ,
      q ∈ saddleHorizontalChart.target → 0 < ε → ε < ε₀ →
      ‖q‖ ^ 2 + saddleGraphHeight q ^ 2 = ε ^ 2 →
      |‖ε⁻¹ • q‖ ^ 2 - 1| ≤ K ^ 2 * ε ^ 2 := by
  obtain ⟨K, hK, ε₀, hε₀, hscaled⟩ :=
    saddleGraphHeight_rescaled_uniform_bound 1 (by norm_num)
  refine ⟨K, hK, ε₀, hε₀, ?_⟩
  intro ε q _hq hε hεsmall hboundary
  let y : ℂ := ε⁻¹ • q
  have hqnorm : ‖q‖ ≤ ε := by
    apply (sq_le_sq₀ (norm_nonneg _) hε.le).1
    nlinarith [sq_nonneg (saddleGraphHeight q)]
  have hy_norm : ‖y‖ = ε⁻¹ * ‖q‖ := by
    dsimp [y]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hε.le)]
  have hy : ‖y‖ ≤ 1 := by
    rw [hy_norm]
    calc
      ε⁻¹ * ‖q‖ ≤ ε⁻¹ * ε := mul_le_mul_of_nonneg_left hqnorm (inv_nonneg.mpr hε.le)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hε)
  have hqy : ε • y = q := by
    calc
      ε • y = ε • (ε⁻¹ • q) := by rfl
      _ = (ε * ε⁻¹) • q := by rw [smul_smul]
      _ = q := by rw [mul_inv_cancel₀ (ne_of_gt hε), one_smul]
  have hheight := hscaled ε y hε hεsmall hy
  rw [hqy] at hheight
  have hdecomp : ‖y‖ ^ 2 + (ε⁻¹ * saddleGraphHeight q) ^ 2 = 1 := by
    have hn : ‖y‖ ^ 2 = ε⁻¹ ^ 2 * ‖q‖ ^ 2 := by
      rw [hy_norm]
      ring
    rw [hn]
    have hh : (ε⁻¹ * saddleGraphHeight q) ^ 2 = ε⁻¹ ^ 2 * saddleGraphHeight q ^ 2 := by ring
    rw [hh]
    field_simp [ne_of_gt hε]
    nlinarith [hboundary]
  have habs : |‖y‖ ^ 2 - 1| = (ε⁻¹ * saddleGraphHeight q) ^ 2 := by
    rw [abs_of_nonpos]
    · nlinarith [hdecomp]
    · nlinarith [hdecomp, sq_nonneg (ε⁻¹ * saddleGraphHeight q)]
  calc
    |‖ε⁻¹ • q‖ ^ 2 - 1| = |‖y‖ ^ 2 - 1| := by rfl
    _ = (ε⁻¹ * saddleGraphHeight q) ^ 2 := habs
    _ ≤ (K * ε) ^ 2 := by
      have hsq := (sq_le_sq₀ (norm_nonneg (ε⁻¹ * saddleGraphHeight q))
        (by positivity : 0 ≤ K * ε)).2 hheight
      rw [Real.norm_eq_abs] at hsq
      nlinarith [sq_abs (ε⁻¹ * saddleGraphHeight q)]
    _ = K ^ 2 * ε ^ 2 := by ring


end SteklovLean.Costa
