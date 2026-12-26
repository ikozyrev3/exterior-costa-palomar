module

public import SteklovLean.Costa.ExternalInteriorSchauder
public import SteklovLean.Costa.SchauderDifference

@[expose] public section

/-!
# The interior Schauder estimate

The estimate for `Δu + cu = f` on the unit disk, stated as
`GilbargTrudinger1983InteriorSchauder`, is proved here. The Hölder seminorm of
the second derivative is weighted by the distance to the boundary. At a small
fixed scale it is bounded by half of itself and the data, so it is bounded by
the data.
-/

noncomputable section
namespace SteklovLean.Costa
open Filter Set Topology Metric MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff NNReal
set_option maxHeartbeats 1000000

local notation:max "D2" v:max => fderiv ℝ (fderiv ℝ v)

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem bilin_norm_smul {r : ℝ} (hr : 0 ≤ r) (A : V) : ‖r • A‖ = r * ‖A‖ := by
  rw [norm_smul, Real.norm_of_nonneg hr]

theorem bilin_norm_smul_sub {r : ℝ} (hr : 0 ≤ r) (A B : V) :
    ‖r • A - r • B‖ = r * ‖A - B‖ := by
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr]

omit [NormedSpace ℝ V] in
theorem bilin_norm_sub_rev (A B : V) : ‖A - B‖ = ‖B - A‖ := norm_sub_rev A B

omit [NormedSpace ℝ V] in
theorem bilin_norm_sub_self (A : V) : ‖A - A‖ = 0 := by
  rw [sub_self, norm_zero]
end

theorem norm_smul_second {r : ℝ} (hr : 0 ≤ r) (A : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : ‖r • A‖ = r * ‖A‖ :=
  bilin_norm_smul hr A

theorem norm_smul_second_sub {r : ℝ} (hr : 0 ≤ r) (A B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :
    ‖r • A - r • B‖ = r * ‖A - B‖ :=
  bilin_norm_smul_sub hr A B

theorem second_norm_nonneg (A : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : 0 ≤ ‖A‖ := norm_nonneg A

theorem second_norm_sub_rev (A B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : ‖A - B‖ = ‖B - A‖ :=
  bilin_norm_sub_rev A B

theorem second_norm_sub_self (A : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : ‖A - A‖ = 0 := bilin_norm_sub_self A

/-- A rescaled function near a point, extended to the plane. -/
theorem scaled_global {u : ℂ → ℝ} (hu : ContDiffOn ℝ 2 u (ball (0:ℂ) 1)) {x : ℂ} {R : ℝ}
    (hR : 0 < R) (hx : 10*R ≤ 1 - ‖x‖) : ∃ v : ℂ → ℝ, ContDiff ℝ 2 v ∧
      ∀ y ∈ closedBall (0:ℂ) 4, v y = u (x + R • y) ∧
        fderiv ℝ v y = R • fderiv ℝ u (x + R • y) ∧ D2 v y = R^2 • D2 u (x + R • y) ∧
        Δ v y = R^2 * Δ u (x + R • y) := by
  have hmem {y : ℂ} (hy : ‖y‖ < 6) : x + R • y ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff]
    have h1 : ‖R • y‖ = R * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hR.le]
    have h2 := norm_add_le x (R • y)
    nlinarith
  have hat {y : ℂ} (hy : ‖y‖ < 6) : ContDiffAt ℝ 2 u (x + R • y) :=
    hu.contDiffAt (isOpen_ball.mem_nhds (hmem hy))
  let b : ContDiffBump (0:ℂ) := ⟨9/2, 5, by norm_num, by norm_num⟩
  let v : ℂ → ℝ := fun y => b y * u (x + R • y)
  have hv : ContDiff ℝ 2 v := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : ‖y‖ < 6
    · exact b.contDiff.contDiffAt.mul ((hat hy).comp y (scaled_contDiff x R).contDiffAt)
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      have h1 : y ∉ tsupport b := by
        rw [b.tsupport_eq, mem_closedBall_zero_iff]
        exact fun h => hy (lt_of_le_of_lt h (by norm_num [b]))
      filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds h1] with z hz
      simp only [v, image_eq_zero_of_notMem_tsupport hz, zero_mul]
  refine ⟨v, hv, fun y hy => ?_⟩
  have hy4 := mem_closedBall_zero_iff.mp hy
  have he : v =ᶠ[𝓝 y] fun y => u (x + R • y) := by
    have h1 : ball (0:ℂ) (9/2) ∈ 𝓝 y :=
      isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith))
    filter_upwards [h1] with z hz
    simp only [v, b.one_of_mem_closedBall (ball_subset_closedBall hz), one_mul]
  have hc := hat (y := y) (by linarith)
  refine ⟨he.eq_of_nhds, ?_, ?_, ?_⟩
  · rw [he.fderiv_eq, fderiv_scaled (hc.differentiableAt (by simp))]
  · rw [he.fderiv.fderiv_eq, fderiv_two_scaled hc]
  · rw [(laplacian_congr_nhds he).eq_of_nhds, laplacian_scaled hc]

/-- The weighted Hölder bound for the second derivative. -/
def HessWeighted (u : ℂ → ℝ) (α M : ℝ) : Prop :=
  ∀ x y : ℂ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 - ‖x‖ → δ ≤ 1 - ‖y‖ →
    δ^2 * δ^α * ‖D2 u x - D2 u y‖ ≤ M * ‖x - y‖^α

section
variable {u : ℂ → ℝ} {α M : ℝ}

theorem dist_half {x y : ℂ} {δ : ℝ} (hx : δ ≤ 1 - ‖x‖) (hy : ‖y - x‖ ≤ δ/2) :
    δ/2 ≤ 1 - ‖y‖ := by
  have := norm_sub_norm_le y x
  linarith

/-- The bound near a point, with the weight of the point. -/
theorem HessWeighted.near (h : HessWeighted u α M) (hα1 : α < 1) {x y z : ℂ}
    {δ : ℝ} (hδ : 0 < δ) (hx : δ ≤ 1 - ‖x‖) (hy : ‖y - x‖ ≤ δ/2) (hz : ‖z - x‖ ≤ δ/2) :
    δ^2 * δ^α * ‖D2 u y - D2 u z‖ ≤ 8 * M * ‖y - z‖^α := by
  have h1 := h y z (δ/2) (half_pos hδ) (dist_half hx hy) (dist_half hx hz)
  have h2 : δ^α ≤ 2 * (δ/2)^α := by
    have h3 : δ^α = 2^α * (δ/2)^α := by
      rw [← Real.mul_rpow two_pos.le (half_pos hδ).le]; congr 1; ring
    rw [h3]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (half_pos hδ).le _)
    calc (2:ℝ)^α ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hα1.le
      _ = 2 := Real.rpow_one 2
  calc δ^2 * δ^α * ‖D2 u y - D2 u z‖
      ≤ δ^2 * (2 * (δ/2)^α) * ‖D2 u y - D2 u z‖ := by gcongr
    _ = 8 * ((δ/2)^2 * (δ/2)^α * ‖D2 u y - D2 u z‖) := by ring
    _ ≤ 8 * (M * ‖y - z‖^α) := by linarith
    _ = _ := by ring

/-- A small factor with a small power. -/
theorem exists_small_power (hα : 0 < α) {θ : ℝ} (hθ : 0 < θ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s^α ≤ θ := by
  refine ⟨min 1 (θ^(1/α)), lt_min one_pos (Real.rpow_pos_of_pos hθ _), min_le_left _ _, ?_⟩
  calc (min 1 (θ^(1/α)))^α ≤ (θ^(1/α))^α :=
        Real.rpow_le_rpow (le_min zero_le_one (Real.rpow_nonneg hθ.le _)) (min_le_right _ _) hα.le
    _ = θ := by rw [← Real.rpow_mul hθ.le, one_div_mul_cancel hα.ne', Real.rpow_one]

/-- Weighted interpolation for the second derivative. -/
theorem weighted_hessian (hα : 0 < α) (hα1 : α < 1) {θ : ℝ} (hθ : 0 < θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : ℂ → ℝ) (M U : ℝ), 0 ≤ M → ContDiffOn ℝ 2 u (ball (0:ℂ) 1) →
      (∀ y ∈ ball (0:ℂ) 1, |u y| ≤ U) → HessWeighted u α M →
      ∀ x δ, 0 < δ → δ ≤ 1 - ‖x‖ → δ^2 * ‖D2 u x‖ ≤ θ * M + K * U := by
  obtain ⟨s, hs, hs1, hsθ⟩ := exists_small_power hα (show 0 < θ/8 by positivity)
  refine ⟨400/s^2, by positivity, fun u M U hM hu hU h x δ hδ hx => ?_⟩
  let R := δ/10
  have hR : 0 < R := by positivity
  obtain ⟨v, hv, hve⟩ := scaled_global hu hR (show 10*R ≤ 1 - ‖x‖ by simp only [R]; linarith)
  have hsub {y : ℂ} (hy : y ∈ closedBall (0:ℂ) (2*s)) : y ∈ closedBall (0:ℂ) 4 :=
    closedBall_subset_closedBall (by linarith) hy
  have hn (y : ℂ) : ‖x + R • y - x‖ = R * ‖y‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
  have hp : 0 < δ^α := Real.rpow_pos_of_pos hδ α
  have h0 : (0:ℂ) ∈ closedBall (0:ℂ) 4 := mem_closedBall_self (by norm_num)
  have h1 := hessian_interpolation (A := U) (κ := R^2 * (8*M*s^α/δ^2)) hv hs (fun y hy => ?_)
    fun y hy => ?_
  · rw [(hve 0 h0).2.2.1, smul_zero, add_zero,
      norm_smul_second (by positivity : 0 ≤ R^2)] at h1
    have h2 : δ^2 * ‖D2 u x‖ = 100 * (R^2 * ‖D2 u x‖) := by simp only [R]; ring
    have h3 : 100 * (R^2 * (8*M*s^α/δ^2)) = 8*M*s^α := by simp only [R]; field_simp; norm_num
    have h4 : 100 * (4*U/s^2) = 400/s^2 * U := by ring
    rw [h2]
    nlinarith
  · rw [(hve y (hsub hy)).1]
    refine hU _ (mem_ball_zero_iff.mpr ?_)
    have h2 := mem_closedBall_zero_iff.mp hy
    have h3 := dist_half hx (y := x + R • y) (by rw [hn]; simp only [R]; nlinarith)
    linarith
  · rw [(hve y (hsub hy)).2.2.1, (hve 0 h0).2.2.1,
      norm_smul_second_sub (by positivity : 0 ≤ R^2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 := mem_closedBall_zero_iff.mp hy
    have h3 := h.near hα1 hδ hx (y := x + R • y) (z := x + R • (0:ℂ))
      (by rw [hn]; simp only [R]; nlinarith) (by rw [hn, norm_zero, mul_zero]; linarith)
    have h4 : ‖x + R • y - (x + R • (0:ℂ))‖ ≤ δ * s := by
      rw [smul_zero, add_zero, hn]; simp only [R]; nlinarith
    have h5 : ‖x + R • y - (x + R • (0:ℂ))‖^α ≤ δ^α * s^α := by
      rw [← Real.mul_rpow hδ.le hs.le]
      exact Real.rpow_le_rpow (norm_nonneg _) h4 hα.le
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ hp
    calc δ^α * (‖D2 u (x + R • y) - D2 u (x + R • (0:ℂ))‖ * δ^2) = _ := by ring
      _ ≤ _ := h3
      _ ≤ 8 * M * (δ^α * s^α) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring

/-- Weighted interpolation for the first derivative. -/
theorem weighted_gradient (hα : 0 < α) (hα1 : α < 1) {θ : ℝ} (hθ : 0 < θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : ℂ → ℝ) (M U : ℝ), 0 ≤ M → ContDiffOn ℝ 2 u (ball (0:ℂ) 1) →
      (∀ y ∈ ball (0:ℂ) 1, |u y| ≤ U) → HessWeighted u α M →
      ∀ x δ, 0 < δ → δ ≤ 1 - ‖x‖ → δ * ‖fderiv ℝ u x‖ ≤ θ * M + K * U := by
  obtain ⟨K, hK, H⟩ := weighted_hessian hα hα1 hθ
  refine ⟨K + 20, by positivity, fun u M U hM hu hU h x δ hδ hx => ?_⟩
  let R := δ/10
  have hR : 0 < R := by positivity
  have hx1 : x ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU x hx1)
  obtain ⟨v, hv, hve⟩ := scaled_global hu hR (show 10*R ≤ 1 - ‖x‖ by simp only [R]; linarith)
  have hsub {y : ℂ} (hy : y ∈ closedBall (0:ℂ) 1) : y ∈ closedBall (0:ℂ) 4 :=
    closedBall_subset_closedBall (by norm_num) hy
  have hd {y : ℂ} (hy : y ∈ closedBall (0:ℂ) 1) : δ/2 ≤ 1 - ‖x + R • y‖ := by
    refine dist_half hx ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    have := mem_closedBall_zero_iff.mp hy
    simp only [R]; nlinarith
  have h0 : (0:ℂ) ∈ closedBall (0:ℂ) 4 := mem_closedBall_self (by norm_num)
  have h1 := gradient_interpolation (A := U) (K := (θ*M + K*U)/25) hv one_pos
    (fun y hy => ?_) fun y hy => ?_
  · rw [(hve 0 h0).2.1, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg hR.le] at h1
    have h2 : δ * ‖fderiv ℝ u x‖ = 10 * (R * ‖fderiv ℝ u x‖) := by simp only [R]; ring
    have h3 : 0 ≤ θ*M + K*U := by positivity
    rw [h2]
    linarith
  · rw [(hve y (hsub hy)).1]
    exact hU _ (mem_ball_zero_iff.mpr (by linarith [hd hy]))
  · rw [(hve y (hsub hy)).2.2.1, norm_smul_second (by positivity : 0 ≤ R^2)]
    have h2 := H u M U hM hu hU h (x + R • y) (δ/2) (half_pos hδ) (hd hy)
    have h3 : R^2 * ‖D2 u (x + R • y)‖ = ((δ/2)^2 * ‖D2 u (x + R • y)‖)/25 := by
      simp only [R]; ring
    rw [h3]
    linarith

/-- The data of the equation. -/
structure SchauderData (u : ℂ → ℝ) (α cS cH U F : ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 u (ball (0:ℂ) 1)
  sup : ∀ y ∈ ball (0:ℂ) 1, |u y| ≤ U
  laplacian : ∀ x ∈ ball (0:ℂ) 1, ∀ y ∈ ball (0:ℂ) 1,
    |Δ u y - Δ u x| ≤ (F + cH * U) * ‖y - x‖^α + cS * |u y - u x|

/-- The variation of the Laplacian near a point. -/
theorem weighted_laplacian (hα : 0 < α) (hα1 : α < 1) {cS cH : ℝ} (hcS : 0 ≤ cS) (hcH : 0 ≤ cH)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : ℂ → ℝ) (M U F : ℝ), 0 ≤ M → 0 ≤ F → SchauderData u α cS cH U F →
      HessWeighted u α M → ∀ x y δ, 0 < δ → δ ≤ 1 - ‖x‖ → ‖y - x‖ ≤ δ/2 →
        δ^α * |Δ u y - Δ u x| ≤ (θ * M + K * (U + F)) * ‖y - x‖^α := by
  obtain ⟨K, hK, H⟩ := weighted_gradient hα hα1 (show 0 < θ/(2*(cS+1)) by positivity)
  refine ⟨1 + cH + 2*cS*K, by positivity, fun u M U F hM hF hD h x y δ hδ hx hy => ?_⟩
  have hx1 : x ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have hy1 : y ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by linarith [dist_half hx hy])
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hD.sup x hx1)
  have hp : 0 < δ^α := Real.rpow_pos_of_pos hδ α
  have hδ1 : δ ≤ 1 := by linarith [norm_nonneg x]
  have hp1 : δ^α ≤ 1 := Real.rpow_le_one hδ.le hδ1 hα.le
  let Q := θ/(2*(cS+1)) * M + K * U
  have hQ : 0 ≤ Q := by positivity
  have hin {z : ℂ} (hz : z ∈ closedBall x (δ/2)) : δ/2 ≤ 1 - ‖z‖ :=
    dist_half hx (by rwa [mem_closedBall, dist_eq_norm] at hz)
  have h1 : |u y - u x| ≤ 2*Q/δ * ‖y - x‖ := by
    rw [← Real.norm_eq_abs]
    refine (convex_closedBall x (δ/2)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z hz => ?_) (fun z hz => ?_) (mem_closedBall_self (half_pos hδ).le)
      (by rwa [mem_closedBall, dist_eq_norm])
    · exact (hD.smooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
        (by linarith [hin hz])))).differentiableAt (by simp)
    · have h2 := H u M U hM hD.smooth hD.sup h z (δ/2) (half_pos hδ) (hin hz)
      rw [le_div_iff₀ hδ]
      linarith
  let r := ‖y - x‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have h2 : δ^α * (r/δ) ≤ r^α := by
    have h3 : r/δ ≤ (r/δ)^α := by
      refine Real.self_le_rpow_of_le_one (by positivity) ?_ hα1.le
      rw [div_le_one hδ]; linarith
    calc δ^α * (r/δ) ≤ δ^α * (r/δ)^α := mul_le_mul_of_nonneg_left h3 hp.le
      _ = r^α := by
        rw [← Real.mul_rpow hδ.le (by positivity)]; congr 1; field_simp
  have h4 := hD.laplacian x hx1 y hy1
  have hra : 0 ≤ r^α := Real.rpow_nonneg hr0 α
  have hQ2 : 2 * cS * Q ≤ θ * M + 2*cS*K*U := by
    have h5 : 2 * cS * (θ/(2*(cS+1)) * M) ≤ θ * M := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hM
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    simp only [Q]; linarith
  calc δ^α * |Δ u y - Δ u x| ≤ δ^α * ((F + cH*U) * r^α + cS * (2*Q/δ * r)) :=
        mul_le_mul_of_nonneg_left (h4.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left h1 hcS))) hp.le
    _ = δ^α * ((F + cH*U) * r^α) + 2*cS*Q * (δ^α * (r/δ)) := by ring
    _ ≤ 1 * ((F + cH*U) * r^α) + 2*cS*Q * r^α := by gcongr
    _ = (F + cH*U + 2*cS*Q) * r^α := by ring
    _ ≤ (θ * M + (1 + cH + 2*cS*K) * (U + F)) * r^α := by
        refine mul_le_mul_of_nonneg_right ?_ hra
        nlinarith [mul_nonneg hcH hF, mul_nonneg (mul_nonneg hcS hK) hF]

/-- **The absorption step.** -/
theorem weighted_step (hα : 0 < α) (hα1 : α < 1) {cS cH : ℝ} (hcS : 0 ≤ cS) (hcH : 0 ≤ cH) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : ℂ → ℝ) (M U F : ℝ), 0 ≤ M → 0 ≤ F → SchauderData u α cS cH U F →
      HessWeighted u α M → HessWeighted u α (M/2 + K * (U + F)) := by
  obtain ⟨C, hC, HV⟩ := hessian_variation
  obtain ⟨η, hη, hη1, hηC⟩ := exists_small_power (show 0 < 1 - α by linarith)
    (show 0 < 1/(512*C) by positivity)
  have hηα : 0 < η^α := Real.rpow_pos_of_pos hη α
  obtain ⟨s, hs, hs1, hsη⟩ := exists_small_power hα (show 0 < η^α/512 by positivity)
  let N := 4*C/(η^α*s^2)
  have hN : 0 < N := by positivity
  obtain ⟨K₁, hK₁, H₁⟩ := weighted_laplacian hα hα1 hcS hcH (show 0 < 1/(16*N) by positivity)
  obtain ⟨K₂, hK₂, H₂⟩ := weighted_hessian hα hα1 (show 0 < η/80 by positivity)
  refine ⟨N*K₁ + 20*K₂/η, by positivity, fun u M U F hM hF hD h x y δ hδ hx hy => ?_⟩
  have hx1 : x ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hD.sup x hx1)
  have hp : 0 < δ^α := Real.rpow_pos_of_pos hδ α
  have hδ1 : δ ≤ 1 := by linarith [norm_nonneg x]
  rcases eq_or_ne x y with rfl | hxy
  · rw [second_norm_sub_self, sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero, mul_zero]
  let r := ‖x - y‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hrα : 0 < r^α := Real.rpow_pos_of_pos hr α
  change _ ≤ _ * r^α
  by_cases hfar : η*δ/10 < r
  · -- distant points
    have h1 := H₂ u M U hM hD.smooth hD.sup h x δ hδ hx
    have h2 := H₂ u M U hM hD.smooth hD.sup h y δ hδ hy
    have h3 : δ^α ≤ 10/η * r^α := by
      calc δ^α ≤ (10/η * r)^α := by
            refine Real.rpow_le_rpow hδ.le ?_ hα.le
            rw [div_mul_eq_mul_div, le_div_iff₀ hη]; linarith
        _ = (10/η)^α * r^α := Real.mul_rpow (by positivity) hr.le
        _ ≤ 10/η * r^α := by
            refine mul_le_mul_of_nonneg_right ?_ hrα.le
            refine (Real.rpow_le_rpow_of_exponent_le ?_ hα1.le).trans_eq (Real.rpow_one _)
            rw [le_div_iff₀ hη]; linarith
    have h4 : δ^2 * ‖D2 u x - D2 u y‖ ≤ 2 * (η/80*M + K₂*U) := by
      have := mul_le_mul_of_nonneg_left (norm_sub_le (D2 u x) (D2 u y)) (sq_nonneg δ)
      linarith
    have h5 : 0 ≤ η/80*M + K₂*U := by positivity
    calc δ^2 * δ^α * ‖D2 u x - D2 u y‖ = (δ^2 * ‖D2 u x - D2 u y‖) * δ^α := by ring
      _ ≤ (2 * (η/80*M + K₂*U)) * (10/η * r^α) :=
          mul_le_mul h4 h3 hp.le (by positivity)
      _ = (M/4 + 20*K₂/η*U) * r^α := by field_simp; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hrα.le
          have a1 : 0 ≤ N*K₁*(U+F) := by positivity
          have a2 : 0 ≤ 20*K₂/η*F := by positivity
          have a3 : (N*K₁ + 20*K₂/η)*(U+F) = N*K₁*(U+F) + 20*K₂/η*U + 20*K₂/η*F := by ring
          rw [a3]; linarith
  · -- near points
    rw [not_lt] at hfar
    let R := r/η
    have hR : 0 < R := by positivity
    have hRδ : R ≤ δ/10 := by
      simp only [R]; rw [div_le_iff₀ hη]; linarith
    have hRη : R*η = r := by simp only [R]; field_simp
    have hRα : 0 < R^α := Real.rpow_pos_of_pos hR α
    have hRα' : R^α = r^α/η^α := Real.div_rpow hr.le hη.le α
    let k : ℂ := R⁻¹ • (y - x)
    have hk : ‖k‖ = η := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, norm_sub_rev, ← div_eq_inv_mul,
        div_eq_iff hR.ne', mul_comm]
      exact hRη.symm
    have hky : x + R • k = y := by simp only [k]; rw [smul_inv_smul₀ hR.ne', add_sub_cancel]
    obtain ⟨v, hv, hve⟩ := scaled_global hD.smooth hR (show 10*R ≤ 1 - ‖x‖ by linarith)
    have hn (y : ℂ) : ‖x + R • y - x‖ = R * ‖y‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    have hn4 {y : ℂ} (hy : y ∈ closedBall (0:ℂ) 4) : ‖x + R • y - x‖ ≤ δ/2 := by
      rw [hn]
      have := mem_closedBall_zero_iff.mp hy
      nlinarith
    have hR2 : 0 ≤ R^2 := by positivity
    have hW : 0 < δ^2*δ^α := by positivity
    -- the variation of the second derivative at the points of the disk
    have hvar {y z : ℂ} (hy : y ∈ closedBall (0:ℂ) 4) (hz : z ∈ closedBall (0:ℂ) 4) {t : ℝ}
        (ht : 0 ≤ t) (hyz : ‖y - z‖ ≤ t) :
        ‖D2 v y - D2 v z‖ ≤ R^2 * (8*M*(R^α*t^α)/(δ^2*δ^α)) := by
      rw [(hve y hy).2.2.1, (hve z hz).2.2.1, norm_smul_second_sub hR2]
      refine mul_le_mul_of_nonneg_left ?_ hR2
      rw [le_div_iff₀ hW, mul_comm]
      refine (h.near hα1 hδ hx (hn4 hy) (hn4 hz)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.mul_rpow hR.le ht]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hα.le
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hR.le]
      exact mul_le_mul_of_nonneg_left hyz hR.le
    have h0 : (0:ℂ) ∈ closedBall (0:ℂ) 4 := mem_closedBall_self (by norm_num)
    have hk4 : k ∈ closedBall (0:ℂ) 4 := mem_closedBall_zero_iff.mpr (by rw [hk]; linarith)
    let E := 1/(16*N) * M + K₁ * (U + F)
    have hE : 0 ≤ E := by positivity
    have key := HV v hv (R^2 * (8*M*(R^α*4^α)/(δ^2*δ^α))) (R^2 * (E*(R^α*4^α)/δ^α))
      (R^2 * (8*M*(R^α*(2*s)^α)/(δ^2*δ^α))) s hs hs1
      (fun y hy => hvar hy h0 (by norm_num) (by rw [sub_zero]; exact mem_closedBall_zero_iff.mp hy))
      (fun y hy => ?_) k (hk.trans_le hη1)
      (fun y hy => hvar (closedBall_subset_closedBall (by linarith) hy) h0 (by positivity)
        (by rw [sub_zero]; exact mem_closedBall_zero_iff.mp hy))
      (fun y hy => ?_)
    · -- conclusion
      rw [(hve k hk4).2.2.1, (hve 0 h0).2.2.1, hky, smul_zero, add_zero,
        norm_smul_second_sub hR2, hk, second_norm_sub_rev] at key
      have p4 : (4:ℝ)^α ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le).trans_eq (Real.rpow_one _)
      have p2 : (2*s)^α ≤ 2 * s^α := by
        rw [Real.mul_rpow two_pos.le hs.le]
        exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one_le_two
          hα1.le).trans_eq (Real.rpow_one _)) (Real.rpow_nonneg hs.le _)
      let X := δ^2*δ^α*‖D2 u x - D2 u y‖
      have k1 : X ≤ C*(8*M*(R^α*4^α)*η + δ^2*E*(R^α*4^α)/s^2) + 2*(8*M*(R^α*(2*s)^α)) := by
        have e1 : R^2*X = (δ^2*δ^α)*(R^2*‖D2 u x - D2 u y‖) := by simp only [X]; ring
        have e2 := mul_le_mul_of_nonneg_left key hW.le
        rw [← e1] at e2
        have e3 : (δ^2*δ^α)*(C*(R^2 * (8*M*(R^α*4^α)/(δ^2*δ^α))*η +
            R^2 * (E*(R^α*4^α)/δ^α)/s^2) + 2*(R^2 * (8*M*(R^α*(2*s)^α)/(δ^2*δ^α)))) =
            R^2*(C*(8*M*(R^α*4^α)*η + δ^2*E*(R^α*4^α)/s^2) + 2*(8*M*(R^α*(2*s)^α))) := by
          field_simp
        rw [e3] at e2
        exact le_of_mul_le_mul_left e2 (by positivity)
      have hδ2 : δ^2 ≤ 1 := by nlinarith
      have hs2 : 0 < s^2 := by positivity
      have k2 : X ≤ C*(8*M*(R^α*4)*η + 1*E*(R^α*4)/s^2) + 2*(8*M*(R^α*(2*s^α))) := by
        refine k1.trans ?_
        gcongr
      have k3 : C*(8*M*(R^α*4)*η + 1*E*(R^α*4)/s^2) + 2*(8*M*(R^α*(2*s^α))) =
          (32*M*(C*(η/η^α)) + N*E + 32*M*(s^α/η^α)) * r^α := by
        rw [hRα']; simp only [N]; field_simp; ring
      have k4 : C*(η/η^α) ≤ 1/512 := by
        have e1 : η/η^α = η^(1-α) := by rw [Real.rpow_sub hη, Real.rpow_one]
        rw [e1]
        calc C*η^(1-α) ≤ C*(1/(512*C)) := mul_le_mul_of_nonneg_left hηC hC.le
          _ = 1/512 := by field_simp
      have k5 : s^α/η^α ≤ 1/512 := by
        rw [div_le_iff₀ hηα]; linarith
      have k6 : N*E = M/16 + N*K₁*(U+F) := by simp only [E]; field_simp
      change X ≤ _
      refine k2.trans (k3.trans_le (mul_le_mul_of_nonneg_right ?_ hrα.le))
      rw [k6]
      have k7 := mul_le_mul_of_nonneg_left k4 hM
      have k8 := mul_le_mul_of_nonneg_left k5 hM
      have a1 : 0 ≤ 20*K₂/η*(U+F) := by positivity
      have a2 : (N*K₁ + 20*K₂/η)*(U+F) = N*K₁*(U+F) + 20*K₂/η*(U+F) := by ring
      rw [a2]
      linarith
    · -- the Laplacian
      rw [(hve y hy).2.2.2, (hve 0 h0).2.2.2, smul_zero, add_zero, ← mul_sub, abs_mul,
        abs_of_nonneg hR2]
      refine mul_le_mul_of_nonneg_left ?_ hR2
      rw [le_div_iff₀ hp, mul_comm]
      refine (H₁ u M U F hM hF hD h x _ δ hδ hx (hn4 hy)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hE
      rw [← Real.mul_rpow hR.le (by norm_num), hn]
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hR.le) hα.le
    · rw [mem_closedBall, dist_eq_norm] at hy
      refine hvar (mem_closedBall_zero_iff.mpr ?_) hk4 (by positivity) hy
      calc ‖y‖ = ‖(y - k) + k‖ := by rw [sub_add_cancel]
        _ ≤ 2*s + η := (norm_add_le _ _).trans (add_le_add hy hk.le)
        _ ≤ 4 := by linarith

/-- The weighted seminorm is bounded by the data. -/
theorem weighted_estimate (hα : 0 < α) (hα1 : α < 1) {cS cH : ℝ} (hcS : 0 ≤ cS) (hcH : 0 ≤ cH) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : ℂ → ℝ) (M U F : ℝ), 0 ≤ M → 0 ≤ F → SchauderData u α cS cH U F →
      HessWeighted u α M → HessWeighted u α (K * (U + F)) := by
  obtain ⟨K, hK, H⟩ := weighted_step hα hα1 hcS hcH
  refine ⟨2*K, by positivity, fun u M U F hM hF hD h => ?_⟩
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hD.sup 0 (mem_ball_self one_pos))
  have hn (n : ℕ) : HessWeighted u α (M*(1/2)^n + 2*K*(U+F)) := by
    induction n with
    | zero =>
      intro x y δ hδ hx hy
      refine (h x y δ hδ hx hy).trans (mul_le_mul_of_nonneg_right ?_
        (Real.rpow_nonneg (norm_nonneg _) _))
      have : 0 ≤ 2*K*(U+F) := by positivity
      simpa using this
    | succ n ih =>
      have h1 := H u _ U F (by positivity) hF hD ih
      convert h1 using 1
      rw [pow_succ]; ring
  intro x y δ hδ hx hy
  have ht : Tendsto (fun n : ℕ => (M*(1/2:ℝ)^n + 2*K*(U+F)) * ‖x - y‖^α) atTop
      (𝓝 ((M*0 + 2*K*(U+F)) * ‖x - y‖^α)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul M).add_const
      _).mul_const _
  rw [mul_zero, zero_add] at ht
  exact ge_of_tendsto' ht fun n => hn n x y δ hδ hx hy

end

/-! ### The statement with iterated derivatives -/

theorem iterated_two_sub_le (u : ℂ → ℝ) (x y : ℂ) :
    ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤ ‖D2 u x - D2 u y‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (second_norm_nonneg _) fun m => ?_
  rw [_root_.sub_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, Fin.prod_univ_two,
    ← _root_.sub_apply, ← _root_.sub_apply, ← mul_assoc]
  exact ContinuousLinearMap.le_opNorm₂ _ _ _

theorem iterated_two_le (u : ℂ → ℝ) (x : ℂ) : ‖iteratedFDeriv ℝ 2 u x‖ ≤ ‖D2 u x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (second_norm_nonneg _) fun m => ?_
  rw [iteratedFDeriv_two_apply, Fin.prod_univ_two, ← mul_assoc]
  exact ContinuousLinearMap.le_opNorm₂ _ _ _

theorem second_sub_le_iterated (u : ℂ → ℝ) (x y : ℂ) :
    ‖D2 u x - D2 u y‖ ≤ ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _) fun a b => ?_
  have h := (iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y).le_opNorm ![a, b]
  rw [_root_.sub_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
    Fin.prod_univ_two] at h
  simpa [mul_assoc] using h

/-- **The interior Schauder estimate.** It proves `GilbargTrudinger1983InteriorSchauder`. -/
theorem interiorSchauder : GilbargTrudinger1983InteriorSchauder := by
  intro α hα hα1 cS cH
  have hα' : (0:ℝ) < α := by exact_mod_cast hα
  have hα1' : (α:ℝ) < 1 := by exact_mod_cast hα1
  obtain ⟨K, hK, H⟩ := weighted_estimate hα' hα1' cS.coe_nonneg cH.coe_nonneg
  obtain ⟨K₁, hK₁, H₁⟩ := weighted_hessian hα' hα1' one_pos
  obtain ⟨K₂, hK₂, H₂⟩ := weighted_gradient hα' hα1' one_pos
  let C : ℝ := 8*K + 4*K₁ + 2*K₂ + 1
  have hC : 0 < C := by positivity
  refine ⟨⟨C, hC.le⟩, by exact_mod_cast hC, ?_⟩
  intro u c f U Fs F S hu hS hcH hcS hFH _ hU he
  have hsub {y : ℂ} (hy : y ∈ ball (0:ℂ) (1/2)) : y ∈ ball (0:ℂ) 1 :=
    ball_subset_ball (by norm_num) hy
  have hD : SchauderData u α cS cH U F := by
    refine ⟨hu, fun y hy => hU ⟨y, hy⟩, fun x hx y hy => ?_⟩
    have e1 := he ⟨x, hx⟩
    have e2 := he ⟨y, hy⟩
    have e3 := hFH.dist_le ⟨y, hy⟩ ⟨x, hx⟩
    have e4 := hcH.dist_le ⟨y, hy⟩ ⟨x, hx⟩
    rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm] at e3 e4
    have e5 := hU ⟨x, hx⟩
    have e6 := hcS ⟨y, hy⟩
    rw [Real.norm_eq_abs] at e5 e6
    simp only at e1 e2 e3 e4 e5 e6
    have e7 : Δ u y - Δ u x = (f y - f x) - (c y - c x) * u x - c y * (u y - u x) := by
      linear_combination e2 - e1
    rw [e7]
    calc _ ≤ |f y - f x| + |(c y - c x) * u x| + |c y * (u y - u x)| :=
          (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ F * ‖y - x‖^(α:ℝ) + (cH * ‖y - x‖^(α:ℝ)) * U + cS * |u y - u x| := by
          rw [abs_mul, abs_mul]
          gcongr
      _ = _ := by ring
  have hM : HessWeighted u α S := by
    intro x y δ hδ hx hy
    have h1 := hS.dist_le ⟨x, mem_ball_zero_iff.mpr (by linarith)⟩
      ⟨y, mem_ball_zero_iff.mpr (by linarith)⟩
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm] at h1
    have hδ1 : δ ≤ 1 := by linarith [norm_nonneg x]
    have h2 : δ^2 * δ^(α:ℝ) ≤ 1 :=
      (mul_le_mul (by nlinarith : δ^2 ≤ 1) (Real.rpow_le_one hδ.le hδ1 hα'.le)
        (Real.rpow_nonneg hδ.le _) zero_le_one).trans_eq (one_mul 1)
    calc _ ≤ 1 * ‖D2 u x - D2 u y‖ := mul_le_mul_of_nonneg_right h2 (second_norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact (second_sub_le_iterated u x y).trans h1
  have hW := H u S U F S.coe_nonneg F.coe_nonneg hD hM
  have hT : 0 ≤ K * ((U:ℝ) + F) := by positivity
  have hhalf {y : ℂ} (hy : y ∈ ball (0:ℂ) (1/2)) : (1/2:ℝ) ≤ 1 - ‖y‖ := by
    linarith [mem_ball_zero_iff.mp hy]
  have hU0 : (0:ℝ) ≤ U := U.coe_nonneg
  have hF0 : (0:ℝ) ≤ F := F.coe_nonneg
  have hFs0 : (0:ℝ) ≤ Fs := Fs.coe_nonneg
  have hZ : C * ((U:ℝ) + Fs + F) = 8*(K*(U+F)) + 4*(K₁*(U+F)) + 2*(K₂*(U+F)) + (U+F) + C*Fs := by
    simp only [C]; ring
  have z1 : 0 ≤ K₁*((U:ℝ)+F) := by positivity
  have z2 : 0 ≤ K₂*((U:ℝ)+F) := by positivity
  have z3 : 0 ≤ C*(Fs:ℝ) := by positivity
  have z4 : K₁*(U:ℝ) ≤ K₁*((U:ℝ)+F) := by gcongr; linarith
  have z5 : K₂*(U:ℝ) ≤ K₂*((U:ℝ)+F) := by gcongr; linarith
  refine ⟨fun y => ⟨?_, ?_, ?_⟩, ?_⟩
  · change ‖u y‖ ≤ C * ((U:ℝ) + Fs + F)
    have h1 := hU ⟨y, hsub y.2⟩
    simp only at h1
    rw [hZ]; linarith
  · change ‖fderiv ℝ u y‖ ≤ C * ((U:ℝ) + Fs + F)
    have h1 := H₂ u _ U hT hu hD.sup hW y (1/2) (by norm_num) (hhalf y.2)
    rw [hZ]; linarith
  · change ‖iteratedFDeriv ℝ 2 u y‖ ≤ C * ((U:ℝ) + Fs + F)
    have h1 := H₁ u _ U hT hu hD.sup hW y (1/2) (by norm_num) (hhalf y.2)
    refine (iterated_two_le u y).trans ?_
    rw [hZ]; linarith
  · intro x y
    rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg, ← ENNReal.coe_mul,
      ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_rpow, coe_nndist,
      coe_nndist]
    change _ ≤ (C * ((U:ℝ) + Fs + F)) * _
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    refine (iterated_two_sub_le u x y).trans ?_
    have h1 := hW x y (1/2) (by norm_num) (hhalf x.2) (hhalf y.2)
    have h2 : (1/2:ℝ) ≤ (1/2:ℝ)^(α:ℝ) :=
      Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) hα1'.le
    have h3 : (1/8:ℝ) * ‖D2 u x - D2 u y‖ ≤ (1/2)^2 * (1/2)^(α:ℝ) * ‖D2 u x - D2 u y‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (second_norm_nonneg _)
    have h4 : 0 ≤ ‖(x:ℂ) - y‖^(α:ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    calc _ ≤ (8 * (K*(U+F))) * ‖(x:ℂ) - y‖^(α:ℝ) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hZ]; linarith) h4

end SteklovLean.Costa
