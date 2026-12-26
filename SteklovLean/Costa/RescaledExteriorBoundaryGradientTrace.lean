module

public import SteklovLean.Costa.RescaledMovingHoleGlobalLimit

@[expose] public section

/-! The radial Hessian estimate extends the full limiting gradient to a
continuous field on the unit circle. -/

noncomputable section
set_option maxHeartbeats 10000000

namespace SteklovLean.Costa

open Filter Topology
open scoped BoundedContinuousFunction

def costaRescaledExteriorGradientAtRadius
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (y : ℂ) (hy : ‖y‖ = 1) (r : ℝ) (hr : 1 < r) : CostaRescaledGradientCLM :=
  costaRescaledExteriorLimitGradient Lg ⟨r • y, by
    change 1 < ‖(r : ℂ) * y‖
    have hrpos : 0 < r := by linarith
    have hrNorm : ‖(r : ℂ)‖ = r := RCLike.norm_of_nonneg hrpos.le
    rw [norm_mul, hrNorm, hy, mul_one]
    exact hr⟩

theorem costaRescaledExteriorLimitGradient_radial_trace_distance
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitGradient Lg ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitHessian Lh ⟨z, hz⟩) z)
    (C : ℝ)
    (hbound : ∀ z,
      ‖costaRescaledExteriorLimitHessian Lh z‖ ≤ C)
    (y : ℂ) (hy : ‖y‖ = 1)
    (trace : CostaRescaledGradientCLM)
    (htrace : Tendsto (costaRescaledExteriorRayGradient Lg y hy)
      atTop (𝓝 trace))
    (r : ℝ) (hr : 1 < r) :
    dist (costaRescaledExteriorGradientAtRadius Lg y hy r hr) trace ≤ C * (r - 1) := by
  let radii : ℕ → ℝ := costaExteriorTraceRadius
  have hradii_lim : Tendsto radii atTop (𝓝 1) := by
    have hinv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have h := hconst.add hinv
    change Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1)
    simpa using h
  have hradiiExterior (n : ℕ) : 1 < radii n := by
    change 1 < costaExteriorTraceRadius n
    exact costaExteriorTraceRadius_gt_one n
  have hdistLeft : Tendsto
      (fun n => dist (costaRescaledExteriorGradientAtRadius Lg y hy r hr)
        (costaRescaledExteriorRayGradient Lg y hy n)) atTop
      (𝓝 (dist (costaRescaledExteriorGradientAtRadius Lg y hy r hr) trace)) :=
    tendsto_const_nhds.dist htrace
  have hdistRight : Tendsto (fun n => C * dist r (radii n)) atTop
      (𝓝 (C * dist r 1)) := by
    have hdistR : Tendsto (fun n => dist r (radii n)) atTop (𝓝 (dist r 1)) :=
      tendsto_const_nhds.dist hradii_lim
    have h := hdistR.const_mul C
    simpa using h
  have hpointwise (n : ℕ) :
      dist (costaRescaledExteriorGradientAtRadius Lg y hy r hr)
          (costaRescaledExteriorRayGradient Lg y hy n) ≤
        C * dist r (radii n) := by
    have hrad := costaRescaledExteriorLimitGradient_radial_lipschitz
      Lg Lh hderivExterior C hbound y hy r (radii n) hr (hradiiExterior n)
    have hgradEq : costaRescaledExteriorGradientAtRadius Lg y hy (radii n)
        (hradiiExterior n) = costaRescaledExteriorRayGradient Lg y hy n := by
      rfl
    rw [dist_eq_norm, Real.dist_eq]
    change ‖costaRescaledExteriorGradientAtRadius Lg y hy r hr -
      costaRescaledExteriorRayGradient Lg y hy n‖ ≤ C * |r - radii n|
    have hrad' :
        ‖costaRescaledExteriorGradientAtRadius Lg y hy (radii n) (hradiiExterior n) -
          costaRescaledExteriorGradientAtRadius Lg y hy r hr‖ ≤ C * |radii n - r| := hrad
    rw [← hgradEq]
    calc
      _ = ‖costaRescaledExteriorGradientAtRadius Lg y hy r hr -
          costaRescaledExteriorGradientAtRadius Lg y hy (radii n) (hradiiExterior n)‖ := by rfl
      _ = ‖costaRescaledExteriorGradientAtRadius Lg y hy (radii n) (hradiiExterior n) -
          costaRescaledExteriorGradientAtRadius Lg y hy r hr‖ := norm_sub_rev _ _
      _ ≤ C * |radii n - r| := hrad'
      _ = C * |r - radii n| := by rw [abs_sub_comm]
  have hle : dist (costaRescaledExteriorGradientAtRadius Lg y hy r hr) trace ≤
      C * dist r 1 := le_of_tendsto_of_tendsto' hdistLeft hdistRight hpointwise
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr)] at hle
  exact hle

theorem costaRescaledExteriorLimitGradient_segment_bound
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitGradient Lg ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitHessian Lh ⟨z, hz⟩) z)
    (C : ℝ) (hbound : ∀ z,
      ‖costaRescaledExteriorLimitHessian Lh z‖ ≤ C)
    (x₀ x₁ : ℂ) (hsegment : ∀ z ∈ segment ℝ x₀ x₁, 1 < ‖z‖) :
    ‖costaRescaledExteriorLimitGradient Lg ⟨x₁, hsegment x₁ (right_mem_segment ℝ x₀ x₁)⟩ -
      costaRescaledExteriorLimitGradient Lg ⟨x₀, hsegment x₀ (left_mem_segment ℝ x₀ x₁)⟩‖ ≤
      C * ‖x₁ - x₀‖ := by
  let f : ℂ → CostaRescaledGradientCLM := fun z => if hz : 1 < ‖z‖ then
    costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩ else 0
  have hderiv (z : ℂ) (hz : z ∈ segment ℝ x₀ x₁) : DifferentiableAt ℝ f z := by
    have h := hderivExterior z (hsegment z hz)
    simpa [f] using h.differentiableAt
  have hderivBound (z : ℂ) (hz : z ∈ segment ℝ x₀ x₁) : ‖fderiv ℝ f z‖ ≤ C := by
    have hexterior := hsegment z hz
    have h := hderivExterior z hexterior
    have hfd : fderiv ℝ f z = costaRescaledExteriorLimitHessian Lh ⟨z, hexterior⟩ := by
      simpa [f] using h.fderiv
    rw [hfd]
    exact hbound ⟨z, hexterior⟩
  have hmv := (convex_segment x₀ x₁).norm_image_sub_le_of_norm_fderiv_le
    hderiv hderivBound (left_mem_segment ℝ x₀ x₁)
      (right_mem_segment ℝ x₀ x₁)
  have hvalue₁ : f x₁ =
      costaRescaledExteriorLimitGradient Lg
        ⟨x₁, hsegment x₁ (right_mem_segment ℝ x₀ x₁)⟩ := by
    change (if hz : 1 < ‖x₁‖ then _ else 0) = _
    rw [dite_eq_left (hsegment x₁ (right_mem_segment ℝ x₀ x₁))]
  have hvalue₀ : f x₀ =
      costaRescaledExteriorLimitGradient Lg
        ⟨x₀, hsegment x₀ (left_mem_segment ℝ x₀ x₁)⟩ := by
    change (if hz : 1 < ‖x₀‖ then _ else 0) = _
    rw [dite_eq_left (hsegment x₀ (left_mem_segment ℝ x₀ x₁))]
  calc
    _ = ‖f x₁ - f x₀‖ := by rw [← hvalue₁, ← hvalue₀]
    _ ≤ C * ‖x₁ - x₀‖ := hmv

noncomputable def costaRescaledExteriorBoundaryGradientTrace
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitGradient Lg ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitHessian Lh ⟨z, hz⟩) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z,
      ‖costaRescaledExteriorLimitHessian Lh z‖ ≤ C)
    (y : {z : ℂ // ‖z‖ = 1}) : CostaRescaledGradientCLM :=
  Classical.choose (costaRescaledExteriorLimitGradient_radial_trace_exists
    Lg Lh hderivExterior C hC hbound y.val y.property)

theorem costaRescaledExteriorBoundaryGradientTrace_continuous
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitGradient Lg ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitHessian Lh ⟨z, hz⟩) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z,
      ‖costaRescaledExteriorLimitHessian Lh z‖ ≤ C) :
    Continuous (costaRescaledExteriorBoundaryGradientTrace
      Lg Lh hderivExterior C hC hbound) := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ : ℝ := min (1 / 8) (ε / (20 * C + 1))
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  refine ⟨δ, hδpos, ?_⟩
  intro y' hy'
  let d : ℝ := dist (y'.val) (y.val)
  have hd_nonneg : 0 ≤ d := dist_nonneg
  have hd_lt : d < δ := hy'
  have hd_small : d ≤ 1 / 8 := le_of_lt (lt_of_lt_of_le hd_lt (min_le_left _ _))
  have hd_eps : d < ε / (20 * C + 1) := lt_of_lt_of_le hd_lt (min_le_right _ _)
  have htrace_y := Classical.choose_spec (costaRescaledExteriorLimitGradient_radial_trace_exists
    Lg Lh hderivExterior C hC hbound y.val y.property)
  have htrace_y' := Classical.choose_spec (costaRescaledExteriorLimitGradient_radial_trace_exists
    Lg Lh hderivExterior C hC hbound y'.val y'.property)
  by_cases hzero : d = 0
  · have hyEq : y' = y := Subtype.ext (dist_eq_zero.mp hzero)
    simpa [hyEq] using hε
  · have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hzero)
    let R : ℝ := 1 + 4 * d
    have hRgt : 1 < R := by dsimp [R]; nlinarith
    have hRpos : 0 < R := lt_trans zero_lt_one hRgt
    have hseg : ∀ z ∈ segment ℝ (R • y.val) (R • y'.val), 1 < ‖z‖ := by
      intro z hz
      rw [segment_eq_image_lineMap] at hz
      rcases hz with ⟨t, ht, rfl⟩
      have hline : AffineMap.lineMap (R • y.val) (R • y'.val) t =
          R • ((1 - t) • y.val + t • y'.val) := by
        rw [AffineMap.lineMap_apply_module, smul_add, smul_smul, smul_smul]
        module
      rw [hline]
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have hclose : ‖((1 - t) • y.val + t • y'.val) - y.val‖ ≤ d := by
        have hEq : ((1 - t) • y.val + t • y'.val) - y.val = t • (y'.val - y.val) := by
          module
        rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
        calc
          t * ‖y'.val - y.val‖ ≤ 1 * ‖y'.val - y.val‖ := by
            exact mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
          _ = d := by simp [d, dist_eq_norm]
      have hunity_lower : 1 - d ≤ ‖(1 - t) • y.val + t • y'.val‖ := by
        have h := norm_sub_norm_le y.val ((1 - t) • y.val + t • y'.val)
        rw [y.property] at h
        rw [norm_sub_rev] at h
        linarith
      have hscale : ‖(R : ℝ) • ((1 - t) • y.val + t • y'.val)‖ =
          R * ‖(1 - t) • y.val + t • y'.val‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRpos]
      rw [hscale]
      have hprod : 1 < R * (1 - d) := by
        dsimp [R]
        nlinarith [mul_nonneg hd_pos.le (by linarith : 0 ≤ 3 - 4 * d)]
      exact lt_of_lt_of_le hprod (mul_le_mul_of_nonneg_left hunity_lower hRpos.le)
    have hmid := costaRescaledExteriorLimitGradient_segment_bound
      Lg Lh hderivExterior C hbound (R • y.val) (R • y'.val) hseg
    have hdistEndpoints : ‖R • y'.val - R • y.val‖ = R * d := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hRpos]
      have hdEq : dist y'.val y.val = ‖y'.val - y.val‖ := by rw [dist_eq_norm]
      change R * ‖y'.val - y.val‖ = R * dist y'.val y.val
      rw [← hdEq]
    have hmid' : dist
        (costaRescaledExteriorGradientAtRadius Lg y'.val y'.property R hRgt)
        (costaRescaledExteriorGradientAtRadius Lg y.val y.property R hRgt) ≤ C * (R * d) := by
      rw [dist_eq_norm]
      change ‖costaRescaledExteriorGradientAtRadius Lg y'.val y'.property R hRgt -
        costaRescaledExteriorGradientAtRadius Lg y.val y.property R hRgt‖ ≤ C * (R * d)
      rw [← hdistEndpoints]
      simpa [costaRescaledExteriorGradientAtRadius] using hmid
    have hrad1 := costaRescaledExteriorLimitGradient_radial_trace_distance
      Lg Lh hderivExterior C hbound y.val y.property
      (costaRescaledExteriorBoundaryGradientTrace Lg Lh hderivExterior C hC hbound y)
      htrace_y R hRgt
    have hrad2 := costaRescaledExteriorLimitGradient_radial_trace_distance
      Lg Lh hderivExterior C hbound y'.val y'.property
      (costaRescaledExteriorBoundaryGradientTrace Lg Lh hderivExterior C hC hbound y')
      htrace_y' R hRgt
    have hrad2' : dist
        (costaRescaledExteriorBoundaryGradientTrace Lg Lh hderivExterior C hC hbound y')
        (costaRescaledExteriorGradientAtRadius Lg y'.val y'.property R hRgt) ≤
        C * (R - 1) := by simpa [dist_comm] using hrad2
    have htri : dist
        (costaRescaledExteriorBoundaryGradientTrace Lg Lh hderivExterior C hC hbound y')
        (costaRescaledExteriorBoundaryGradientTrace Lg Lh hderivExterior C hC hbound y) ≤
        C * (R - 1) + C * (R * d) + C * (R - 1) := by
      calc
        _ ≤ dist
              (costaRescaledExteriorBoundaryGradientTrace Lg Lh hderivExterior C hC hbound y')
              (costaRescaledExteriorGradientAtRadius Lg y'.val y'.property R hRgt) +
            dist (costaRescaledExteriorGradientAtRadius Lg y'.val y'.property R hRgt)
              (costaRescaledExteriorBoundaryGradientTrace Lg Lh hderivExterior C hC hbound y) :=
          dist_triangle _ _ _
        _ ≤ dist
              (costaRescaledExteriorBoundaryGradientTrace Lg Lh hderivExterior C hC hbound y')
                (costaRescaledExteriorGradientAtRadius Lg y'.val y'.property R hRgt) +
            (dist (costaRescaledExteriorGradientAtRadius Lg y'.val y'.property R hRgt)
                (costaRescaledExteriorGradientAtRadius Lg y.val y.property R hRgt) +
             dist (costaRescaledExteriorGradientAtRadius Lg y.val y.property R hRgt)
                (costaRescaledExteriorBoundaryGradientTrace Lg Lh hderivExterior C hC hbound y)) := by
          exact add_le_add le_rfl (dist_triangle _ _ _)
        _ ≤ C * (R - 1) + (C * (R * d) + C * (R - 1)) := by
          exact add_le_add hrad2' (add_le_add hmid' hrad1)
        _ = C * (R - 1) + C * (R * d) + C * (R - 1) := by ring
    have htri' : dist
        (costaRescaledExteriorBoundaryGradientTrace Lg Lh hderivExterior C hC hbound y')
        (costaRescaledExteriorBoundaryGradientTrace Lg Lh hderivExterior C hC hbound y) ≤
        10 * C * d := by
      calc
        _ ≤ C * (R - 1) + C * (R * d) + C * (R - 1) := htri
        _ = C * (9 * d + 4 * d ^ 2) := by dsimp [R]; ring
        _ ≤ C * (10 * d) := by
          apply mul_le_mul_of_nonneg_left _ hC
          have hd_le_quarter : d ≤ 1 / 4 := by linarith [hd_small]
          have hprod := mul_nonneg hd_nonneg (by linarith : 0 ≤ 1 / 4 - d)
          nlinarith [hprod]
        _ = 10 * C * d := by ring
    have hboundε : 10 * C * d < ε := by
      have hdenpos : 0 < 20 * C + 1 := by nlinarith [hC]
      have hmul := (lt_div_iff₀ hdenpos).mp hd_eps
      have hcoef : 0 ≤ 10 * C + 1 := by nlinarith [hC]
      have hprod : 0 ≤ d * (10 * C + 1) := mul_nonneg hd_nonneg hcoef
      nlinarith [hmul, hprod]
    exact lt_of_le_of_lt htri' hboundε

end SteklovLean.Costa
