module

public import SteklovLean.Costa.SaddleRescaledBoundaryConformalParam

@[expose] public section

set_option maxHeartbeats 3000000

/-! Quantitative control of the third angular derivative of the actual
radial graph-sphere root. -/

noncomputable section
namespace SteklovLean.Costa

open Filter Set
open scoped Topology ContDiff InnerProductSpace

lemma mul_sq_lt_one_of_lt_inv_succ {K ε : ℝ} (hK : 0 < K)
    (hε : 0 < ε) (hsmall : ε < 1 / (K + 1)) : K * ε ^ 2 < 1 := by
  have hb : 0 < 1 / (K + 1) := by positivity
  have hsq : ε ^ 2 < (1 / (K + 1)) ^ 2 := by
    nlinarith [sq_nonneg (1 / (K + 1) - ε)]
  have hKle : K ≤ (K + 1) ^ 2 := by nlinarith [sq_nonneg K]
  calc
    K * ε ^ 2 < K * (1 / (K + 1)) ^ 2 := mul_lt_mul_of_pos_left hsq hK
    _ ≤ (K + 1) ^ 2 * (1 / (K + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_right hKle (sq_nonneg _)
    _ = 1 := by field_simp

/-- The radial derivative of the level function is the coefficient isolated
by the third-order radial equation. -/
lemma saddleRescaledSphereLevel_fderiv_radial_decomposition
    (ε r : ℝ) (y : ℂ)
    (hlevel : ContDiffAt ℝ 3 (saddleRescaledSphereLevel ε) (r • y))
    (hy : ‖y‖ = 1) :
    fderiv ℝ (saddleRescaledSphereLevel ε) (r • y) y =
      2 * r + fderiv ℝ (saddleRescaledSphereDefect ε) (r • y) y := by
  let x : ℂ := r • y
  have hnormC3 : ContDiffAt ℝ 3 (fun z : ℂ ↦ ‖z‖ ^ 2) x :=
    (show ContDiffAt ℝ ∞ (fun z : ℂ ↦ ‖z‖ ^ 2) x from
      (contDiff_norm_sq ℝ).contDiffAt).of_le (by norm_num)
  have hdefectC3 : ContDiffAt ℝ 3 (saddleRescaledSphereDefect ε) x := by
    have hsub := hlevel.sub hnormC3
    have hfun : (saddleRescaledSphereLevel ε -
        (fun z : ℂ ↦ ‖z‖ ^ 2)) = saddleRescaledSphereDefect ε := by
      funext z
      simp [saddleRescaledSphereLevel]
    rw [← hfun]
    change ContDiffAt ℝ 3
      (fun z : ℂ ↦ saddleRescaledSphereLevel ε z - ‖z‖ ^ 2) x
    exact hsub
  have hnormDiff : DifferentiableAt ℝ (fun z : ℂ ↦ ‖z‖ ^ 2) x :=
    (hasStrictFDerivAt_norm_sq x).differentiableAt
  have hdefectDiff : DifferentiableAt ℝ (saddleRescaledSphereDefect ε) x :=
    hdefectC3.differentiableAt (by norm_num)
  have hlevelDeriv : fderiv ℝ (saddleRescaledSphereLevel ε) x =
      fderiv ℝ (fun z : ℂ ↦ ‖z‖ ^ 2) x +
        fderiv ℝ (saddleRescaledSphereDefect ε) x := by
    change fderiv ℝ (fun z : ℂ ↦ ‖z‖ ^ 2 +
      saddleRescaledSphereDefect ε z) x = _
    exact fderiv_add hnormDiff hdefectDiff
  have hlevelApply := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L y) hlevelDeriv
  have hcircle : fderiv ℝ (fun z : ℂ ↦ ‖z‖ ^ 2) x y = 2 * r := by
    rw [fderiv_norm_sq_apply]
    simp only [smul_apply, innerSL_apply_apply]
    rw [show x = r • y by rfl, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hy]
    ring
  simpa only [x, add_apply, hcircle] using hlevelApply

set_option maxHeartbeats 2000000 in
/-- A pointwise estimate obtained from the exact isolated equation. The
constants bound the actual first, second, and third differentials of the
graph defect; the radial second-order bounds and quantitative transversality
are explicit hypotheses. -/
lemma saddleRescaledSphereLevel_third_radial_derivative_bound_of_jets
    (ε Kradial Ksecond K1 K2 K3 : ℝ) (radius : ℝ → ℝ) (y : ℂ) (t : ℝ)
    (hε : 0 < ε) (hεle : ε ≤ 1)
    (hKradial : 0 < Kradial) (hKsecond : 0 < Ksecond)
    (hK1 : 0 < K1) (hK2 : 0 < K2) (hK3 : 0 < K3)
    (hy : ‖y‖ = 1)
    (hradius3 : ContDiffAt ℝ 3 radius t)
    (hrange : radius t ∈ Ioo (1 / 2) (3 / 2))
    (hfirst : |deriv radius t| ≤ Kradial * ε ^ 2)
    (hsecond : |deriv (deriv radius) t| ≤ Ksecond * ε ^ 2)
    (hfirstSmall : |deriv radius t| ≤ 1)
    (hsecondSmall : |deriv (deriv radius) t| ≤ 1)
    (hlevel : ContDiffAt ℝ 3 (saddleRescaledSphereLevel ε)
      (radius t • saddleUnitCircleDirection y t))
    (hconstant : (saddleRescaledSphereLevel ε ∘
      (fun s : ℝ ↦ radius s • saddleUnitCircleDirection y s)) =ᶠ[𝓝 t]
        fun _ ↦ 1)
    (hD1 : ‖fderiv ℝ (saddleRescaledSphereDefect ε)
      (radius t • saddleUnitCircleDirection y t)‖ ≤ K1 * ε ^ 2)
    (hD2 : ‖iteratedFDeriv ℝ 2 (saddleRescaledSphereDefect ε)
      (radius t • saddleUnitCircleDirection y t)‖ ≤ K2 * ε ^ 2)
    (hD3 : ‖iteratedFDeriv ℝ 3 (saddleRescaledSphereDefect ε)
      (radius t • saddleUnitCircleDirection y t)‖ ≤ K3 * ε ^ 2)
    (htrans : 1 / 2 ≤ 2 * radius t +
      fderiv ℝ (saddleRescaledSphereDefect ε)
        (radius t • saddleUnitCircleDirection y t)
        (saddleUnitCircleDirection y t)) :
    |iteratedDeriv 3 radius t| ≤
      2 * (27 * K3 + 45 * K2 + 8 * K1 + 6 * Kradial * Ksecond) * ε ^ 2 := by
  let γ : ℝ → ℂ := saddleUnitCircleDirection y
  let curve : ℝ → ℂ := fun s ↦ radius s • γ s
  have hγnorm (s : ℝ) : ‖γ s‖ = 1 := by
    simpa [γ] using saddleUnitCircleDirection_norm hy s
  have hγderivNorm (s : ℝ) : ‖deriv γ s‖ = 1 := by
    simpa [γ] using saddleUnitCircleDirection_fderiv_one_norm hy s
  have hγ2 (s : ℝ) : iteratedDeriv 2 γ s = -γ s := by
    simpa only [γ, iteratedDeriv_succ', iteratedDeriv_zero] using
      saddleUnitCircleDirection_second_derivative y s
  have hγ2Fun : (fun s : ℝ ↦ iteratedDeriv 2 γ s) = fun s ↦ -γ s := by
    funext s
    exact hγ2 s
  have hγ3 (s : ℝ) : iteratedDeriv 3 γ s = -deriv γ s := by
    change iteratedDeriv (2 + 1) γ s = _
    rw [iteratedDeriv_succ]
    change deriv (fun u : ℝ ↦ iteratedDeriv 2 γ u) s = _
    rw [hγ2Fun]
    simp
  have hγ2Norm (s : ℝ) : ‖iteratedDeriv 2 γ s‖ = 1 := by
    rw [hγ2, norm_neg]
    exact hγnorm s
  have hγ3Norm (s : ℝ) : ‖iteratedDeriv 3 γ s‖ = 1 := by
    rw [hγ3, norm_neg]
    exact hγderivNorm s
  have hrpos : 0 < radius t := lt_trans (by norm_num) hrange.1
  have hγsmooth : ContDiffAt ℝ 3 γ t := by
    change ContDiffAt ℝ 3
      (fun s : ℝ ↦ Real.cos s • y + Real.sin s • ((Complex.I : ℂ) • y)) t
    fun_prop
  have hcurve : ContDiffAt ℝ 3 curve t := by
    change ContDiffAt ℝ 3 (fun s : ℝ ↦ radius s • γ s) t
    exact hradius3.smul hγsmooth
  have hradiusDiff : DifferentiableAt ℝ radius t :=
    hradius3.differentiableAt (by norm_num)
  have hγDiff : DifferentiableAt ℝ γ t :=
    hγsmooth.differentiableAt (by norm_num)
  have hcurveFirst : deriv curve t =
      deriv radius t • γ t + radius t • deriv γ t := by
    rw [deriv_fun_smul hradiusDiff hγDiff]
    abel
  have hcurveSecond : iteratedDeriv 2 curve t =
      deriv (deriv radius) t • γ t +
        2 • (deriv radius t • deriv γ t) +
        radius t • iteratedDeriv 2 γ t := by
    simpa only [iteratedDeriv_succ', iteratedDeriv_zero] using
      iteratedDeriv_two_smul_curve_explicit radius γ t
        (hradius3.of_le (by norm_num)) (hγsmooth.of_le (by norm_num))
  have hcurveFirstNorm : ‖deriv curve t‖ ≤ 3 := by
    rw [hcurveFirst]
    calc
      ‖deriv radius t • γ t + radius t • deriv γ t‖ ≤
          ‖deriv radius t • γ t‖ + ‖radius t • deriv γ t‖ := norm_add_le _ _
      _ = |deriv radius t| + radius t := by
        simp [Real.norm_eq_abs, abs_of_pos hrpos,
          hγnorm t, hγderivNorm t]
      _ ≤ 1 + 3 / 2 := by linarith [hfirstSmall, hrange.2]
      _ ≤ 3 := by norm_num
  have hcurveSecondNorm : ‖iteratedDeriv 2 curve t‖ ≤ 5 := by
    rw [hcurveSecond]
    calc
      ‖deriv (deriv radius) t • γ t +
          2 • (deriv radius t • deriv γ t) +
          radius t • iteratedDeriv 2 γ t‖ ≤
          (‖deriv (deriv radius) t • γ t‖ +
            ‖2 • (deriv radius t • deriv γ t)‖) +
              ‖radius t • iteratedDeriv 2 γ t‖ := by
        calc
          _ ≤ ‖deriv (deriv radius) t • γ t +
              2 • (deriv radius t • deriv γ t)‖ +
                ‖radius t • iteratedDeriv 2 γ t‖ := norm_add_le _ _
          _ ≤ _ := add_le_add_left (norm_add_le _ _) _
      _ = |deriv (deriv radius) t| +
          2 * |deriv radius t| + radius t := by
        simp [Real.norm_eq_abs, abs_of_pos hrpos,
          hγnorm t, hγderivNorm t, hγ2Norm t]
      _ ≤ 1 + 2 * 1 + 3 / 2 := by
        nlinarith [hsecondSmall, hfirstSmall, hrange.2]
      _ ≤ 5 := by norm_num
  have hcorrectionNorm :
      ‖3 • (deriv (deriv radius) t • deriv γ t) +
          3 • (deriv radius t • iteratedDeriv 2 γ t) +
          radius t • iteratedDeriv 3 γ t‖ ≤ 8 := by
    calc
      _ ≤ (‖3 • (deriv (deriv radius) t • deriv γ t)‖ +
            ‖3 • (deriv radius t • iteratedDeriv 2 γ t)‖) +
              ‖radius t • iteratedDeriv 3 γ t‖ := by
        calc
          _ ≤ ‖3 • (deriv (deriv radius) t • deriv γ t) +
              3 • (deriv radius t • iteratedDeriv 2 γ t)‖ +
                ‖radius t • iteratedDeriv 3 γ t‖ := norm_add_le _ _
          _ ≤ _ := add_le_add_left (norm_add_le _ _) _
      _ = 3 * |deriv (deriv radius) t| +
          3 * |deriv radius t| + radius t := by
        simp [Real.norm_eq_abs, abs_of_pos hrpos,
          hγderivNorm t, hγ2Norm t, hγ3Norm t]
      _ ≤ 3 * 1 + 3 * 1 + 3 / 2 := by
        nlinarith [hsecondSmall, hfirstSmall, hrange.2]
      _ ≤ 8 := by norm_num
  have hD1' : ‖fderiv ℝ (saddleRescaledSphereDefect ε)
      (curve t)‖ ≤ K1 * ε ^ 2 := by simpa [curve, γ] using hD1
  have hD2' : ‖iteratedFDeriv ℝ 2 (saddleRescaledSphereDefect ε)
      (curve t)‖ ≤ K2 * ε ^ 2 := by simpa [curve, γ] using hD2
  have hD3' : ‖iteratedFDeriv ℝ 3 (saddleRescaledSphereDefect ε)
      (curve t)‖ ≤ K3 * ε ^ 2 := by simpa [curve, γ] using hD3
  have hunit : ∀ᶠ s in 𝓝 t, ‖γ s‖ = 1 :=
    Filter.Eventually.of_forall hγnorm
  have hconstantCurve : (saddleRescaledSphereLevel ε ∘ curve) =ᶠ[𝓝 t]
      fun _ ↦ 1 := by
    simpa [curve, γ] using hconstant
  have hradialEq := saddleRescaledSphereLevel_third_derivative_radial_equation_isolated
    ε radius γ t hradius3 hγsmooth hunit hlevel hconstantCurve
  let A3 : ℝ := iteratedFDeriv ℝ 3 (saddleRescaledSphereDefect ε)
    (curve t) (fun _ : Fin 3 ↦ deriv curve t)
  let A21 : ℝ := iteratedFDeriv ℝ 2 (saddleRescaledSphereDefect ε)
    (curve t) ![iteratedDeriv 2 curve t, deriv curve t]
  let A12 : ℝ := iteratedFDeriv ℝ 2 (saddleRescaledSphereDefect ε)
    (curve t) ![deriv curve t, iteratedDeriv 2 curve t]
  let Acorrection : ℝ := fderiv ℝ (saddleRescaledSphereDefect ε)
    (curve t) (3 • (deriv (deriv radius) t • deriv γ t) +
      3 • (deriv radius t • iteratedDeriv 2 γ t) +
      radius t • iteratedDeriv 3 γ t)
  have hiter2radius : iteratedDeriv 2 radius t = deriv (deriv radius) t := by
    simp only [iteratedDeriv_succ', iteratedDeriv_zero]
  let R : ℝ := A3 + A21 + 2 * A12 + Acorrection +
    6 * deriv radius t * deriv (deriv radius) t
  have harray3 : (fun _ : Fin 3 ↦ deriv curve t) =
      ![deriv curve t, deriv curve t, deriv curve t] := by
    funext i
    fin_cases i <;> simp
  have hA3 : |A3| ≤ K3 * ε ^ 2 * 27 := by
    dsimp [A3]
    rw [harray3, ← Real.norm_eq_abs]
    calc
      ‖iteratedFDeriv ℝ 3 (saddleRescaledSphereDefect ε) (curve t)
          ![deriv curve t, deriv curve t, deriv curve t]‖ ≤
        ‖iteratedFDeriv ℝ 3 (saddleRescaledSphereDefect ε) (curve t)‖ *
          ∏ i : Fin 3, ‖(![deriv curve t, deriv curve t, deriv curve t] :
            Fin 3 → ℂ) i‖ :=
          (iteratedFDeriv ℝ 3 (saddleRescaledSphereDefect ε) (curve t)).le_opNorm _
      _ ≤ K3 * ε ^ 2 * 27 := by
        have hproduct :
            ‖deriv curve t‖ * ‖deriv curve t‖ * ‖deriv curve t‖ ≤ 27 := by
          have hpair : ‖deriv curve t‖ * ‖deriv curve t‖ ≤ 9 := by
            calc
              _ = ‖deriv curve t‖ ^ 2 := by ring
              _ ≤ 3 ^ 2 :=
                (sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 hcurveFirstNorm
              _ = 9 := by norm_num
          calc
            _ ≤ 9 * ‖deriv curve t‖ :=
              mul_le_mul_of_nonneg_right hpair (norm_nonneg _)
            _ ≤ 9 * 3 := mul_le_mul_of_nonneg_left hcurveFirstNorm (by norm_num)
            _ = 27 := by norm_num
        have hKnonneg : 0 ≤ K3 * ε ^ 2 := by positivity
        rw [Fin.prod_univ_three]
        calc
          _ ≤ K3 * ε ^ 2 *
              (‖deriv curve t‖ * ‖deriv curve t‖ * ‖deriv curve t‖) :=
            mul_le_mul_of_nonneg_right hD3' (by positivity)
          _ ≤ K3 * ε ^ 2 * 27 :=
            mul_le_mul_of_nonneg_left hproduct hKnonneg
  have hA21 : |A21| ≤ K2 * ε ^ 2 * 15 := by
    dsimp [A21]
    rw [← Real.norm_eq_abs]
    calc
      ‖iteratedFDeriv ℝ 2 (saddleRescaledSphereDefect ε) (curve t)
          ![iteratedDeriv 2 curve t, deriv curve t]‖ ≤
        ‖iteratedFDeriv ℝ 2 (saddleRescaledSphereDefect ε) (curve t)‖ *
          ∏ i : Fin 2, ‖(![iteratedDeriv 2 curve t, deriv curve t] :
            Fin 2 → ℂ) i‖ :=
          (iteratedFDeriv ℝ 2 (saddleRescaledSphereDefect ε) (curve t)).le_opNorm _
      _ ≤ K2 * ε ^ 2 * 15 := by
        have hproduct : ‖iteratedDeriv 2 curve t‖ * ‖deriv curve t‖ ≤ 15 := by
          calc
            _ ≤ 5 * 3 :=
              mul_le_mul hcurveSecondNorm hcurveFirstNorm (norm_nonneg _) (by norm_num)
            _ = 15 := by norm_num
        have hKnonneg : 0 ≤ K2 * ε ^ 2 := by positivity
        rw [Fin.prod_univ_two]
        calc
          _ ≤ K2 * ε ^ 2 * (‖iteratedDeriv 2 curve t‖ * ‖deriv curve t‖) :=
            mul_le_mul_of_nonneg_right hD2' (by positivity)
          _ ≤ K2 * ε ^ 2 * 15 :=
            mul_le_mul_of_nonneg_left hproduct hKnonneg
  have hA12 : |A12| ≤ K2 * ε ^ 2 * 15 := by
    dsimp [A12]
    rw [← Real.norm_eq_abs]
    calc
      ‖iteratedFDeriv ℝ 2 (saddleRescaledSphereDefect ε) (curve t)
          ![deriv curve t, iteratedDeriv 2 curve t]‖ ≤
        ‖iteratedFDeriv ℝ 2 (saddleRescaledSphereDefect ε) (curve t)‖ *
          ∏ i : Fin 2, ‖(![deriv curve t, iteratedDeriv 2 curve t] :
            Fin 2 → ℂ) i‖ :=
          (iteratedFDeriv ℝ 2 (saddleRescaledSphereDefect ε) (curve t)).le_opNorm _
      _ ≤ K2 * ε ^ 2 * 15 := by
        have hproduct : ‖deriv curve t‖ * ‖iteratedDeriv 2 curve t‖ ≤ 15 := by
          calc
            _ ≤ 3 * 5 :=
              mul_le_mul hcurveFirstNorm hcurveSecondNorm (norm_nonneg _) (by norm_num)
            _ = 15 := by norm_num
        have hKnonneg : 0 ≤ K2 * ε ^ 2 := by positivity
        rw [Fin.prod_univ_two]
        calc
          _ ≤ K2 * ε ^ 2 * (‖deriv curve t‖ * ‖iteratedDeriv 2 curve t‖) :=
            mul_le_mul_of_nonneg_right hD2' (by positivity)
          _ ≤ K2 * ε ^ 2 * 15 :=
            mul_le_mul_of_nonneg_left hproduct hKnonneg
  have hAcorrection : |Acorrection| ≤ K1 * ε ^ 2 * 8 := by
    dsimp [Acorrection]
    rw [← Real.norm_eq_abs]
    calc
      ‖fderiv ℝ (saddleRescaledSphereDefect ε) (curve t)
          (3 • (deriv (deriv radius) t • deriv γ t) +
            3 • (deriv radius t • iteratedDeriv 2 γ t) +
            radius t • iteratedDeriv 3 γ t)‖ ≤
        ‖fderiv ℝ (saddleRescaledSphereDefect ε) (curve t)‖ *
          ‖3 • (deriv (deriv radius) t • deriv γ t) +
            3 • (deriv radius t • iteratedDeriv 2 γ t) +
            radius t • iteratedDeriv 3 γ t‖ :=
          (fderiv ℝ (saddleRescaledSphereDefect ε) (curve t)).le_opNorm _
      _ ≤ K1 * ε ^ 2 * 8 := by
        have hKnonneg : 0 ≤ K1 * ε ^ 2 := by positivity
        exact mul_le_mul hD1' hcorrectionNorm (norm_nonneg _) hKnonneg
  have hR : |R| ≤
      (27 * K3 + 45 * K2 + 8 * K1 +
        6 * Kradial * Ksecond) * ε ^ 2 := by
    dsimp [R]
    have htwoAbs : |2 * A12| = 2 * |A12| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsixAbs :
        |6 * deriv radius t * deriv (deriv radius) t| =
          6 * |deriv radius t| * |deriv (deriv radius) t| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hfirstSum : |A3 + A21 + 2 * A12 + Acorrection| ≤
        |A3| + |A21| + 2 * |A12| + |Acorrection| := by
      calc
        _ ≤ |A3 + A21 + 2 * A12| + |Acorrection| := abs_add_le _ _
        _ ≤ |A3 + A21| + |2 * A12| + |Acorrection| := by
          nlinarith [abs_add_le (A3 + A21) (2 * A12)]
        _ = |A3 + A21| + 2 * |A12| + |Acorrection| := by rw [htwoAbs]
        _ ≤ |A3| + |A21| + 2 * |A12| + |Acorrection| := by
          nlinarith [abs_add_le A3 A21]
    have hsum : |A3 + A21 + 2 * A12 + Acorrection +
        6 * deriv radius t * deriv (deriv radius) t| ≤
        |A3| + |A21| + 2 * |A12| + |Acorrection| +
          6 * |deriv radius t| * |deriv (deriv radius) t| := by
      calc
        _ ≤ |A3 + A21 + 2 * A12 + Acorrection| +
            |6 * deriv radius t * deriv (deriv radius) t| := abs_add_le _ _
        _ = |A3 + A21 + 2 * A12 + Acorrection| +
            6 * |deriv radius t| * |deriv (deriv radius) t| := by rw [hsixAbs]
        _ ≤ _ := by nlinarith [hfirstSum]
    have hprod : |deriv radius t| * |deriv (deriv radius) t| ≤
        Kradial * Ksecond * ε ^ 4 := by
      calc
        _ ≤ (Kradial * ε ^ 2) * (Ksecond * ε ^ 2) :=
          mul_le_mul hfirst hsecond (abs_nonneg _) (by positivity)
        _ = Kradial * Ksecond * ε ^ 4 := by ring
    calc
      _ ≤ |A3| + |A21| + 2 * |A12| + |Acorrection| +
          6 * |deriv radius t| * |deriv (deriv radius) t| := hsum
      _ ≤ K3 * ε ^ 2 * 27 + K2 * ε ^ 2 * 15 +
          2 * (K2 * ε ^ 2 * 15) + K1 * ε ^ 2 * 8 +
          6 * (Kradial * Ksecond * ε ^ 4) := by
        nlinarith [hA3, hA21, hA12, hAcorrection, hprod]
      _ ≤ (27 * K3 + 45 * K2 + 8 * K1 +
          6 * Kradial * Ksecond) * ε ^ 2 := by
        have hepssq : ε ^ 2 ≤ 1 := by nlinarith [hεle]
        have hepsfour : ε ^ 4 ≤ ε ^ 2 := by
          calc
            ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
            _ ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left hepssq (sq_nonneg ε)
            _ = ε ^ 2 := by ring
        have hcoef : 0 ≤ 6 * Kradial * Ksecond := by positivity
        calc
          _ = (27 * K3 + 45 * K2 + 8 * K1) * ε ^ 2 +
                6 * Kradial * Ksecond * ε ^ 4 := by ring
          _ ≤ (27 * K3 + 45 * K2 + 8 * K1) * ε ^ 2 +
                6 * Kradial * Ksecond * ε ^ 2 := by
            nlinarith [mul_le_mul_of_nonneg_left hepsfour hcoef]
          _ = _ := by ring
  have hradialEquation := saddleRescaledSphereLevel_third_derivative_radial_equation_isolated
    ε radius γ t hradius3 hγsmooth
    (Filter.Eventually.of_forall hγnorm) hlevel hconstant
  simp only [γ] at hradialEquation
  rw [hiter2radius] at hradialEquation
  have hEq : (2 * radius t +
      fderiv ℝ (saddleRescaledSphereDefect ε)
        (radius t • saddleUnitCircleDirection y t)
        (saddleUnitCircleDirection y t)) * iteratedDeriv 3 radius t = -R := by
    dsimp [R, A3, A21, A12, Acorrection, curve, γ]
    linear_combination hradialEquation
  have hcoeffPos : 0 < 2 * radius t +
      fderiv ℝ (saddleRescaledSphereDefect ε)
        (radius t • saddleUnitCircleDirection y t)
        (saddleUnitCircleDirection y t) := by
    linarith [htrans]
  have hmulAbs :
      (2 * radius t +
          fderiv ℝ (saddleRescaledSphereDefect ε)
            (radius t • saddleUnitCircleDirection y t)
            (saddleUnitCircleDirection y t)) *
        |iteratedDeriv 3 radius t| = |R| := by
    calc
      _ = |(2 * radius t +
            fderiv ℝ (saddleRescaledSphereDefect ε)
              (radius t • saddleUnitCircleDirection y t)
              (saddleUnitCircleDirection y t)) * iteratedDeriv 3 radius t| := by
        rw [abs_mul, abs_of_pos hcoeffPos]
      _ = |-R| := by rw [hEq]
      _ = |R| := abs_neg R
  have hcoeffMul := mul_le_mul_of_nonneg_right htrans
    (abs_nonneg (iteratedDeriv 3 radius t))
  rw [hmulAbs] at hcoeffMul
  have hhalf : |iteratedDeriv 3 radius t| ≤ 2 * |R| := by nlinarith
  calc
    |iteratedDeriv 3 radius t| ≤ 2 * |R| := hhalf
    _ ≤ 2 * (27 * K3 + 45 * K2 + 8 * K1 +
        6 * Kradial * Ksecond) * ε ^ 2 := by nlinarith [hR]

/-- The globally selected actual radial root has a uniform third angular
derivative of order `epsilon^2`. This combines its exact graph-sphere equation,
the C2 root estimates, uniform defect derivative bounds, and quantitative
radial transversality. -/
theorem saddleRescaledSphereLevel_global_radial_parameter_third_derivative_estimates :
    ∃ Kvalue > 0, ∃ Kradial > 0, ∃ Ksecond > 0, ∃ Kthird > 0, ∃ ε₀ > 0,
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          ∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                  saddleGraphHeight
                    (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
              |radius t - 1| ≤ Kvalue * ε ^ 2 ∧
              |deriv radius t| ≤ Kradial * ε ^ 2 ∧
              |deriv (deriv radius) t| ≤ Ksecond * ε ^ 2 ∧
              |iteratedDeriv 3 radius t| ≤ Kthird * ε ^ 2 := by
  obtain ⟨Kvalue, hKvalue, Kradial, hKradial, Ksecond, hKsecond,
      εC2, hεC2, hC2⟩ :=
    saddleRescaledSphereLevel_global_radial_parameter_second_derivative_estimates
  obtain ⟨K1, hK1, εD1, hεD1, hD1⟩ :=
    saddleRescaledSphereDefect_C1_uniform_bound 2 (by norm_num)
  obtain ⟨K2, hK2, εD2, hεD2, hD2⟩ :=
    saddleRescaledSphereDefect_iteratedFDeriv_uniform_bound 2 2 (by norm_num)
  obtain ⟨K3, hK3, εD3, hεD3, hD3⟩ :=
    saddleRescaledSphereDefect_iteratedFDeriv_uniform_bound 3 2 (by norm_num)
  obtain ⟨εtrans, hεtrans, htrans⟩ :=
    saddleRescaledSphereLevel_radial_derivative_lower_bound
  have hGraphNear : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ),
      AnalyticAt ℝ saddleGraphHeight q :=
    analyticAt_saddleGraphHeight.eventually_analyticAt
  obtain ⟨δ, hδ, hGraphBall⟩ := Metric.eventually_nhds_iff_ball.mp hGraphNear
  let εKradial := 1 / (Kradial + 1)
  let εKsecond := 1 / (Ksecond + 1)
  let Kthird := 2 * (27 * K3 + 45 * K2 + 8 * K1 +
    6 * Kradial * Ksecond)
  let ε₀ := min εC2
    (min εtrans
      (min εD1
        (min εD2
          (min εD3
            (min (δ / 2)
              (min 1 (min εKradial εKsecond)))))))
  have hKthird : 0 < Kthird := by dsimp [Kthird]; positivity
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀, εKradial, εKsecond]
    positivity
  refine ⟨Kvalue, hKvalue, Kradial, hKradial, Ksecond, hKsecond,
    Kthird, hKthird, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hrest0 : ε < min εtrans
      (min εD1 (min εD2 (min εD3
        (min (δ / 2) (min 1 (min εKradial εKsecond)))))) :=
    lt_of_lt_of_le hεsmall (min_le_right _ _)
  have hεtrans' : ε < εtrans := lt_of_lt_of_le hrest0 (min_le_left _ _)
  have hrest1 : ε < min εD1
      (min εD2 (min εD3 (min (δ / 2) (min 1 (min εKradial εKsecond))))) :=
    lt_of_lt_of_le hrest0 (min_le_right _ _)
  have hεD1' : ε < εD1 := lt_of_lt_of_le hrest1 (min_le_left _ _)
  have hrest2 : ε < min εD2
      (min εD3 (min (δ / 2) (min 1 (min εKradial εKsecond)))) :=
    lt_of_lt_of_le hrest1 (min_le_right _ _)
  have hεD2' : ε < εD2 := lt_of_lt_of_le hrest2 (min_le_left _ _)
  have hrest3 : ε < min εD3 (min (δ / 2) (min 1 (min εKradial εKsecond))) :=
    lt_of_lt_of_le hrest2 (min_le_right _ _)
  have hεD3' : ε < εD3 := lt_of_lt_of_le hrest3 (min_le_left _ _)
  have hrest4 : ε < min (δ / 2) (min 1 (min εKradial εKsecond)) :=
    lt_of_lt_of_le hrest3 (min_le_right _ _)
  have hεδ : ε < δ / 2 := lt_of_lt_of_le hrest4 (min_le_left _ _)
  have hrest5 : ε < min 1 (min εKradial εKsecond) :=
    lt_of_lt_of_le hrest4 (min_le_right _ _)
  have hεone : ε < 1 := lt_of_lt_of_le hrest5 (min_le_left _ _)
  have hrest6 : ε < min εKradial εKsecond :=
    lt_of_lt_of_le hrest5 (min_le_right _ _)
  have hεKradial : ε < εKradial := lt_of_lt_of_le hrest6 (min_le_left _ _)
  have hεKsecond : ε < εKsecond := lt_of_lt_of_le hrest6 (min_le_right _ _)
  have hεC2' : ε < εC2 := lt_of_lt_of_le hεsmall (min_le_left _ _)
  obtain ⟨radius, hradius, hperiod, hroot⟩ := hC2 ε hε hεC2' y hy
  refine ⟨radius, hradius, hperiod, ?_⟩
  intro t
  rcases hroot t with ⟨hrange, htarget, hsphere, hvalue, hfirst, hsecond⟩
  have hradius3 : ContDiffAt ℝ 3 radius t :=
    (contDiff_iff_contDiffAt.mp hradius t).of_le (by norm_num)
  let γ : ℝ → ℂ := saddleUnitCircleDirection y
  have hγnorm (s : ℝ) : ‖γ s‖ = 1 := by
    simpa [γ] using saddleUnitCircleDirection_norm hy s
  have hrpos : 0 < radius t := lt_trans (by norm_num) hrange.1
  let x : ℂ := radius t • γ t
  have hxnorm : ‖x‖ = radius t := by
    change ‖(radius t : ℝ) • γ t‖ = radius t
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, hγnorm]
    ring
  have hxle2 : ‖x‖ ≤ 2 := by rw [hxnorm]; linarith [hrange.2]
  have hargNorm : ‖ε • x‖ = ε * radius t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε, hxnorm]
  have hargSmall : ‖ε • x‖ < δ := by
    rw [hargNorm]
    calc
      ε * radius t ≤ ε * (3 / 2) := mul_le_mul_of_nonneg_left hrange.2.le hε.le
      _ < δ := by nlinarith [hεδ, hε, hδ]
  have hheightAnalytic : AnalyticAt ℝ saddleGraphHeight (ε • x) :=
    hGraphBall (ε • x)
      (by simpa [Metric.mem_ball, dist_zero_right] using hargSmall)
  have hheightCinf : ContDiffAt ℝ ∞ saddleGraphHeight (ε • x) :=
    hheightAnalytic.contDiffAt
  let A : ℂ →L[ℝ] ℂ := ε • ContinuousLinearMap.id ℝ ℂ
  have hA : ContDiffAt ℝ ∞ A x := A.contDiff.contDiffAt
  have hheightComp :
      ContDiffAt ℝ ∞ (fun z : ℂ ↦ saddleGraphHeight (A z)) x :=
    hheightCinf.comp x hA
  let H : ℂ → ℝ := fun z ↦ ε⁻¹ * saddleGraphHeight (A z)
  have hH : ContDiffAt ℝ ∞ H x := by
    change ContDiffAt ℝ ∞
      (fun z : ℂ ↦ ε⁻¹ * saddleGraphHeight (A z)) x
    exact hheightComp.const_smul (ε⁻¹)
  have hdefectCinf : ContDiffAt ℝ ∞ (saddleRescaledSphereDefect ε) x := by
    have hprod : ContDiffAt ℝ ∞ (fun z : ℂ ↦ H z * H z) x := hH.mul hH
    have hfun : (fun z : ℂ ↦ saddleRescaledSphereDefect ε z) =
        fun z ↦ H z * H z := by
      funext z
      simp [saddleRescaledSphereDefect, H, A, pow_two]
    change ContDiffAt ℝ ∞ (fun z : ℂ ↦ saddleRescaledSphereDefect ε z) x
    rw [hfun]
    exact hprod
  have hlevelInf : ContDiffAt ℝ ∞ (saddleRescaledSphereLevel ε) x := by
    change ContDiffAt ℝ ∞
      (fun z : ℂ ↦ ‖z‖ ^ 2 + saddleRescaledSphereDefect ε z) x
    exact (contDiff_norm_sq ℝ).contDiffAt.add hdefectCinf
  have hlevel3 : ContDiffAt ℝ 3 (saddleRescaledSphereLevel ε)
      (radius t • γ t) := by
    simpa [x] using hlevelInf.of_le (by norm_num)
  have hγsmooth : ContDiffAt ℝ 3 γ t := by
    change ContDiffAt ℝ 3
      (fun s : ℝ ↦ Real.cos s • y + Real.sin s • ((Complex.I : ℂ) • y)) t
    fun_prop
  have hcurve : ContDiffAt ℝ 3 (fun s : ℝ ↦ radius s • γ s) t :=
    hradius3.smul hγsmooth
  have hconstant : (saddleRescaledSphereLevel ε ∘
      (fun s : ℝ ↦ radius s • saddleUnitCircleDirection y s)) =ᶠ[𝓝 t]
        fun _ ↦ 1 := by
    filter_upwards with s
    rcases hroot s with ⟨_, _, hsphere', _, _, _⟩
    exact (saddleGraphSphere_rescaled_level_equation hε
      (radius s • saddleUnitCircleDirection y s)).1 hsphere'
  have hD1' := (hD1 ε x hε hεD1' hxle2).2
  have hD2' := hD2 ε x hε hεD2' hxle2
  have hD3' := hD3 ε x hε hεD3' hxle2
  have htrans' := htrans ε hε hεtrans' (γ t) (hγnorm t) (radius t) hrange
  have hdecomposition := saddleRescaledSphereLevel_fderiv_radial_decomposition
    ε (radius t) (γ t) hlevel3 (hγnorm t)
  have htransDefect : 1 / 2 ≤ 2 * radius t +
      fderiv ℝ (saddleRescaledSphereDefect ε) (radius t • γ t) (γ t) := by
    rw [← hdecomposition]
    exact htrans'
  have hfirstSmall : |deriv radius t| ≤ 1 := by
    have hbound := mul_sq_lt_one_of_lt_inv_succ hKradial hε hεKradial
    exact le_of_lt (lt_of_le_of_lt hfirst hbound)
  have hsecondSmall : |deriv (deriv radius) t| ≤ 1 := by
    have hbound := mul_sq_lt_one_of_lt_inv_succ hKsecond hε hεKsecond
    exact le_of_lt (lt_of_le_of_lt hsecond hbound)
  have hthird := saddleRescaledSphereLevel_third_radial_derivative_bound_of_jets
    ε Kradial Ksecond K1 K2 K3 radius y t hε (le_of_lt hεone)
    hKradial hKsecond hK1 hK2 hK3 hy hradius3 hrange hfirst hsecond
    hfirstSmall hsecondSmall hlevel3 hconstant hD1' hD2' hD3' htransDefect
  exact ⟨hrange, htarget, hsphere, hvalue, hfirst, hsecond, by
    simpa [Kthird] using hthird⟩

end SteklovLean.Costa
