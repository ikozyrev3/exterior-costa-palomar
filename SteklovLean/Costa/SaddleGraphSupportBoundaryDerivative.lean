module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import SteklovLean.Costa.SaddleGraphSphereTangentDefect

@[expose] public section

/-! The actual normalized support error after restricting to the moving
graph-sphere boundary. -/

noncomputable section
namespace SteklovLean.Costa

open Metric
open Set
open scoped ContDiff InnerProductSpace Topology


set_option maxHeartbeats 1200000
/- The radial derivative of the local root is not small, but its uniform
bound is needed when a tangent direction is differentiated along the curved
unit circle rather than as an affine tangent line. -/

set_option maxHeartbeats 3000000 in
/-- The implicit radial graph has a uniformly bounded second derivative in a
tangent direction. The bound follows from the actual level Hessian, the
quadratic tangent derivative of the root, and a uniform positive radial
derivative at every actual crossing. -/
theorem saddleRescaledSphereLevel_radial_parameter_second_derivative_bound :
    ∃ Kψ > 0, ∃ C > 0, ∃ Cangle > 0, ∃ ε₀ > 0,
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 → ∀ r : ℝ, r ∈ Ioo (1 / 2) (3 / 2) →
        ε • (r • y) ∈ saddleHorizontalChart.target →
        ‖ε • (r • y)‖ ^ 2 +
            saddleGraphHeight (ε • (r • y)) ^ 2 = ε ^ 2 →
        ∃ ψ : ℂ → ℝ, ψ y = r ∧ ContDiffAt ℝ ∞ ψ y ∧
          (∀ᶠ v in 𝓝 y, saddleRescaledSphereLevel ε (ψ v • v) = 1) ∧
          (∀ v : ℂ, |fderiv ℝ ψ y v| ≤ 3 * (3 + Kψ) * ‖v‖) ∧
          (∀ w : ℂ, ⟪y, w⟫_ℝ = 0 →
            |fderiv ℝ ψ y w| ≤ 4 * Kψ * ε ^ 2 * ‖w‖) ∧
          (∀ w : ℂ, ⟪y, w⟫_ℝ = 0 →
            |fderiv ℝ (fun z : ℂ ↦ fderiv ℝ ψ z w) y w| ≤ C * ‖w‖ ^ 2 ∧
              (‖w‖ = 1 →
                |fderiv ℝ (fun z : ℂ ↦ fderiv ℝ ψ z w) y w +
                    fderiv ℝ ψ y (-y)| ≤ Cangle * ε ^ 2)) := by
  obtain ⟨Kψ, hKψ, εroot, hεroot, hRoot⟩ :=
    saddleRescaledSphereLevel_smooth_local_radial_parameter
  obtain ⟨Kg, hKg, εg, hεg, hDefect⟩ :=
    saddleRescaledSphereDefect_C1_uniform_bound 2 (by norm_num)
  obtain ⟨Kh, hKh, εh, hεh, hHessian⟩ :=
    saddleRescaledSphereLevel_hessian_quadratic_bound
  let a := 1 / (2 * (Kg + 1))
  let ε₀ := min εroot (min εg (min εh (min a 1)))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀, a]
    exact lt_min hεroot (lt_min hεg (lt_min hεh (lt_min (by positivity) (by norm_num))))
  let S := 3 / 2 + 4 * Kψ
  let C := 2 * ((2 + Kh) * S ^ 2 + 2 * (4 * Kψ) * (3 + Kg))
  let Cangle := 2 * ((3 / 2 : ℝ) * Kg + 32 * Kψ ^ 2 +
    Kh * S ^ 2 + 8 * Kψ * Kg)
  have hC : 0 < C := by dsimp [C, S]; positivity
  have hCangle : 0 < Cangle := by dsimp [Cangle, S]; positivity
  refine ⟨Kψ, hKψ, C, hC, Cangle, hCangle, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy r hr htarget hsphere
  have hεroot' : ε < εroot := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεg' : ε < εg := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεh' : ε < εh := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεa : ε < a := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hεone : ε < 1 := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _))))
  obtain ⟨ψ, hψroot, hψsmooth, hlevelAt, hψlevel, _hψnear,
      hψgeneral, hψbound⟩ :=
    hRoot ε hε hεroot' y hy r hr htarget hsphere
  refine ⟨ψ, hψroot, hψsmooth, hψlevel, hψgeneral, hψbound, ?_⟩
  intro w hw
  let x : ℂ := r • y
  let B : ℂ → ℂ := fun z ↦ ψ z • z
  have hrpos : 0 < r := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hr.1
  have hxnorm : ‖x‖ = r := by
    change ‖r • y‖ = r
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, hy]
    ring
  have hxle2 : ‖x‖ ≤ 2 := by rw [hxnorm]; linarith [hr.2]
  have hεsq : ε ^ 2 ≤ 1 := by nlinarith [sq_nonneg (ε - 1)]
  have haSq : ε ^ 2 < a ^ 2 := by
    dsimp [a] at hεa ⊢
    nlinarith [sq_nonneg (1 / (2 * (Kg + 1)) - ε)]
  have hKgLe : 4 * Kg ≤ (2 * (Kg + 1)) ^ 2 := by
    nlinarith [sq_nonneg Kg]
  have hKgFrac : Kg * a ^ 2 ≤ 1 / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hKgLe (sq_nonneg a)
    have hcancel : (2 * (Kg + 1)) ^ 2 * a ^ 2 = 1 := by
      dsimp [a]
      field_simp
    nlinarith
  have hKgε : Kg * ε ^ 2 < 1 / 4 := by
    calc
      Kg * ε ^ 2 < Kg * a ^ 2 := mul_lt_mul_of_pos_left haSq hKg
      _ ≤ 1 / 4 := hKgFrac
  have hdefect := hDefect ε x hε hεg' hxle2
  have hdefectGrad : ‖fderiv ℝ (saddleRescaledSphereDefect ε) x‖ ≤ Kg * ε ^ 2 := hdefect.2
  have hdefectDir (v : ℂ) :
      |fderiv ℝ (saddleRescaledSphereDefect ε) x v| ≤ Kg * ε ^ 2 * ‖v‖ := by
    calc
      |fderiv ℝ (saddleRescaledSphereDefect ε) x v| =
          ‖fderiv ℝ (saddleRescaledSphereDefect ε) x v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (saddleRescaledSphereDefect ε) x‖ * ‖v‖ :=
        (fderiv ℝ (saddleRescaledSphereDefect ε) x).le_opNorm v
      _ ≤ Kg * ε ^ 2 * ‖v‖ :=
        mul_le_mul_of_nonneg_right hdefectGrad (norm_nonneg v)
  have hnormDiff : DifferentiableAt ℝ (fun z : ℂ ↦ ‖z‖ ^ 2) x :=
    (hasStrictFDerivAt_norm_sq x).differentiableAt
  have hdefectEq : saddleRescaledSphereDefect ε =
      saddleRescaledSphereLevel ε - (fun z : ℂ ↦ ‖z‖ ^ 2) := by
    funext z
    simp [saddleRescaledSphereLevel]
  have hlevelDiff : DifferentiableAt ℝ (saddleRescaledSphereLevel ε) x := by
    have h := hlevelAt.differentiableAt (by norm_num)
    simpa [x, hψroot] using h
  have hdefectDiff : DifferentiableAt ℝ (saddleRescaledSphereDefect ε) x := by
    rw [hdefectEq]
    exact hlevelDiff.sub hnormDiff
  have hlevelDeriv : fderiv ℝ (saddleRescaledSphereLevel ε) x =
      fderiv ℝ (fun z : ℂ ↦ ‖z‖ ^ 2) x +
        fderiv ℝ (saddleRescaledSphereDefect ε) x := by
    change fderiv ℝ (fun z : ℂ ↦ ‖z‖ ^ 2 +
      saddleRescaledSphereDefect ε z) x = _
    exact fderiv_add hnormDiff hdefectDiff
  have hcircle (v : ℂ) :
      fderiv ℝ (fun z : ℂ ↦ ‖z‖ ^ 2) x v = 2 * ⟪x, v⟫_ℝ := by
    rw [fderiv_norm_sq_apply]
    simp only [smul_apply, innerSL_apply_apply]
    ring
  have hlevelFormula (v : ℂ) :
      fderiv ℝ (saddleRescaledSphereLevel ε) x v =
        2 * ⟪x, v⟫_ℝ + fderiv ℝ (saddleRescaledSphereDefect ε) x v := by
    have h := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hlevelDeriv
    simpa only [add_apply, hcircle] using h
  have hdefectRadial :
      |fderiv ℝ (saddleRescaledSphereDefect ε) x y| ≤ Kg * ε ^ 2 := by
    simpa [hy] using hdefectDir y
  have hlevelRadial :
      fderiv ℝ (saddleRescaledSphereLevel ε) x y =
        2 * r + fderiv ℝ (saddleRescaledSphereDefect ε) x y := by
    rw [hlevelFormula, show x = r • y by rfl,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hy]
    ring_nf
  have hradialLower :
      1 / 2 < fderiv ℝ (saddleRescaledSphereLevel ε) x y := by
    rw [hlevelRadial]
    have hdefectLower := (abs_le.mp hdefectRadial).1
    nlinarith [hr.1, hKgε]
  have hψdiff : DifferentiableAt ℝ ψ y := hψsmooth.differentiableAt (by norm_num)
  have hψAt : HasFDerivAt ψ (fderiv ℝ ψ y) y := hψdiff.hasFDerivAt
  have hidAt : HasFDerivAt (fun z : ℂ ↦ z) (ContinuousLinearMap.id ℝ ℂ) y :=
    hasFDerivAt_id y
  have hBAt : HasFDerivAt B
      (ψ y • ContinuousLinearMap.id ℝ ℂ + (fderiv ℝ ψ y).smulRight y) y := by
    change HasFDerivAt (fun z : ℂ ↦ ψ z • z) _ y
    exact hψAt.smul hidAt
  have hBformula (w : ℂ) :
      fderiv ℝ B y w = ψ y • w + fderiv ℝ ψ y w • y := by
    have h := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L w) hBAt.fderiv
    simpa [ContinuousLinearMap.smulRight_apply] using h
  have hψ2 : ContDiffAt ℝ 2 ψ y := hψsmooth.of_le (by norm_num)
  have hB2 : ContDiffAt ℝ 2 B y := by
    change ContDiffAt ℝ 2 (fun z : ℂ ↦ ψ z • z) y
    exact hψ2.smul contDiffAt_id
  have hBy : B y = x := by simp [B, x, hψroot]
  have hψgradCont : ContDiffAt ℝ 1 (fun z : ℂ ↦ fderiv ℝ ψ z) y := by
    simpa using hψ2.fderiv_right (by norm_num)
  have hψgradDiff : DifferentiableAt ℝ (fun z : ℂ ↦ fderiv ℝ ψ z) y :=
    hψgradCont.differentiableAt (by norm_num)
  let A : ℂ → ℝ := fun z ↦ fderiv ℝ ψ z w
  have hAdiff : DifferentiableAt ℝ A y := by
    change DifferentiableAt ℝ (fun z : ℂ ↦ fderiv ℝ ψ z w) y
    exact hψgradDiff.clm_apply (differentiableAt_const w)
  have hψC2Near : ∀ᶠ z : ℂ in 𝓝 y, ContDiffAt ℝ 2 ψ z :=
    hψ2.eventually (by norm_num)
  have hψdiffNear : ∀ᶠ z : ℂ in 𝓝 y, DifferentiableAt ℝ ψ z := by
    filter_upwards [hψC2Near] with z hz
    exact hz.differentiableAt (by norm_num)
  have hBsliceEq :
      (fun z : ℂ ↦ fderiv ℝ B z w) =ᶠ[𝓝 y]
        (fun z ↦ ψ z • w + A z • z) := by
    filter_upwards [hψdiffNear] with z hψz
    have hψAtz := hψz.hasFDerivAt
    have hidAtz : HasFDerivAt (fun t : ℂ ↦ t)
        (ContinuousLinearMap.id ℝ ℂ) z := hasFDerivAt_id z
    have hBAtz : HasFDerivAt B
        (ψ z • ContinuousLinearMap.id ℝ ℂ +
          (fderiv ℝ ψ z).smulRight z) z := by
      change HasFDerivAt (fun t : ℂ ↦ ψ t • t) _ z
      exact hψAtz.smul hidAtz
    have h := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L w) hBAtz.fderiv
    simpa [A, ContinuousLinearMap.smulRight_apply] using h
  have hfirstAt : HasFDerivAt (fun z : ℂ ↦ ψ z • w)
      ((fderiv ℝ ψ y).smulRight w) y := by
    exact hψAt.smul_const w
  have hAAt : HasFDerivAt A (fderiv ℝ A y) y := hAdiff.hasFDerivAt
  have hsecondAt : HasFDerivAt (fun z : ℂ ↦ A z • z)
      (A y • ContinuousLinearMap.id ℝ ℂ +
        (fderiv ℝ A y).smulRight y) y := by
    change HasFDerivAt (fun z : ℂ ↦ A z • z) _ y
    exact hAAt.smul hidAt
  have hsumAt := hfirstAt.add hsecondAt
  have haccFormula :
      fderiv ℝ (fun z : ℂ ↦ fderiv ℝ B z w) y w =
        fderiv ℝ A y w • y +
          (fderiv ℝ ψ y w • w + fderiv ℝ ψ y w • w) := by
    have hEq := (hBsliceEq.fderiv (𝕜 := ℝ)).self_of_nhds
    have hsum := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L w) hsumAt.fderiv
    have hsum' :
        fderiv ℝ (fun z : ℂ ↦ ψ z • w + A z • z) y w =
          fderiv ℝ ψ y w • w +
            (A y • w + fderiv ℝ A y w • y) := by
      change fderiv ℝ ((fun z : ℂ ↦ ψ z • w) +
        (fun z : ℂ ↦ A z • z)) y w = _
      simpa only [add_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, ContinuousLinearMap.id_apply] using hsum
    calc
      _ = fderiv ℝ (fun z : ℂ ↦ ψ z • w + A z • z) y w := by
        exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L w) hEq
      _ = fderiv ℝ A y w • y +
          (fderiv ℝ ψ y w • w + fderiv ℝ ψ y w • w) := by
        calc
          _ = fderiv ℝ ψ y w • w +
              (fderiv ℝ ψ y w • w + fderiv ℝ A y w • y) := by
                simpa [A] using hsum'
          _ = _ := by abel
  have hlevelAtB :
      ContDiffAt ℝ 2 (saddleRescaledSphereLevel ε) (B y) := by
    simpa [B] using hlevelAt
  have hlevelAtX :
      ContDiffAt ℝ 2 (saddleRescaledSphereLevel ε) x := by
    simpa [x, hψroot] using hlevelAt
  have hidentity := fderiv_hessian_eventually_constant_comp
    (f := saddleRescaledSphereLevel ε) (g := B) (x := y) (c := 1) w
    hlevelAtB hB2 hψlevel
  have hUbound : ‖fderiv ℝ B y w‖ ≤ S * ‖w‖ := by
    have hdψabs := hψbound w hw
    have hdψnorm : ‖fderiv ℝ ψ y w‖ ≤ 4 * Kψ * ε ^ 2 * ‖w‖ := by
      rw [Real.norm_eq_abs]
      exact hdψabs
    calc
      ‖fderiv ℝ B y w‖ = ‖ψ y • w + fderiv ℝ ψ y w • y‖ := by rw [hBformula]
      _ ≤ ‖ψ y • w‖ + ‖fderiv ℝ ψ y w • y‖ := norm_add_le _ _
      _ ≤ r * ‖w‖ + 4 * Kψ * ε ^ 2 * ‖w‖ := by
        have hfirst : ‖ψ y • w‖ = r * ‖w‖ := by
          rw [hψroot, norm_smul, Real.norm_eq_abs, abs_of_pos hrpos]
        have hsecond : ‖fderiv ℝ ψ y w • y‖ ≤ 4 * Kψ * ε ^ 2 * ‖w‖ := by
          calc
            ‖fderiv ℝ ψ y w • y‖ = ‖fderiv ℝ ψ y w‖ * ‖y‖ := norm_smul _ _
            _ ≤ (4 * Kψ * ε ^ 2 * ‖w‖) * 1 := by
              have hmul := mul_le_mul_of_nonneg_right hdψnorm (norm_nonneg y)
              simpa [hy] using hmul
            _ = 4 * Kψ * ε ^ 2 * ‖w‖ := by ring
        rw [hfirst]
        exact add_le_add le_rfl hsecond
      _ ≤ S * ‖w‖ := by
        dsimp [S]
        have hrupper := mul_le_mul_of_nonneg_right hr.2.le (norm_nonneg w)
        have hψupper : 4 * Kψ * ε ^ 2 * ‖w‖ ≤ 4 * Kψ * ‖w‖ := by
          calc
            4 * Kψ * ε ^ 2 * ‖w‖ = 4 * Kψ * (ε ^ 2 * ‖w‖) := by ring
            _ ≤ 4 * Kψ * (1 * ‖w‖) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hεsq (norm_nonneg w)) (by positivity)
            _ = 4 * Kψ * ‖w‖ := by ring
        nlinarith
  have hHessianClose := hHessian ε hε hεh' x
    (fderiv ℝ B y w) (fderiv ℝ B y w) hxle2
  have hHessianDiag := hessian_diagonal_eq_iteratedFDeriv_two hlevelAtX
    (fderiv ℝ B y w)
  let Hterm := fderiv ℝ
    (fun z : ℂ ↦ fderiv ℝ (saddleRescaledSphereLevel ε) z
      (fderiv ℝ B y w)) x (fderiv ℝ B y w)
  have hHessianAbs : |Hterm| ≤ (2 + Kh) * S ^ 2 * ‖w‖ ^ 2 := by
    have hclose := hHessianClose
    rw [← hHessianDiag, real_inner_self_eq_norm_sq] at hclose
    have hcloseBounds := abs_le.mp hclose
    have hHupper : Hterm ≤ (2 + Kh * ε ^ 2) *
        ‖fderiv ℝ B y w‖ ^ 2 := by nlinarith [hcloseBounds.2]
    have hHlower : -((2 + Kh * ε ^ 2) *
        ‖fderiv ℝ B y w‖ ^ 2) ≤ Hterm := by
      have hnonneg : 0 ≤ ‖fderiv ℝ B y w‖ ^ 2 := by positivity
      nlinarith [hcloseBounds.1, hnonneg]
    have hHabs : |Hterm| ≤ (2 + Kh * ε ^ 2) *
        ‖fderiv ℝ B y w‖ ^ 2 := abs_le.mpr ⟨hHlower, hHupper⟩
    have hcoeff : 2 + Kh * ε ^ 2 ≤ 2 + Kh := by
      simpa [add_comm] using add_le_add_left
        (mul_le_mul_of_nonneg_left hεsq hKh.le) 2
    have huSq : ‖fderiv ℝ B y w‖ ^ 2 ≤ (S * ‖w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hUbound 2
    calc
      |Hterm| ≤ (2 + Kh * ε ^ 2) * ‖fderiv ℝ B y w‖ ^ 2 := hHabs
      _ ≤ (2 + Kh) * (S * ‖w‖) ^ 2 := by
        exact mul_le_mul hcoeff huSq (by positivity) (by positivity)
      _ = (2 + Kh) * S ^ 2 * ‖w‖ ^ 2 := by ring
  have hgradientAbs (v : ℂ) :
      |fderiv ℝ (saddleRescaledSphereLevel ε) x v| ≤
        (3 + Kg) * ‖v‖ := by
    rw [hlevelFormula]
    calc
      |2 * ⟪x, v⟫_ℝ + fderiv ℝ (saddleRescaledSphereDefect ε) x v|
          ≤ |2 * ⟪x, v⟫_ℝ| +
              |fderiv ℝ (saddleRescaledSphereDefect ε) x v| := abs_add_le _ _
      _ ≤ 2 * ‖x‖ * ‖v‖ + Kg * ε ^ 2 * ‖v‖ := by
        have hi := abs_real_inner_le_norm x v
        have hg := hdefectDir v
        have hfirst : |2 * ⟪x, v⟫_ℝ| ≤ 2 * ‖x‖ * ‖v‖ := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          nlinarith [mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 2)]
        exact add_le_add hfirst hg
      _ ≤ (3 + Kg) * ‖v‖ := by
        have hxupper : ‖x‖ ≤ 3 / 2 := by rw [hxnorm]; exact hr.2.le
        have hKgεle : Kg * ε ^ 2 ≤ Kg := by
          calc
            Kg * ε ^ 2 ≤ Kg * 1 := mul_le_mul_of_nonneg_left hεsq hKg.le
            _ = Kg := by ring
        have hgupper : Kg * ε ^ 2 * ‖v‖ ≤ Kg * ‖v‖ :=
          mul_le_mul_of_nonneg_right hKgεle (norm_nonneg v)
        have hxterm : 2 * ‖x‖ * ‖v‖ ≤ 3 * ‖v‖ := by
          have hmul := mul_le_mul_of_nonneg_right hxupper (norm_nonneg v)
          nlinarith
        calc
          2 * ‖x‖ * ‖v‖ + Kg * ε ^ 2 * ‖v‖ ≤
              3 * ‖v‖ + Kg * ‖v‖ := add_le_add hxterm hgupper
          _ = (3 + Kg) * ‖v‖ := by ring
  have hradialFormula' :
      fderiv ℝ (saddleRescaledSphereLevel ε) x y > 1 / 2 := hradialLower
  have hradialPos : 0 < fderiv ℝ (saddleRescaledSphereLevel ε) x y :=
    lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hradialFormula'
  have hchain : Hterm +
      fderiv ℝ A y w * fderiv ℝ (saddleRescaledSphereLevel ε) x y +
      fderiv ℝ ψ y w * fderiv ℝ (saddleRescaledSphereLevel ε) x w +
      fderiv ℝ ψ y w * fderiv ℝ (saddleRescaledSphereLevel ε) x w = 0 := by
    have hbase : Hterm +
        fderiv ℝ (saddleRescaledSphereLevel ε) (B y)
          (fderiv ℝ (fun z : ℂ ↦ fderiv ℝ B z w) y w) = 0 := by
      simpa [Hterm, hBy] using hidentity
    rw [haccFormula, hBy] at hbase
    simp only [map_add, map_smul, smul_eq_mul] at hbase
    convert hbase using 1 <;> ring
  have hchainAbs :
      |fderiv ℝ A y w| * fderiv ℝ (saddleRescaledSphereLevel ε) x y ≤
        |Hterm| + 2 * |fderiv ℝ ψ y w| *
          |fderiv ℝ (saddleRescaledSphereLevel ε) x w| := by
    let T := fderiv ℝ ψ y w *
      fderiv ℝ (saddleRescaledSphereLevel ε) x w
    have hsolve : fderiv ℝ A y w *
        fderiv ℝ (saddleRescaledSphereLevel ε) x y =
          -(Hterm + T + T) := by
      simpa [T] using (by linear_combination hchain :
        fderiv ℝ A y w * fderiv ℝ (saddleRescaledSphereLevel ε) x y =
          -(Hterm + fderiv ℝ ψ y w *
            fderiv ℝ (saddleRescaledSphereLevel ε) x w +
            fderiv ℝ ψ y w *
            fderiv ℝ (saddleRescaledSphereLevel ε) x w))
    have hradialAbs :
        |fderiv ℝ (saddleRescaledSphereLevel ε) x y| =
          fderiv ℝ (saddleRescaledSphereLevel ε) x y :=
      abs_of_pos hradialPos
    calc
      |fderiv ℝ A y w| * fderiv ℝ (saddleRescaledSphereLevel ε) x y
          = |fderiv ℝ A y w| *
              |fderiv ℝ (saddleRescaledSphereLevel ε) x y| := by rw [hradialAbs]
      _ = |fderiv ℝ A y w *
            fderiv ℝ (saddleRescaledSphereLevel ε) x y| := (abs_mul _ _).symm
      _ = |-(Hterm + T + T)| := by rw [hsolve]
      _ = |Hterm + T + T| := abs_neg _
      _ = |Hterm + (T + T)| := by congr 1 <;> ring
      _ ≤ |Hterm| + |T| + |T| := by
        calc
          |Hterm + (T + T)| ≤ |Hterm| + |T + T| := abs_add_le _ _
          _ ≤ |Hterm| + (|T| + |T|) := add_le_add_right (abs_add_le T T) _
          _ = |Hterm| + |T| + |T| := by ring
      _ = |Hterm| + 2 * |fderiv ℝ ψ y w| *
            |fderiv ℝ (saddleRescaledSphereLevel ε) x w| := by
        simp only [T, abs_mul]
        ring
  have hψfirstAbs : |fderiv ℝ ψ y w| ≤ 4 * Kψ * ‖w‖ := by
    have h := hψbound w (by assumption)
    calc
      |fderiv ℝ ψ y w| ≤ 4 * Kψ * ε ^ 2 * ‖w‖ := h
      _ ≤ 4 * Kψ * ‖w‖ := by
        calc
          4 * Kψ * ε ^ 2 * ‖w‖ = 4 * Kψ * (ε ^ 2 * ‖w‖) := by ring
          _ ≤ 4 * Kψ * (1 * ‖w‖) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hεsq (norm_nonneg w)) (by positivity)
          _ = 4 * Kψ * ‖w‖ := by ring
  have hgradientW := hgradientAbs w
  have hproductAbs :
      |fderiv ℝ ψ y w| *
        |fderiv ℝ (saddleRescaledSphereLevel ε) x w| ≤
          4 * Kψ * (3 + Kg) * ‖w‖ ^ 2 := by
    calc
      _ ≤ (4 * Kψ * ‖w‖) * ((3 + Kg) * ‖w‖) :=
        mul_le_mul hψfirstAbs hgradientW (abs_nonneg _) (by positivity)
      _ = 4 * Kψ * (3 + Kg) * ‖w‖ ^ 2 := by ring
  have hfinal :
      |fderiv ℝ A y w| ≤ C * ‖w‖ ^ 2 := by
    have hmulRad := mul_le_mul_of_nonneg_left
      (le_of_lt hradialFormula') (abs_nonneg (fderiv ℝ A y w))
    dsimp [C]
    nlinarith [hchainAbs, hHessianAbs, hproductAbs, hmulRad]
  refine ⟨hfinal, ?_⟩
  intro hwnorm
  have hrootConstant :
      (fun z : ℂ ↦ saddleRescaledSphereLevel ε (B z)) =ᶠ[𝓝 y]
        fun _ ↦ (1 : ℝ) := by
    filter_upwards [hψlevel] with z hz
    simpa [B] using hz
  have hrootDerivative := hrootConstant.fderiv (𝕜 := ℝ)
  have hrootDerivativeAt := hrootDerivative.self_of_nhds
  have hrootDerivativeZero :
      fderiv ℝ (fun z : ℂ ↦ saddleRescaledSphereLevel ε (B z)) y (-y) = 0 := by
    have h := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L (-y)) hrootDerivativeAt
    simpa using h
  have hBdiff : DifferentiableAt ℝ B y :=
    hB2.differentiableAt (by norm_num)
  have hlevelDiffB : DifferentiableAt ℝ (saddleRescaledSphereLevel ε) (B y) := by
    simpa [hBy] using hlevelDiff
  have hrootCompDeriv :
      fderiv ℝ (fun z : ℂ ↦ saddleRescaledSphereLevel ε (B z)) y =
        (fderiv ℝ (saddleRescaledSphereLevel ε) (B y)).comp
          (fderiv ℝ B y) :=
    fderiv_comp y hlevelDiffB hBdiff
  have hrootDerivativeRadial :
      fderiv ℝ (saddleRescaledSphereLevel ε) x
          (fderiv ℝ B y (-y)) = 0 := by
    have h := hrootDerivativeZero
    rw [hrootCompDeriv] at h
    simpa [ContinuousLinearMap.comp_apply, hBy] using h
  let d := fderiv ℝ ψ y (-y)
  have hBminus : fderiv ℝ B y (-y) = (d - r) • y := by
    rw [hBformula, hψroot]
    simp only [smul_neg, sub_smul]
    dsimp [d]
    abel
  have hradialEquation :
      (d - r) * fderiv ℝ (saddleRescaledSphereLevel ε) x y = 0 := by
    have h := hrootDerivativeRadial
    rw [hBminus] at h
    rw [map_smul] at h
    simpa only [smul_eq_mul] using h
  have hd : d = r := by
    rcases mul_eq_zero.mp hradialEquation with hzero | hzero
    · linarith
    · exact False.elim ((ne_of_gt hradialPos) hzero)
  let a := fderiv ℝ ψ y w
  let V := fderiv ℝ B y w
  have hVformula : V = r • w + a • y := by
    dsimp [V, a]
    rw [hBformula, hψroot]
    simp only [Complex.real_smul]
  have hwy : ⟪w, y⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hw
  have hcross : ⟪r • w, a • y⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, hwy]
    ring
  have hfirstNorm : ‖r • w‖ ^ 2 = r ^ 2 := by
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, hwnorm]
  have hsecondNorm : ‖a • y‖ ^ 2 = a ^ 2 := by
    simp [norm_smul, Real.norm_eq_abs, hy, sq_abs]
  have hVnormSq : ‖V‖ ^ 2 = r ^ 2 + a ^ 2 := by
    rw [hVformula, norm_add_sq_real, hcross, hfirstNorm, hsecondNorm]
    ring
  have hVbound : ‖V‖ ≤ S := by
    have h := hUbound
    simpa [V, hwnorm] using h
  have hVnormSqBound : ‖V‖ ^ 2 ≤ S ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hVbound 2
  have hHerror :
      |Hterm - 2 * ‖V‖ ^ 2| ≤ Kh * ε ^ 2 * ‖V‖ ^ 2 := by
    have hclose := hHessianClose
    rw [← hHessianDiag, real_inner_self_eq_norm_sq] at hclose
    simpa [Hterm, V, pow_two, mul_assoc] using hclose
  let eH := Hterm - 2 * ‖V‖ ^ 2
  have hHrepresentation : Hterm = 2 * ‖V‖ ^ 2 + eH := by
    dsimp [eH]
    ring
  have hEHub : |eH| ≤ Kh * S ^ 2 * ε ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hVnormSqBound
      (mul_nonneg hKh.le (sq_nonneg ε))
    change |Hterm - 2 * ‖V‖ ^ 2| ≤ Kh * S ^ 2 * ε ^ 2
    calc
      |Hterm - 2 * ‖V‖ ^ 2| ≤ Kh * ε ^ 2 * ‖V‖ ^ 2 := hHerror
      _ = (Kh * ε ^ 2) * ‖V‖ ^ 2 := by ring
      _ ≤ (Kh * ε ^ 2) * S ^ 2 := hmul
      _ = Kh * S ^ 2 * ε ^ 2 := by ring
  have haBound : |a| ≤ 4 * Kψ * ε ^ 2 := by
    have h := hψbound w hw
    dsimp [a]
    simpa [hwnorm] using h
  have hdefectY : |fderiv ℝ (saddleRescaledSphereDefect ε) x y| ≤
      Kg * ε ^ 2 := hdefectRadial
  let Lrad := fderiv ℝ (saddleRescaledSphereLevel ε) x y
  let Ltan := fderiv ℝ (saddleRescaledSphereLevel ε) x w
  let e0 := fderiv ℝ (saddleRescaledSphereDefect ε) x y
  have hlevelRadial' : Lrad = 2 * r + e0 := by
    simpa [Lrad, e0] using hlevelRadial
  have hLradpos : 0 < Lrad := by simpa [Lrad] using hradialPos
  have hlevelW :
      fderiv ℝ (saddleRescaledSphereLevel ε) x w =
        fderiv ℝ (saddleRescaledSphereDefect ε) x w := by
    rw [hlevelFormula, show x = r • y by rfl,
      real_inner_smul_left, hw]
    ring
  have hlevelWbound :
      |fderiv ℝ (saddleRescaledSphereLevel ε) x w| ≤ Kg * ε ^ 2 := by
    rw [hlevelW]
    simpa [hwnorm] using hdefectDir w
  have hLtanbound : |Ltan| ≤ Kg * ε ^ 2 := by
    simpa [Ltan] using hlevelWbound
  have hradialDifference :
      |r * Lrad - Hterm| ≤
        ((3 / 2 : ℝ) * Kg + 32 * Kψ ^ 2 + Kh * S ^ 2) * ε ^ 2 := by
    rw [hlevelRadial', hHrepresentation, hVnormSq]
    have hradErr :
        |r * e0| ≤ (3 / 2 : ℝ) * Kg * ε ^ 2 := by
      rw [abs_mul, abs_of_pos hrpos]
      calc
        r * |e0| ≤ r * (Kg * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hdefectY hrpos.le
        _ = r * (Kg * ε ^ 2) := by ring
        _ ≤ (3 / 2 : ℝ) * (Kg * ε ^ 2) := by
          have hrupper : r ≤ 3 / 2 := hr.2.le
          exact mul_le_mul_of_nonneg_right hrupper
            (mul_nonneg hKg.le (sq_nonneg ε))
        _ = (3 / 2 : ℝ) * Kg * ε ^ 2 := by ring
    have haSq : 2 * a ^ 2 ≤ 32 * Kψ ^ 2 * ε ^ 2 := by
      have hAsq : a ^ 2 ≤ (4 * Kψ * ε ^ 2) ^ 2 := by
        calc
          a ^ 2 = |a| ^ 2 := by rw [sq_abs]
          _ ≤ (4 * Kψ * ε ^ 2) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg a) haBound 2
      have hε4 : ε ^ 4 ≤ ε ^ 2 := by
        calc
          ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
          _ ≤ 1 * ε ^ 2 := mul_le_mul_of_nonneg_right hεsq (sq_nonneg ε)
          _ = ε ^ 2 := by ring
      calc
        2 * a ^ 2 ≤ 2 * (4 * Kψ * ε ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hAsq (by norm_num)
        _ = 32 * Kψ ^ 2 * ε ^ 4 := by ring
        _ ≤ 32 * Kψ ^ 2 * ε ^ 2 :=
          mul_le_mul_of_nonneg_left hε4 (by positivity)
    have htriangle :
        |r * e0 - 2 * a ^ 2 - eH| ≤ |r * e0| + |2 * a ^ 2| + |eH| := by
      have hfirst : |r * e0 - 2 * a ^ 2| ≤ |r * e0| + |2 * a ^ 2| := by
        calc
          |r * e0 - 2 * a ^ 2| = |r * e0 + -(2 * a ^ 2)| := by congr 1 <;> ring
          _ ≤ |r * e0| + |-(2 * a ^ 2)| := abs_add_le _ _
          _ = |r * e0| + |2 * a ^ 2| := by rw [abs_neg]
      calc
        _ = |(r * e0 - 2 * a ^ 2) + (-eH)| := by congr 1 <;> ring
        _ ≤ |r * e0 - 2 * a ^ 2| + |eH| := by
          simpa only [abs_neg] using abs_add_le (r * e0 - 2 * a ^ 2) (-eH)
        _ ≤ |r * e0| + |2 * a ^ 2| + |eH| := by
          exact add_le_add hfirst (le_of_eq rfl)
    have hrewrite :
        r * (2 * r + e0) - (2 * (r ^ 2 + a ^ 2) + eH) =
          r * e0 - 2 * a ^ 2 - eH := by ring
    calc
      |r * (2 * r + e0) - (2 * (r ^ 2 + a ^ 2) + eH)| =
          |r * e0 - 2 * a ^ 2 - eH| := by rw [hrewrite]
      _ ≤ |r * e0| + |2 * a ^ 2| + |eH| := htriangle
      _ ≤ (3 / 2 : ℝ) * Kg * ε ^ 2 +
          32 * Kψ ^ 2 * ε ^ 2 + Kh * S ^ 2 * ε ^ 2 := by
        have haAbsSq : |2 * a ^ 2| ≤ 32 * Kψ ^ 2 * ε ^ 2 := by
          rw [abs_of_nonneg (by positivity : 0 ≤ 2 * a ^ 2)]
          exact haSq
        exact add_le_add (add_le_add hradErr haAbsSq) hEHub
      _ = ((3 / 2 : ℝ) * Kg + 32 * Kψ ^ 2 + Kh * S ^ 2) * ε ^ 2 := by ring
  have hcrossTerm :
      2 * |a * fderiv ℝ (saddleRescaledSphereLevel ε) x w| ≤
        8 * Kψ * Kg * ε ^ 2 := by
    rw [abs_mul]
    have hprod := mul_le_mul haBound hlevelWbound
      (abs_nonneg (fderiv ℝ (saddleRescaledSphereLevel ε) x w)) (by positivity)
    have hε4 : ε ^ 4 ≤ ε ^ 2 := by
      calc
        ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
        _ ≤ 1 * ε ^ 2 := mul_le_mul_of_nonneg_right hεsq (sq_nonneg ε)
        _ = ε ^ 2 := by ring
    calc
      2 * (|a| * |fderiv ℝ (saddleRescaledSphereLevel ε) x w|) ≤
          2 * ((4 * Kψ * ε ^ 2) * (Kg * ε ^ 2)) :=
        mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = 8 * Kψ * Kg * ε ^ 4 := by ring
      _ ≤ 8 * Kψ * Kg * ε ^ 2 :=
        mul_le_mul_of_nonneg_left hε4 (by positivity)
  have hcombinedEquation :
      (fderiv ℝ A y w + d) * Lrad =
        r * Lrad - Hterm - 2 * a * Ltan := by
    have hchain' : Hterm + fderiv ℝ A y w * Lrad +
        a * Ltan + a * Ltan = 0 := by
      simpa [Lrad, Ltan, a] using hchain
    rw [hd]
    nlinarith [hchain']
  have hcombinedProduct :
      |fderiv ℝ A y w + d| * Lrad ≤
        ((3 / 2 : ℝ) * Kg + 32 * Kψ ^ 2 + Kh * S ^ 2 +
          8 * Kψ * Kg) * ε ^ 2 := by
    have hsumBound :
        |r * Lrad - Hterm - 2 * a * Ltan| ≤
          ((3 / 2 : ℝ) * Kg + 32 * Kψ ^ 2 + Kh * S ^ 2 +
            8 * Kψ * Kg) * ε ^ 2 := by
      calc
        _ = |(r * Lrad - Hterm) + (-2 * a * Ltan)| := by congr 1 <;> ring
        _ ≤ |r * Lrad - Hterm| + |2 * a * Ltan| := by
          calc
            |r * Lrad - Hterm + (-2 * a * Ltan)| ≤
                |r * Lrad - Hterm| + |-2 * a * Ltan| := abs_add_le _ _
            _ = |r * Lrad - Hterm| + |2 * a * Ltan| := by
              rw [show -2 * a * Ltan = -(2 * a * Ltan) by ring, abs_neg]
        _ = |r * Lrad - Hterm| + 2 * |a * Ltan| := by
          have htwo : |2 * a * Ltan| = 2 * |a * Ltan| := by
            calc
              |2 * a * Ltan| = |2 * (a * Ltan)| := by congr 1 <;> ring
              _ = |2| * |a * Ltan| := abs_mul _ _
              _ = 2 * |a * Ltan| := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [htwo]
        _ ≤ ((3 / 2 : ℝ) * Kg + 32 * Kψ ^ 2 + Kh * S ^ 2 +
            8 * Kψ * Kg) * ε ^ 2 := by
          calc
            _ ≤ ((3 / 2 : ℝ) * Kg + 32 * Kψ ^ 2 + Kh * S ^ 2) * ε ^ 2 +
                8 * Kψ * Kg * ε ^ 2 :=
              add_le_add hradialDifference (by simpa [Ltan] using hcrossTerm)
            _ = _ := by ring
    calc
      |fderiv ℝ A y w + d| * Lrad =
          |(fderiv ℝ A y w + d) * Lrad| := by
            rw [abs_mul, abs_of_pos hLradpos]
      _ = |r * Lrad - Hterm - 2 * a * Ltan| := by
        rw [hcombinedEquation]
      _ ≤ _ := hsumBound
  have hcombinedLower :
      |fderiv ℝ A y w + d| * (1 / 2 : ℝ) ≤
        |fderiv ℝ A y w + d| * Lrad :=
    mul_le_mul_of_nonneg_left (le_of_lt hradialFormula')
      (abs_nonneg (fderiv ℝ A y w + d))
  have hcombined :
      |fderiv ℝ A y w + fderiv ℝ ψ y (-y)| ≤ Cangle * ε ^ 2 := by
    have hhalf : |fderiv ℝ A y w + d| * (1 / 2 : ℝ) ≤
        ((3 / 2 : ℝ) * Kg + 32 * Kψ ^ 2 + Kh * S ^ 2 +
          8 * Kψ * Kg) * ε ^ 2 := hcombinedLower.trans hcombinedProduct
    have hhalf' : |fderiv ℝ A y w + fderiv ℝ ψ y (-y)| * (1 / 2 : ℝ) ≤
        ((3 / 2 : ℝ) * Kg + 32 * Kψ ^ 2 + Kh * S ^ 2 +
          8 * Kψ * Kg) * ε ^ 2 := by simpa [d] using hhalf
    calc
      |fderiv ℝ A y w + fderiv ℝ ψ y (-y)| =
          2 * (|fderiv ℝ A y w + fderiv ℝ ψ y (-y)| * (1 / 2 : ℝ)) := by ring
      _ ≤ 2 * (((3 / 2 : ℝ) * Kg + 32 * Kψ ^ 2 + Kh * S ^ 2 +
          8 * Kψ * Kg) * ε ^ 2) :=
        mul_le_mul_of_nonneg_left hhalf' (by norm_num)
      _ = Cangle * ε ^ 2 := by dsimp [Cangle]; ring
  exact hcombined


/-- The actual unit-circle direction through `y`, with initial velocity
`I • y` and acceleration `-y`. -/
def saddleUnitCircleDirection (y : ℂ) (t : ℝ) : ℂ :=
  Real.cos t • y + Real.sin t • ((Complex.I : ℂ) • y)


/-- Exact second-derivative chain rule for the unit-circle parameter. The
second term is the first derivative of the ambient function applied to the
circle's radial acceleration. -/
theorem saddleUnitCircle_second_derivative_chain_identity
    (G : ℂ → ℝ) (y : ℂ) (hG : ContDiffAt ℝ 2 G y) :
    fderiv ℝ (fun t : ℝ ↦ fderiv ℝ
      (G ∘ saddleUnitCircleDirection y) t (1 : ℝ)) 0 (1 : ℝ) =
      fderiv ℝ (fun z : ℂ ↦ fderiv ℝ G z ((Complex.I : ℂ) • y)) y
          ((Complex.I : ℂ) • y) + fderiv ℝ G y (-y) := by
  let γ : ℝ → ℂ := saddleUnitCircleDirection y
  have hγ2 : ContDiffAt ℝ 2 γ 0 := by
    have hcos : ContDiffAt ℝ 2 Real.cos 0 := Real.contDiff_cos.contDiffAt
    have hsin : ContDiffAt ℝ 2 Real.sin 0 := Real.contDiff_sin.contDiffAt
    change ContDiffAt ℝ 2
      (fun t : ℝ ↦ Real.cos t • y + Real.sin t • ((Complex.I : ℂ) • y)) 0
    exact (hcos.smul contDiffAt_const).add (hsin.smul contDiffAt_const)
  have hγderiv (t : ℝ) :
      fderiv ℝ γ t (1 : ℝ) =
        -Real.sin t • y + Real.cos t • ((Complex.I : ℂ) • y) := by
    have hcos := (Real.hasDerivAt_cos t).smul_const y
    have hsin := (Real.hasDerivAt_sin t).smul_const ((Complex.I : ℂ) • y)
    have hγeq : γ = fun s : ℝ ↦ Real.cos s • y + Real.sin s • ((Complex.I : ℂ) • y) := by
      funext s
      rfl
    have hsumEq :
        (fun s : ℝ ↦ Real.cos s • y) +
            (fun s : ℝ ↦ Real.sin s • ((Complex.I : ℂ) • y)) =
          (fun s : ℝ ↦ Real.cos s • y + Real.sin s • ((Complex.I : ℂ) • y)) := by
      funext s
      rfl
    change deriv γ t = _
    rw [hγeq, ← hsumEq]
    exact (hcos.add hsin).deriv
  have hγ0 : γ 0 = y := by simp [γ, saddleUnitCircleDirection]
  have hγ'0 : fderiv ℝ γ 0 (1 : ℝ) = (Complex.I : ℂ) • y := by
    rw [hγderiv]
    simp
  have hγderivFun :
      (fun t : ℝ ↦ fderiv ℝ γ t (1 : ℝ)) =
        fun t : ℝ ↦ -Real.sin t • y + Real.cos t • ((Complex.I : ℂ) • y) :=
    funext hγderiv
  have hγacc :
      fderiv ℝ (fun t : ℝ ↦ fderiv ℝ γ t (1 : ℝ)) 0 (1 : ℝ) = -y := by
    rw [hγderivFun]
    change deriv (fun t : ℝ ↦ -Real.sin t • y + Real.cos t • ((Complex.I : ℂ) • y)) 0 = -y
    have hsin := (Real.hasDerivAt_sin (0 : ℝ)).neg.smul_const y
    have hcos := (Real.hasDerivAt_cos (0 : ℝ)).smul_const ((Complex.I : ℂ) • y)
    have hsumEq :
        (fun t : ℝ ↦ -Real.sin t • y) +
            (fun t : ℝ ↦ Real.cos t • ((Complex.I : ℂ) • y)) =
          (fun t : ℝ ↦ -Real.sin t • y + Real.cos t • ((Complex.I : ℂ) • y)) := by
      funext t
      rfl
    rw [← hsumEq]
    simpa using (hsin.add hcos).deriv
  have hG' : ContDiffAt ℝ 2 G (γ 0) := by simpa [hγ0] using hG
  have hchain := fderiv_hessian_slice_comp (f := G) (g := γ) (x := 0)
    hG' hγ2 (1 : ℝ) (1 : ℝ)
  have hγaccDeriv : deriv (fun z : ℝ ↦ deriv γ z) 0 = -y := by
    change fderiv ℝ (fun z : ℝ ↦ fderiv ℝ γ z (1 : ℝ)) 0 (1 : ℝ) = -y
    exact hγacc
  have hchain' :
      fderiv ℝ (fun t : ℝ ↦ fderiv ℝ (G ∘ γ) t (1 : ℝ)) 0 (1 : ℝ) =
        fderiv ℝ (fun z : ℂ ↦ fderiv ℝ G z ((Complex.I : ℂ) • y)) y
            ((Complex.I : ℂ) • y) + fderiv ℝ G y (-y) := by
    simpa [hγ0, hγ'0, hγaccDeriv] using hchain
  simpa [γ] using hchain'


end SteklovLean.Costa
