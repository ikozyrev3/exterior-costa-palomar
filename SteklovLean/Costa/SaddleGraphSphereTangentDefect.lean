module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import SteklovLean.Costa.HessianComposition
public import SteklovLean.Costa.SaddleRescaledGraphBoundary

@[expose] public section

/-! The leading circular part of the rescaled graph-sphere level is constant
to first order in tangent directions.  The remaining tangential derivative is
therefore controlled by the quadratic graph-height defect. -/
noncomputable section
namespace SteklovLean.Costa

open Metric
open Set
open scoped ContDiff InnerProductSpace Topology

theorem iteratedFDeriv_two_norm_sq_apply (x : ℂ) (m : Fin 2 → ℂ) :
    iteratedFDeriv ℝ 2 (fun y : ℂ ↦ ‖y‖ ^ 2) x m =
      2 * ⟪m 0, m 1⟫_ℝ := by
  rw [iteratedFDeriv_two_apply, fderiv_norm_sq]
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSLFlip ℝ (E := ℂ)
  have hL : ⇑(innerSL ℝ (E := ℂ)) = (L : ℂ → ℂ →L[ℝ] ℝ) := by
    funext y
    ext z
    change ⟪y, z⟫_ℝ = ⟪z, y⟫_ℝ
    rw [real_inner_comm]
  rw [two_nsmul]
  rw [hL, fderiv_add L.differentiableAt L.differentiableAt,
    ContinuousLinearMap.fderiv]
  change ⟪m 1, m 0⟫_ℝ + ⟪m 1, m 0⟫_ℝ = 2 * ⟪m 0, m 1⟫_ℝ
  rw [real_inner_comm]
  ring

/-- The exact rescaled level function for the actual saddle graph. -/
def saddleRescaledSphereLevel (ε : ℝ) (y : ℂ) : ℝ :=
  ‖y‖ ^ 2 + saddleRescaledSphereDefect ε y


/-- The second derivative of an implicit level identity separates into the
Hessian of the level function and the acceleration of the parameter map. -/
lemma fderiv_hessian_eventually_constant_comp
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} {g : E → F} {x : E} {c : ℝ} (v : E)
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x)
    (hconst : (f ∘ g) =ᶠ[𝓝 x] fun _ ↦ c) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y (fderiv ℝ g x v)) (g x)
        (fderiv ℝ g x v) +
      fderiv ℝ f (g x) (fderiv ℝ (fun z ↦ fderiv ℝ g z v) x v) = 0 := by
  have hfirst := hconst.fderiv (𝕜 := ℝ)
  have hfirst' : (fun z ↦ fderiv ℝ (f ∘ g) z v) =ᶠ[𝓝 x]
      (fun _ : E ↦ (0 : ℝ)) := by
    filter_upwards [hfirst] with z hz
    have hzv := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hz
    simpa using hzv
  have hsecond := hfirst'.fderiv (𝕜 := ℝ)
  have hzero : fderiv ℝ (fun z ↦ fderiv ℝ (f ∘ g) z v) x v = 0 := by
    have hsecondx := hsecond.self_of_nhds
    have hz := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hsecondx
    simpa using hz
  have hcomp := fderiv_hessian_slice_comp hf hg v v
  calc
    _ = fderiv ℝ (fun z ↦ fderiv ℝ (f ∘ g) z v) x v := hcomp.symm
    _ = 0 := hzero


/-- The Hessian of the exact rescaled graph-sphere level differs from the
Euclidean circle Hessian by `O(epsilon^2)` in arbitrary directions. The
estimate is uniform over the unit circle and is the second-order level-set
control needed before differentiating its radial graph. -/
theorem saddleRescaledSphereLevel_hessian_quadratic_bound :
    ∃ K > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y v w : ℂ, ‖y‖ ≤ 2 →
        |iteratedFDeriv ℝ 2 (saddleRescaledSphereLevel ε) y ![v, w] -
            2 * ⟪v, w⟫_ℝ| ≤ K * ε ^ 2 * ‖v‖ * ‖w‖ := by
  obtain ⟨K, hK, εb, hεb, hdefect⟩ :=
    saddleRescaledSphereDefect_iteratedFDeriv_uniform_bound 2 2 (by norm_num)
  have hC2near : ∀ᶠ q in 𝓝 (0 : ℂ),
      ContDiffAt ℝ 2 saddleGraphHeight q :=
    (contDiffAt_saddleGraphHeight 2).eventually (by norm_num)
  obtain ⟨δ, hδ, hC2ball⟩ := Metric.eventually_nhds_iff_ball.mp hC2near
  let ε₀ : ℝ := min εb (δ / 2)
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; exact lt_min hεb (by positivity)
  refine ⟨K, hK, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y v w hy
  have hεb' : ε < εb := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεδ : ε < δ / 2 := lt_of_lt_of_le hεsmall (min_le_right _ _)
  have hqnorm : ‖ε • y‖ = ε * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  have hqball : ε • y ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, hqnorm]
    calc
      ε * ‖y‖ ≤ ε * 2 := mul_le_mul_of_nonneg_left hy hε.le
      _ < δ := by nlinarith [hεδ]
  have hheight := hC2ball (ε • y) hqball
  let A : ℂ →L[ℝ] ℂ := ε • ContinuousLinearMap.id ℝ ℂ
  have hAinf : ContDiffAt ℝ ∞ A y := A.contDiff.contDiffAt
  have hA : ContDiffAt ℝ 2 A y := hAinf.of_le (by norm_num)
  have hheightA : ContDiffAt ℝ 2 saddleGraphHeight (A y) := by
    simpa [A] using hheight
  let H : ℂ → ℝ := fun z ↦ ε⁻¹ * saddleGraphHeight (A z)
  have hH : ContDiffAt ℝ 2 H y := by
    simpa [H, smul_eq_mul] using (hheightA.comp y hA).const_smul (ε⁻¹)
  have hdefectC2 : ContDiffAt ℝ 2 (saddleRescaledSphereDefect ε) y := by
    have hprod := hH.mul hH
    have hfun : (fun z : ℂ ↦ saddleRescaledSphereDefect ε z) =
        fun z ↦ H z * H z := by
      funext z
      simp [saddleRescaledSphereDefect, H, A, pow_two]
    change ContDiffAt ℝ 2 (fun z : ℂ ↦ saddleRescaledSphereDefect ε z) y
    rw [hfun]
    exact hprod
  have hnormC2 : ContDiffAt ℝ 2 (fun z : ℂ ↦ ‖z‖ ^ 2) y :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hlevelApply :
      iteratedFDeriv ℝ 2 (saddleRescaledSphereLevel ε) y ![v, w] =
        iteratedFDeriv ℝ 2 (fun z : ℂ ↦ ‖z‖ ^ 2) y ![v, w] +
          iteratedFDeriv ℝ 2 (saddleRescaledSphereDefect ε) y ![v, w] := by
    change iteratedFDeriv ℝ 2
        (fun z : ℂ ↦ ‖z‖ ^ 2 + saddleRescaledSphereDefect ε z) y ![v, w] = _
    rw [show (fun z : ℂ ↦ ‖z‖ ^ 2 + saddleRescaledSphereDefect ε z) =
      (fun z : ℂ ↦ ‖z‖ ^ 2) + saddleRescaledSphereDefect ε from rfl,
      iteratedFDeriv_add_apply hnormC2 hdefectC2]
    simp
  have hcircle :
      iteratedFDeriv ℝ 2 (fun z : ℂ ↦ ‖z‖ ^ 2) y ![v, w] =
        2 * ⟪v, w⟫_ℝ := by
    simpa using iteratedFDeriv_two_norm_sq_apply y ![v, w]
  have herror :
      iteratedFDeriv ℝ 2 (saddleRescaledSphereLevel ε) y ![v, w] -
          2 * ⟪v, w⟫_ℝ =
        iteratedFDeriv ℝ 2 (saddleRescaledSphereDefect ε) y ![v, w] := by
    rw [hlevelApply, hcircle]
    ring
  have hdefectBound := hdefect ε y hε hεb' hy
  have hnormProduct : ∏ i : Fin 2, ‖(![v, w] : Fin 2 → ℂ) i‖ =
      ‖v‖ * ‖w‖ := by simp [Fin.prod_univ_two]
  calc
    |iteratedFDeriv ℝ 2 (saddleRescaledSphereLevel ε) y ![v, w] -
        2 * ⟪v, w⟫_ℝ| =
        ‖iteratedFDeriv ℝ 2 (saddleRescaledSphereDefect ε) y ![v, w]‖ := by
          rw [herror, Real.norm_eq_abs]
    _ ≤ ‖iteratedFDeriv ℝ 2 (saddleRescaledSphereDefect ε) y‖ *
          (∏ i : Fin 2, ‖(![v, w] : Fin 2 → ℂ) i‖) :=
        (iteratedFDeriv ℝ 2 (saddleRescaledSphereDefect ε) y).le_opNorm ![v, w]
    _ ≤ (K * ε ^ 2) * (‖v‖ * ‖w‖) := by
      rw [hnormProduct]
      exact mul_le_mul_of_nonneg_right hdefectBound (by positivity)
    _ = K * ε ^ 2 * ‖v‖ * ‖w‖ := by ring

/-- The actual rescaled graph-sphere level is strictly increasing in the
outgoing radial direction throughout a fixed annulus around the unit circle.
The positive derivative follows from the exact Euclidean radial derivative
and the uniform `O(epsilon^2)` gradient bound for the graph defect. -/
theorem saddleRescaledSphereLevel_radial_derivative_lower_bound :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 → ∀ r : ℝ, r ∈ Ioo (1 / 2) (3 / 2) →
        1 / 2 ≤ fderiv ℝ (saddleRescaledSphereLevel ε) (r • y) y := by
  obtain ⟨K, hK, εb, hεb, hdefect⟩ :=
    saddleRescaledSphereDefect_C1_uniform_bound 2 (by norm_num)
  have hC1near : ∀ᶠ q in 𝓝 (0 : ℂ),
      ContDiffAt ℝ 1 saddleGraphHeight q :=
    (contDiffAt_saddleGraphHeight 1).eventually (by norm_num)
  obtain ⟨δ, hδ, hC1ball⟩ := Metric.eventually_nhds_iff_ball.mp hC1near
  let ε₀ : ℝ := min εb (min (δ / 2) (1 / (2 * (K + 1))))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεb (lt_min (by positivity) (by positivity))
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy r hr
  have hεb' : ε < εb := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεδ : ε < δ / 2 := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεfrac : ε < 1 / (2 * (K + 1)) := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (min_le_right _ _))
  have hrpos : 0 < r := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hr.1
  let x : ℂ := r • y
  have hxnorm : ‖x‖ = r := by
    change ‖r • y‖ = r
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, hy]
    ring
  have hxle2 : ‖x‖ ≤ 2 := by rw [hxnorm]; linarith [hr.2]
  have hscaleNorm : ‖ε • x‖ = ε * r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε, hxnorm]
  have hscaleSmall : ε * r < δ := by
    have hrbound : r < 2 := hr.2.trans (by norm_num : (3 / 2 : ℝ) < 2)
    nlinarith [hεδ, hε, hr.1, hrbound, hδ]
  have hqball : ε • x ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, hscaleNorm]
    exact hscaleSmall
  have hheight := hC1ball (ε • x) hqball
  let A : ℂ →L[ℝ] ℂ := ε • ContinuousLinearMap.id ℝ ℂ
  have hAinf : ContDiffAt ℝ ∞ A x := A.contDiff.contDiffAt
  have hA : ContDiffAt ℝ 1 A x := hAinf.of_le (by norm_num)
  have hheightA : ContDiffAt ℝ 1 saddleGraphHeight (A x) := by
    simpa [A] using hheight
  let H : ℂ → ℝ := fun z ↦ ε⁻¹ * saddleGraphHeight (A z)
  have hH : ContDiffAt ℝ 1 H x := by
    simpa [H, smul_eq_mul] using (hheightA.comp x hA).const_smul (ε⁻¹)
  have hdefectCont : ContDiffAt ℝ 1 (saddleRescaledSphereDefect ε) x := by
    have hprod := hH.mul hH
    have hfun : (fun z : ℂ ↦ saddleRescaledSphereDefect ε z) =
        fun z ↦ H z * H z := by
      funext z
      simp [saddleRescaledSphereDefect, H, A, pow_two]
    change ContDiffAt ℝ 1 (fun z : ℂ ↦ saddleRescaledSphereDefect ε z) x
    rw [hfun]
    exact hprod
  have hdefectDiff : DifferentiableAt ℝ (saddleRescaledSphereDefect ε) x :=
    hdefectCont.differentiableAt (by norm_num)
  have hnormDiff : DifferentiableAt ℝ (fun z : ℂ ↦ ‖z‖ ^ 2) x :=
    (hasStrictFDerivAt_norm_sq x).differentiableAt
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
    rw [show x = r • y by rfl, real_inner_smul_left, real_inner_self_eq_norm_sq, hy]
    ring
  have hlevelFormula :
      fderiv ℝ (saddleRescaledSphereLevel ε) x y =
        2 * r + fderiv ℝ (saddleRescaledSphereDefect ε) x y := by
    simpa only [add_apply, hcircle] using hlevelApply
  have hdefectNorm := (hdefect ε x hε hεb' hxle2).2
  have hdefectDirection :
      |fderiv ℝ (saddleRescaledSphereDefect ε) x y| ≤ K * ε ^ 2 := by
    calc
      |fderiv ℝ (saddleRescaledSphereDefect ε) x y| =
          ‖fderiv ℝ (saddleRescaledSphereDefect ε) x y‖ :=
            (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (saddleRescaledSphereDefect ε) x‖ * ‖y‖ :=
        (fderiv ℝ (saddleRescaledSphereDefect ε) x).le_opNorm y
      _ ≤ (K * ε ^ 2) * 1 := by simpa [hy] using
        mul_le_mul_of_nonneg_right hdefectNorm (norm_nonneg y)
      _ = K * ε ^ 2 := by ring
  have hbpos : 0 < 1 / (2 * (K + 1)) := by positivity
  have hepsq : ε ^ 2 < (1 / (2 * (K + 1))) ^ 2 := by
    nlinarith [sq_nonneg (1 / (2 * (K + 1)) - ε)]
  have hKle : 4 * K ≤ (2 * (K + 1)) ^ 2 := by
    nlinarith [sq_nonneg K]
  have hsmallProduct : K * ε ^ 2 < 1 / 4 := by
    have hKfrac : K * (1 / (2 * (K + 1))) ^ 2 ≤ 1 / 4 := by
      have hmul := mul_le_mul_of_nonneg_right hKle
        (sq_nonneg (1 / (2 * (K + 1))))
      have hcancel : (2 * (K + 1)) ^ 2 *
          (1 / (2 * (K + 1))) ^ 2 = 1 := by field_simp
      nlinarith
    calc
      K * ε ^ 2 < K * (1 / (2 * (K + 1))) ^ 2 :=
        mul_lt_mul_of_pos_left hepsq hK
      _ ≤ 1 / 4 := hKfrac
  rw [hlevelFormula]
  have hdefectLower :
      -(K * ε ^ 2) ≤ fderiv ℝ (saddleRescaledSphereDefect ε) x y :=
    (abs_le.mp hdefectDirection).1
  nlinarith [hr.1, hsmallProduct]

/-- The quantitative radial transversality estimate implies the positive
radial derivative used for uniqueness of the actual graph-sphere root. -/
theorem saddleRescaledSphereLevel_positive_radial_derivative :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 → ∀ r : ℝ, r ∈ Ioo (1 / 2) (3 / 2) →
        0 < fderiv ℝ (saddleRescaledSphereLevel ε) (r • y) y := by
  obtain ⟨ε₀, hε₀, hlower⟩ :=
    saddleRescaledSphereLevel_radial_derivative_lower_bound
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy r hr
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (hlower ε hε hεsmall y hy r hr)

/-- Every unit direction has exactly one intersection of the actual rescaled
graph-sphere level with the radial interval `(1/2, 3/2)`. The endpoint signs
come from the uniform defect-value estimate, and uniqueness from the proved
positive radial derivative. -/
theorem saddleRescaledSphereLevel_existsUnique_radial_root :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 → ∃! r : ℝ,
        r ∈ Ioo (1 / 2) (3 / 2) ∧
          ε • (r • y) ∈ saddleHorizontalChart.target ∧
            ‖ε • (r • y)‖ ^ 2 +
              saddleGraphHeight (ε • (r • y)) ^ 2 = ε ^ 2 := by
  obtain ⟨εrad, hεrad, hradial⟩ :=
    saddleRescaledSphereLevel_positive_radial_derivative
  obtain ⟨K, hK, εb, hεb, hdefect⟩ :=
    saddleRescaledSphereDefect_C1_uniform_bound 2 (by norm_num)
  have hC1near : ∀ᶠ q in 𝓝 (0 : ℂ),
      ContDiffAt ℝ 1 saddleGraphHeight q :=
    (contDiffAt_saddleGraphHeight 1).eventually (by norm_num)
  obtain ⟨δ, hδ, hC1ball⟩ := Metric.eventually_nhds_iff_ball.mp hC1near
  obtain ⟨ρ, hρ, htargetball⟩ := Metric.mem_nhds_iff.mp
    (saddleHorizontalChart.open_target.mem_nhds zero_mem_saddleHorizontalChart_target)
  let ε₀ : ℝ := min εrad
    (min εb (min (δ / 4) (min (1 / (2 * (K + 1))) (ρ / 2))))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεrad (lt_min hεb
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεrad' : ε < εrad := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεb' : ε < εb := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεδ : ε < δ / 4 := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεfrac : ε < 1 / (2 * (K + 1)) := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hερho : ε < ρ / 2 := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _))))
  let s : Set ℂ := Metric.ball 0 δ
  have hs : IsOpen s := Metric.isOpen_ball
  have hheightOn : ContDiffOn ℝ 1 saddleGraphHeight s := by
    rw [hs.contDiffOn_iff]
    intro z hz
    exact hC1ball z hz
  let A : ℂ →L[ℝ] ℂ := ε • ContinuousLinearMap.id ℝ ℂ
  let t : Set ℂ := A ⁻¹' s
  have ht : IsOpen t := hs.preimage A.continuous
  let U : Set ℂ := Metric.ball 0 2
  have hU : IsOpen U := Metric.isOpen_ball
  have hUsub : U ⊆ t := by
    intro z hz
    have hzNorm : ‖z‖ < 2 := by
      change dist z 0 < 2 at hz
      simpa only [dist_zero_right] using hz
    have hAzNorm : ‖A z‖ = ε * ‖z‖ := by
      change ‖ε • z‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    have hAzSmall : ‖A z‖ < δ := by
      rw [hAzNorm]
      have hεδ : ε * 2 < δ := by nlinarith [hεδ]
      nlinarith [hε, hzNorm, hεδ]
    change A z ∈ Metric.ball 0 δ
    rw [Metric.mem_ball, dist_zero_right]
    exact hAzSmall
  let H : ℂ → ℝ := fun z ↦ ε⁻¹ * saddleGraphHeight (A z)
  have hHOnT : ContDiffOn ℝ 1 H t := by
    have hcomp := hheightOn.comp_continuousLinearMap A
    have hscaled := hcomp.const_smul (ε⁻¹)
    change ContDiffOn ℝ 1
      (fun z : ℂ ↦ ε⁻¹ * saddleGraphHeight (A z)) (A ⁻¹' s)
    simpa [H, smul_eq_mul] using hscaled
  have hHOn : ContDiffOn ℝ 1 H U := hHOnT.mono hUsub
  have hdefectOn : ContDiffOn ℝ 1 (saddleRescaledSphereDefect ε) U := by
    have hprod := hHOn.mul hHOn
    have hfun : (fun z : ℂ ↦ saddleRescaledSphereDefect ε z) =
        fun z ↦ H z * H z := by
      funext z
      simp [saddleRescaledSphereDefect, H, A, pow_two]
    change ContDiffOn ℝ 1 (fun z : ℂ ↦ saddleRescaledSphereDefect ε z) U
    rw [hfun]
    exact hprod
  have hnormOn : ContDiffOn ℝ 1 (fun z : ℂ ↦ ‖z‖ ^ 2) U :=
    (contDiff_norm_sq ℝ).contDiffOn
  have hlevelOn : ContDiffOn ℝ 1 (saddleRescaledSphereLevel ε) U := by
    change ContDiffOn ℝ 1
      (fun z : ℂ ↦ ‖z‖ ^ 2 + saddleRescaledSphereDefect ε z) U
    exact hnormOn.add hdefectOn
  let γ : ℝ → ℂ := fun r ↦ r • y
  let f : ℝ → ℝ := fun r ↦ saddleRescaledSphereLevel ε (γ r)
  have hγcont : Continuous γ := by fun_prop
  have hγmem (r : ℝ) (hr : r ∈ Icc (1 / 2) (3 / 2)) : γ r ∈ U := by
    have hrnonneg : 0 ≤ r := by linarith [hr.1]
    have hnorm : ‖γ r‖ = r := by
      dsimp [γ]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hrnonneg, hy]
      ring
    change dist (γ r) 0 < 2
    rw [dist_zero_right, hnorm]
    exact lt_of_le_of_lt hr.2 (by norm_num : (3 / 2 : ℝ) < 2)
  have hfcont : ContinuousOn f (Icc (1 / 2) (3 / 2)) := by
    dsimp [f]
    exact hlevelOn.continuousOn.comp' hγcont.continuousOn hγmem
  let b : ℝ := 1 / (2 * (K + 1))
  have hbpos : 0 < b := by dsimp [b]; positivity
  have hepsSq : ε ^ 2 < b ^ 2 := by
    dsimp [b]
    nlinarith [sq_nonneg (1 / (2 * (K + 1)) - ε)]
  have hKle : 4 * K ≤ (2 * (K + 1)) ^ 2 := by nlinarith [sq_nonneg K]
  have hsmallDefect : K * ε ^ 2 < 1 / 4 := by
    have hKfrac : K * b ^ 2 ≤ 1 / 4 := by
      have hmul := mul_le_mul_of_nonneg_right hKle (sq_nonneg b)
      have hcancel : (2 * (K + 1)) ^ 2 * b ^ 2 = 1 := by
        dsimp [b]
        field_simp
      nlinarith
    calc
      K * ε ^ 2 < K * b ^ 2 := mul_lt_mul_of_pos_left hepsSq hK
      _ ≤ 1 / 4 := hKfrac
  have hleftNorm : ‖(1 / 2 : ℝ) • y‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hy]
    ring
  have hrightNorm : ‖(3 / 2 : ℝ) • y‖ = 3 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hy]
    ring
  have hleftDefect := (hdefect ε ((1 / 2 : ℝ) • y) hε hεb'
    (by rw [hleftNorm]; norm_num)).1
  have hrightDefect := (hdefect ε ((3 / 2 : ℝ) • y) hε hεb'
    (by rw [hrightNorm]; norm_num)).1
  have hleftAbs : |saddleRescaledSphereDefect ε ((1 / 2 : ℝ) • y)| ≤
      K * ε ^ 2 := by rw [← Real.norm_eq_abs]; exact hleftDefect
  have hrightAbs : |saddleRescaledSphereDefect ε ((3 / 2 : ℝ) • y)| ≤
      K * ε ^ 2 := by rw [← Real.norm_eq_abs]; exact hrightDefect
  have hleft : f (1 / 2) < 1 := by
    change ‖(1 / 2 : ℝ) • y‖ ^ 2 +
      saddleRescaledSphereDefect ε ((1 / 2 : ℝ) • y) < 1
    rw [hleftNorm]
    have hleftUpper := (abs_le.mp hleftAbs).2
    nlinarith [hleftUpper, hsmallDefect]
  have hright : 1 < f (3 / 2) := by
    change 1 < ‖(3 / 2 : ℝ) • y‖ ^ 2 +
      saddleRescaledSphereDefect ε ((3 / 2 : ℝ) • y)
    rw [hrightNorm]
    have hrightLower := (abs_le.mp hrightAbs).1
    nlinarith [hrightLower, hsmallDefect]
  have hbetween : 1 ∈ Icc (f (1 / 2)) (f (3 / 2)) := by
    rw [mem_Icc]
    exact ⟨hleft.le, hright.le⟩
  obtain ⟨r, hr, hroot⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) hfcont hbetween
  have hrleft : 1 / 2 < r := by
    by_contra h
    have heq : r = 1 / 2 := le_antisymm (le_of_not_gt h) hr.1
    rw [heq] at hroot
    exact (ne_of_lt hleft) hroot
  have hrright : r < 3 / 2 := by
    by_contra h
    have heq : r = 3 / 2 := le_antisymm hr.2 (le_of_not_gt h)
    rw [heq] at hroot
    exact (ne_of_gt hright) hroot
  have hrOpen : r ∈ Ioo (1 / 2) (3 / 2) := ⟨hrleft, hrright⟩
  have hrootNorm : ‖ε • (r • y)‖ = ε * r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε,
      norm_smul, Real.norm_eq_abs,
      abs_of_pos (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hrleft), hy]
    ring
  have hrootSmall : ε * r < ρ := by
    calc
      ε * r < ε * (3 / 2) := mul_lt_mul_of_pos_left hrright hε
      _ < (ρ / 2) * (3 / 2) := mul_lt_mul_of_pos_right hερho (by norm_num)
      _ < ρ := by nlinarith [hρ]
  have hrootBall : ε • (r • y) ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right, hrootNorm]
    exact hrootSmall
  have hrootTarget : ε • (r • y) ∈ saddleHorizontalChart.target :=
    htargetball hrootBall
  have hlevelRoot : saddleRescaledSphereLevel ε (r • y) = 1 := by
    simpa [f, γ] using hroot
  have hsphere := (saddleGraphSphere_rescaled_level_equation hε (r • y)).2 hlevelRoot
  have hmono := strictMonoOn_of_deriv_pos (convex_Ioo (1 / 2) (3 / 2))
    (hfcont.mono (fun _ ht => ⟨ht.1.le, ht.2.le⟩)) (by
      intro t ht
      have ht' : t ∈ Ioo (1 / 2) (3 / 2) :=
        by simpa only [interior_Ioo] using ht
      have hderivAt : deriv f t =
          fderiv ℝ (saddleRescaledSphereLevel ε) (t • y) y := by
        let x : ℂ := t • y
        have hxU : x ∈ U := by
          have hti : t ∈ Icc (1 / 2) (3 / 2) := ⟨ht'.1.le, ht'.2.le⟩
          have := hγmem t hti
          simpa [γ, x] using this
        have hlevelAt : ContDiffAt ℝ 1 (saddleRescaledSphereLevel ε) x :=
          (hlevelOn x hxU).contDiffAt (hU.mem_nhds hxU)
        have hlevelDiff := hlevelAt.differentiableAt (by norm_num)
        have hlevelFDeriv := hlevelDiff.hasFDerivAt
        have hγderiv : HasDerivAt γ y t := by
          simpa [γ] using (hasDerivAt_id t).smul_const y
        have hcomp := hlevelFDeriv.comp_hasDerivAt t hγderiv
        simpa [f, γ, x, Function.comp_def] using hcomp.deriv
      rw [hderivAt]
      exact hradial ε hε hεrad' y hy t ht')
  refine ⟨r, ⟨hrOpen, hrootTarget, hsphere⟩, ?_⟩
  · intro r' hr'
    have hr'open := hr'.1
    have hlevelRoot' : saddleRescaledSphereLevel ε (r' • y) = 1 :=
      (saddleGraphSphere_rescaled_level_equation hε (r' • y)).1 hr'.2.2
    have hr'eq : f r' = f r := by
      simpa [f, γ] using hlevelRoot'.trans hlevelRoot.symm
    rcases lt_trichotomy r' r with hlt | heq | hgt
    · have hltval := hmono hr'open hrOpen hlt
      rw [hr'eq] at hltval
      exfalso
      exact (lt_irrefl _ hltval)
    · exact heq
    · have hgtval := hmono hrOpen hr'open hgt
      rw [← hr'eq] at hgtval
      exfalso
      exact (lt_irrefl _ hgtval)

/-- The unique actual graph-sphere radial root has squared radius
`1 + O(epsilon^2)`, uniformly in its unit direction. The root stays in the
actual horizontal chart, so this is a boundary estimate for the Costa graph,
not only for an extended level function. -/
theorem saddleRescaledSphereLevel_radial_root_quadratic_error :
    ∃ K > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 → ∃! r : ℝ,
        r ∈ Ioo (1 / 2) (3 / 2) ∧
          ε • (r • y) ∈ saddleHorizontalChart.target ∧
          ‖ε • (r • y)‖ ^ 2 +
              saddleGraphHeight (ε • (r • y)) ^ 2 = ε ^ 2 ∧
          |r ^ 2 - 1| ≤ K * ε ^ 2 := by
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  obtain ⟨K, hK, εgraph, hεgraph, hgraph⟩ :=
    saddleGraphSphereBoundary_rescaled_radius_bound
  let ε₀ := min εroot εgraph
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; exact lt_min hεroot hεgraph
  refine ⟨K ^ 2, sq_pos_of_pos hK, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεroot' : ε < εroot := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεgraph' : ε < εgraph := lt_of_lt_of_le hεsmall (min_le_right _ _)
  obtain ⟨r, hr, hunique⟩ := hroot ε hε hεroot' y hy
  let q : ℂ := ε • (r • y)
  have hqscale : ε⁻¹ • q = r • y := by
    calc
      ε⁻¹ • q = ε⁻¹ • (ε • (r • y)) := by rfl
      _ = (ε⁻¹ * ε) • (r • y) := by rw [smul_smul]
      _ = r • y := by rw [inv_mul_cancel₀ (ne_of_gt hε), one_smul]
  have hrootSphere := hr.2.2
  have hgraphBound := hgraph ε q hr.2.1 hε hεgraph' hrootSphere
  have hrNorm : ‖r • y‖ = r := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hr.1.1), hy]
    ring
  have hrError : |r ^ 2 - 1| ≤ K ^ 2 * ε ^ 2 := by
    have hgraphBound' := hgraphBound
    rw [hqscale] at hgraphBound'
    rw [hrNorm] at hgraphBound'
    exact hgraphBound'
  refine ⟨r, ⟨hr.1, hr.2.1, hr.2.2, ?_⟩, ?_⟩
  · simpa using hrError
  · intro r' hr'
    apply hunique r'
    exact ⟨hr'.1, hr'.2.1, hr'.2.2.1⟩

set_option maxHeartbeats 1200000 in
/-- Near any actual graph-sphere crossing, the unique radial root depends
smoothly on the horizontal direction. The implicit-function transversality is
the already proved positive radial derivative of the exact graph level. -/
theorem saddleRescaledSphereLevel_smooth_local_radial_parameter :
    ∃ K > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 → ∀ r : ℝ, r ∈ Ioo (1 / 2) (3 / 2) →
        ε • (r • y) ∈ saddleHorizontalChart.target →
        ‖ε • (r • y)‖ ^ 2 +
            saddleGraphHeight (ε • (r • y)) ^ 2 = ε ^ 2 →
        ∃ ψ : ℂ → ℝ, ψ y = r ∧ ContDiffAt ℝ ∞ ψ y ∧
          ContDiffAt ℝ 2 (saddleRescaledSphereLevel ε) (ψ y • y) ∧
          (∀ᶠ v in 𝓝 y,
            saddleRescaledSphereLevel ε (ψ v • v) = 1) ∧
          (∀ᶠ v in 𝓝 y, ‖v‖ = 1 →
            ψ v ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (ψ v • v) ∈ saddleHorizontalChart.target ∧
              ‖ε • (ψ v • v)‖ ^ 2 +
                saddleGraphHeight (ε • (ψ v • v)) ^ 2 = ε ^ 2 ∧
              (∀ s : ℝ, s ∈ Ioo (1 / 2) (3 / 2) →
                ε • (s • v) ∈ saddleHorizontalChart.target →
                ‖ε • (s • v)‖ ^ 2 + saddleGraphHeight (ε • (s • v)) ^ 2 = ε ^ 2 →
                  s = ψ v)) ∧
          (∀ v : ℂ,
            |fderiv ℝ ψ y v| ≤ 3 * (3 + K) * ‖v‖) ∧
          (∀ w : ℂ, ⟪y, w⟫_ℝ = 0 →
            |fderiv ℝ ψ y w| ≤ 4 * K * ε ^ 2 * ‖w‖) := by
  obtain ⟨K, hK, εc1, hεc1, hdefect⟩ :=
    saddleRescaledSphereDefect_C1_uniform_bound 2 (by norm_num)
  obtain ⟨εrad, hεrad, hradial⟩ :=
    saddleRescaledSphereLevel_positive_radial_derivative
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  have hAnalyticNear : ∀ᶠ q in 𝓝 (0 : ℂ),
      AnalyticAt ℝ saddleGraphHeight q :=
    analyticAt_saddleGraphHeight.eventually_analyticAt
  obtain ⟨δ, hδ, hAnalyticBall⟩ := Metric.eventually_nhds_iff_ball.mp hAnalyticNear
  let εsmall := min 1 (1 / (2 * K))
  let ε₀ := min εrad (min εroot (min (δ / 2) (min εc1 εsmall)))
  have hεsmall : 0 < εsmall := by dsimp [εsmall]; positivity
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεrad (lt_min hεroot (lt_min (by positivity) (lt_min hεc1 hεsmall)))
  refine ⟨K, hK, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy r hr htarget hsphere
  have hεrad' : ε < εrad := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεroot' : ε < εroot := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεδ : ε < δ / 2 := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεc1' : ε < εc1 := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hεsmall' : ε < εsmall := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hεone : ε < 1 := lt_of_lt_of_le hεsmall'
    (min_le_left _ _)
  have hεinv : ε < 1 / (2 * K) := lt_of_lt_of_le hεsmall'
    (min_le_right _ _)
  have hrpos : 0 < r := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hr.1
  have hqnorm : ‖ε • (r • y)‖ = ε * r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε,
      norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, hy]
    ring
  have hqsmall : ε * r < δ := by
    have hrupper : r < 2 := lt_trans hr.2 (by norm_num : (3 / 2 : ℝ) < 2)
    nlinarith [hεδ, hε, hδ]
  have hqball : ε • (r • y) ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, hqnorm]
    exact hqsmall
  have hheightAnalytic : AnalyticAt ℝ saddleGraphHeight (ε • (r • y)) :=
    hAnalyticBall _ hqball
  let x : ℂ := r • y
  let A : ℂ →L[ℝ] ℂ := ε • ContinuousLinearMap.id ℝ ℂ
  have hA : ContDiffAt ℝ ∞ A x := A.contDiff.contDiffAt
  have hheightA : AnalyticAt ℝ saddleGraphHeight (A x) := by
    simpa [A, x] using hheightAnalytic
  have hheightCinf : ContDiffAt ℝ ∞ saddleGraphHeight (A x) :=
    hheightA.contDiffAt
  let H : ℂ → ℝ := fun z ↦ ε⁻¹ * saddleGraphHeight (A z)
  have hH : ContDiffAt ℝ ∞ H x := by
    simpa [H, smul_eq_mul] using (hheightCinf.comp x hA).const_smul (ε⁻¹)
  have hdefectCinf : ContDiffAt ℝ ∞ (saddleRescaledSphereDefect ε) x := by
    have hprod := hH.mul hH
    have hfun : (fun z : ℂ ↦ saddleRescaledSphereDefect ε z) =
        fun z ↦ H z * H z := by
      funext z
      simp [saddleRescaledSphereDefect, H, A, pow_two]
    change ContDiffAt ℝ ∞ (fun z : ℂ ↦ saddleRescaledSphereDefect ε z) x
    rw [hfun]
    exact hprod
  have hnormCinf : ContDiffAt ℝ ∞ (fun z : ℂ ↦ ‖z‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hlevelAt : ContDiffAt ℝ ∞ (saddleRescaledSphereLevel ε) x := by
    change ContDiffAt ℝ ∞
      (fun z : ℂ ↦ ‖z‖ ^ 2 + saddleRescaledSphereDefect ε z) x
    exact hnormCinf.add hdefectCinf
  have hlevelRoot : saddleRescaledSphereLevel ε x = 1 :=
    (saddleGraphSphere_rescaled_level_equation hε x).1 (by simpa [x] using hsphere)
  let G : ℂ × ℝ → ℂ := fun p ↦ p.2 • p.1
  let F : ℂ × ℝ → ℝ := fun p ↦ saddleRescaledSphereLevel ε (G p)
  have hG : ContDiffAt ℝ ∞ G (y, r) := by fun_prop
  have hlevelAtBase : ContDiffAt ℝ ∞ (saddleRescaledSphereLevel ε) (G (y, r)) := by
    simpa [G, x] using hlevelAt
  have hF : ContDiffAt ℝ ∞ F (y, r) := by
    change ContDiffAt ℝ ∞ (saddleRescaledSphereLevel ε ∘ G) (y, r)
    exact hlevelAtBase.comp (y, r) hG
  have hFvalue : F (y, r) = 1 := by simpa [F, G, x] using hlevelRoot
  have hFdiff : DifferentiableAt ℝ F (y, r) :=
    hF.differentiableAt (by norm_num)
  let L : ℝ →L[ℝ] ℝ :=
    fderiv ℝ F (y, r) ∘L ContinuousLinearMap.inr ℝ ℂ ℝ
  have hline : HasDerivAt (fun s : ℝ ↦ (y, s)) (0, 1) r := by
    simpa using (hasDerivAt_const r y).prodMk (hasDerivAt_id r)
  have hFpath := hFdiff.hasFDerivAt.comp_hasDerivAt r hline
  have hpathDerivative : deriv (fun s : ℝ ↦ F (y, s)) r =
      fderiv ℝ F (y, r) (0, 1) := by
    simpa [Function.comp_def] using hFpath.deriv
  have hLone : L 1 = fderiv ℝ F (y, r) (0, 1) := by
    change (fderiv ℝ F (y, r))
      (ContinuousLinearMap.inr ℝ ℂ ℝ 1) = _
    simp
  have hcurve : HasDerivAt (fun s : ℝ ↦ s • y) y r := by
    simpa using (hasDerivAt_id r).smul_const y
  have hlevelComp := hlevelAt.differentiableAt (by norm_num) |>.hasFDerivAt
    |>.comp_hasDerivAt r hcurve
  have hlevelPathDerivative : deriv (fun s : ℝ ↦ F (y, s)) r =
      fderiv ℝ (saddleRescaledSphereLevel ε) x y := by
    simpa [F, G, x, Function.comp_def] using hlevelComp.deriv
  have hLpositive : 0 < L 1 := by
    rw [hLone, ← hpathDerivative, hlevelPathDerivative]
    exact hradial ε hε hεrad' y hy r hr
  have hLformula (a : ℝ) : L a = a * L 1 := by
    simpa using L.map_smul a (1 : ℝ)
  have hLne : L 1 ≠ 0 := ne_of_gt hLpositive
  have hLinvert : L.IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · apply ContinuousLinearMap.ext
      intro a
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [hLformula]
      field_simp [hLne]
    · apply ContinuousLinearMap.ext
      intro a
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [hLformula a]
      field_simp [hLne]
  have horder : (∞ : ℕ∞ω) ≠ 0 := by norm_num
  let ψ : ℂ → ℝ := hF.implicitFunction horder hLinvert
  have hψroot : ψ y = r := hF.implicitFunction_apply_self horder hLinvert
  have hψsmooth : ContDiffAt ℝ ∞ ψ y :=
    hF.contDiffAt_implicitFunction horder hLinvert
  have hlevelAtRoot : ContDiffAt ℝ 2 (saddleRescaledSphereLevel ε)
      (ψ y • y) := by
    rw [hψroot]
    simpa [x] using hlevelAt.of_le (by norm_num)
  have hlevel : ∀ᶠ v in 𝓝 y, F (v, ψ v) = 1 := by
    filter_upwards [hF.eventually_apply_implicitFunction horder hLinvert] with v hv
    simpa [hFvalue] using hv
  have hψrange : ∀ᶠ v in 𝓝 y, ψ v ∈ Ioo (1 / 2) (3 / 2) :=
    hψsmooth.continuousAt (isOpen_Ioo.mem_nhds (by rw [hψroot]; exact hr))
  have hQcont : ContinuousAt (fun v : ℂ ↦ ε • (ψ v • v)) y := by
    have hψcont : ContinuousAt ψ y := hψsmooth.continuousAt
    have hinner : ContinuousAt (fun v : ℂ ↦ ψ v • v) y :=
      hψcont.smul continuousAt_id
    convert hinner.const_smul ε using 1
  have htargetBase : ε • (ψ y • y) ∈ saddleHorizontalChart.target := by
    rw [hψroot]
    exact htarget
  have htargetNear : ∀ᶠ v in 𝓝 y,
      ε • (ψ v • v) ∈ saddleHorizontalChart.target :=
    hQcont (saddleHorizontalChart.open_target.mem_nhds htargetBase)
  have hlevelNear : ∀ᶠ v in 𝓝 y,
      saddleRescaledSphereLevel ε (ψ v • v) = 1 := by
    filter_upwards [hlevel] with v hv
    simpa [F, G] using hv
  have hsphere : ∀ᶠ v in 𝓝 y,
      ‖ε • (ψ v • v)‖ ^ 2 +
        saddleGraphHeight (ε • (ψ v • v)) ^ 2 = ε ^ 2 := by
    filter_upwards [hlevelNear] with v hv
    exact (saddleGraphSphere_rescaled_level_equation hε (ψ v • v)).2 hv
  refine ⟨ψ, hψroot, hψsmooth, hlevelAtRoot, hlevelNear, ?_, ?_, ?_⟩
  · filter_upwards [hψrange, htargetNear, hsphere] with v hvr hqv hsv
    intro hv
    obtain ⟨r₀, _hr₀, hunique⟩ := hroot ε hε hεroot' v hv
    have hψeq : ψ v = r₀ := hunique (ψ v) ⟨hvr, hqv, hsv⟩
    refine ⟨hvr, hqv, hsv, ?_⟩
    intro s hs hqs hssphere
    have hseq := hunique s ⟨hs, hqs, hssphere⟩
    exact hseq.trans hψeq.symm
  · intro v
    have hψderiv : fderiv ℝ ψ y =
        -(L.inverse ∘L (fderiv ℝ F (y, r) ∘L
          ContinuousLinearMap.inl ℝ ℂ ℝ)) := by
      simpa [ψ, L] using
        (hF.hasStrictFDerivAt_implicitFunction horder hLinvert).hasFDerivAt.fderiv
    have hψv : fderiv ℝ ψ y v =
        -L.inverse (fderiv ℝ F (y, r) (v, 0)) := by
      have h := congrArg (fun T : ℂ →L[ℝ] ℝ ↦ T v) hψderiv
      simpa using h
    have hxnorm : ‖x‖ = r := by
      change ‖r • y‖ = r
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, hy]
      ring
    have hxle2 : ‖x‖ ≤ 2 := by rw [hxnorm]; linarith [hr.2]
    have hdefectAt := hdefect ε x hε hεc1' hxle2
    have hdefectNorm : ‖fderiv ℝ (saddleRescaledSphereDefect ε) x‖ ≤
        K * ε ^ 2 := hdefectAt.2
    have hdefectDirection (u : ℂ) :
        |fderiv ℝ (saddleRescaledSphereDefect ε) x u| ≤
          K * ε ^ 2 * ‖u‖ := by
      calc
        |fderiv ℝ (saddleRescaledSphereDefect ε) x u| =
            ‖fderiv ℝ (saddleRescaledSphereDefect ε) x u‖ :=
              (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (saddleRescaledSphereDefect ε) x‖ * ‖u‖ :=
          (fderiv ℝ (saddleRescaledSphereDefect ε) x).le_opNorm u
        _ ≤ K * ε ^ 2 * ‖u‖ :=
          mul_le_mul_of_nonneg_right hdefectNorm (norm_nonneg u)
    have hnormDiff : DifferentiableAt ℝ (fun z : ℂ ↦ ‖z‖ ^ 2) x :=
      (hasStrictFDerivAt_norm_sq x).differentiableAt
    have hdefectDiff : DifferentiableAt ℝ (saddleRescaledSphereDefect ε) x :=
      hdefectCinf.differentiableAt (by norm_num)
    have hlevelDeriv : fderiv ℝ (saddleRescaledSphereLevel ε) x =
        fderiv ℝ (fun z : ℂ ↦ ‖z‖ ^ 2) x +
          fderiv ℝ (saddleRescaledSphereDefect ε) x := by
      change fderiv ℝ (fun z : ℂ ↦ ‖z‖ ^ 2 +
        saddleRescaledSphereDefect ε z) x = _
      exact fderiv_add hnormDiff hdefectDiff
    have hcircle (u : ℂ) :
        fderiv ℝ (fun z : ℂ ↦ ‖z‖ ^ 2) x u = 2 * ⟪x, u⟫_ℝ := by
      rw [fderiv_norm_sq_apply]
      simp only [smul_apply, innerSL_apply_apply]
      ring
    have hlevelFormula (u : ℂ) :
        fderiv ℝ (saddleRescaledSphereLevel ε) x u =
          2 * ⟪x, u⟫_ℝ +
            fderiv ℝ (saddleRescaledSphereDefect ε) x u := by
      have h := congrArg (fun T : ℂ →L[ℝ] ℝ ↦ T u) hlevelDeriv
      simpa only [add_apply, hcircle] using h
    have hεsq : ε ^ 2 ≤ 1 := by nlinarith [sq_nonneg (ε - 1)]
    have hxupper : ‖x‖ ≤ 3 / 2 := by rw [hxnorm]; exact hr.2.le
    have hlevelGradient (u : ℂ) :
        |fderiv ℝ (saddleRescaledSphereLevel ε) x u| ≤
          (3 + K) * ‖u‖ := by
      rw [hlevelFormula]
      calc
        |2 * ⟪x, u⟫_ℝ +
            fderiv ℝ (saddleRescaledSphereDefect ε) x u|
            ≤ |2 * ⟪x, u⟫_ℝ| +
                |fderiv ℝ (saddleRescaledSphereDefect ε) x u| := abs_add_le _ _
        _ ≤ 2 * ‖x‖ * ‖u‖ + K * ε ^ 2 * ‖u‖ := by
          have hi := abs_real_inner_le_norm x u
          have hd := hdefectDirection u
          have hfirst : |2 * ⟪x, u⟫_ℝ| ≤ 2 * (‖x‖ * ‖u‖) := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            exact mul_le_mul_of_nonneg_left hi (by norm_num)
          calc
            |2 * ⟪x, u⟫_ℝ| +
                |fderiv ℝ (saddleRescaledSphereDefect ε) x u|
                ≤ 2 * (‖x‖ * ‖u‖) + K * ε ^ 2 * ‖u‖ :=
                  add_le_add hfirst hd
            _ = 2 * ‖x‖ * ‖u‖ + K * ε ^ 2 * ‖u‖ := by ring
        _ ≤ (3 + K) * ‖u‖ := by
          have hfirst := mul_le_mul_of_nonneg_right hxupper (norm_nonneg u)
          have hsecond : K * ε ^ 2 * ‖u‖ ≤ K * ‖u‖ := by
            calc
              K * ε ^ 2 * ‖u‖ = K * (ε ^ 2 * ‖u‖) := by ring
              _ ≤ K * (1 * ‖u‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hεsq (norm_nonneg u)) hK.le
              _ = K * ‖u‖ := by ring
          nlinarith
    have hline : HasDerivAt (fun s : ℝ ↦ (y + s • v, r)) (v, 0) 0 := by
      have hfirst : HasDerivAt (fun s : ℝ ↦ y + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
      simpa using hfirst.prodMk (hasDerivAt_const (0 : ℝ) r)
    have hFcurve : HasDerivAt (fun s : ℝ ↦ F (y + s • v, r))
        (fderiv ℝ F (y, r) (v, 0)) 0 := by
      have hFbase : DifferentiableAt ℝ F (y + (0 : ℝ) • v, r) := by
        simpa using hFdiff
      have hcomp := hFbase.hasFDerivAt.comp_hasDerivAt 0 hline
      have hfun : (fun s : ℝ ↦ F (y + s • v, r)) =
          F ∘ (fun s : ℝ ↦ (y + s • v, r)) := rfl
      rw [show (y + (0 : ℝ) • v, r) = (y, r) by simp] at hcomp
      exact hcomp.congr_of_eventuallyEq hfun.eventuallyEq
    have hcurve : HasDerivAt (fun s : ℝ ↦ r • (y + s • v)) (r • v) 0 := by
      have hbase := ((hasDerivAt_id (0 : ℝ)).smul_const (r • v)).const_add (r • y)
      have hfun : (fun s : ℝ ↦ r • (y + s • v)) =
          fun s : ℝ ↦ r • y + s • (r • v) := by
        funext s
        calc
          r • (y + s • v) = r • y + (r * s) • v := by rw [smul_add, smul_smul]
          _ = r • y + (s * r) • v := by rw [mul_comm r s]
          _ = r • y + s • (r • v) := by rw [smul_smul]
      have hbase' : HasDerivAt (fun s : ℝ ↦ r • y + s • (r • v)) (r • v) 0 := by
        simpa using hbase
      exact hbase'.congr_of_eventuallyEq hfun.eventuallyEq
    have hlevelBase : DifferentiableAt ℝ (saddleRescaledSphereLevel ε)
        (r • (y + (0 : ℝ) • v)) := by
      simpa [x] using hlevelAt.differentiableAt (by norm_num)
    have hlevelCurve : HasDerivAt
        (fun s : ℝ ↦ saddleRescaledSphereLevel ε (r • (y + s • v)))
        (fderiv ℝ (saddleRescaledSphereLevel ε) x (r • v)) 0 := by
      have hcomp := hlevelBase.hasFDerivAt.comp_hasDerivAt 0 hcurve
      have hfun : (fun s : ℝ ↦ saddleRescaledSphereLevel ε (r • (y + s • v))) =
          saddleRescaledSphereLevel ε ∘ (fun s : ℝ ↦ r • (y + s • v)) := rfl
      rw [show r • (y + (0 : ℝ) • v) = x by simp [x]] at hcomp
      exact hcomp.congr_of_eventuallyEq hfun.eventuallyEq
    have hpathEq : (fun s : ℝ ↦ F (y + s • v, r)) =
        fun s ↦ saddleRescaledSphereLevel ε (r • (y + s • v)) := by
      funext s
      rfl
    have hFdirection : fderiv ℝ F (y, r) (v, 0) =
        fderiv ℝ (saddleRescaledSphereLevel ε) x (r • v) := by
      calc
        fderiv ℝ F (y, r) (v, 0) = deriv (fun s : ℝ ↦ F (y + s • v, r)) 0 :=
          hFcurve.deriv.symm
        _ = deriv (fun s : ℝ ↦
            saddleRescaledSphereLevel ε (r • (y + s • v))) 0 :=
          congrArg (fun g : ℝ → ℝ ↦ deriv g 0) hpathEq
        _ = fderiv ℝ (saddleRescaledSphereLevel ε) x (r • v) := by
          simpa [x] using hlevelCurve.deriv
    have hrwNorm : ‖r • v‖ = r * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos]
    have hFdirectionBound :
        |fderiv ℝ F (y, r) (v, 0)| ≤
          (3 + K) * (3 / 2 : ℝ) * ‖v‖ := by
      rw [hFdirection]
      calc
        |fderiv ℝ (saddleRescaledSphereLevel ε) x (r • v)| ≤
            (3 + K) * ‖r • v‖ := hlevelGradient (r • v)
        _ = (3 + K) * (r * ‖v‖) := by rw [hrwNorm]
        _ ≤ (3 + K) * ((3 / 2 : ℝ) * ‖v‖) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hr.2.le (norm_nonneg v)) (by positivity)
        _ = (3 + K) * (3 / 2 : ℝ) * ‖v‖ := by ring
    have hradialFormula :
        fderiv ℝ (saddleRescaledSphereLevel ε) x y =
          2 * r + fderiv ℝ (saddleRescaledSphereDefect ε) x y := by
      have hcircleRad :
          fderiv ℝ (fun z : ℂ ↦ ‖z‖ ^ 2) x y = 2 * r := by
        rw [fderiv_norm_sq_apply]
        simp only [smul_apply, innerSL_apply_apply]
        rw [show x = r • y by rfl, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hy]
        ring
      have h := congrArg (fun T : ℂ →L[ℝ] ℝ ↦ T y) hlevelDeriv
      simpa only [add_apply, hcircleRad] using h
    have hdefectRadial :
        |fderiv ℝ (saddleRescaledSphereDefect ε) x y| ≤ K * ε ^ 2 := by
      have h := hdefectDirection y
      simpa [hy] using h
    have hKε : K * ε < 1 / 2 := by
      calc
        K * ε < K * (1 / (2 * K)) := mul_lt_mul_of_pos_left hεinv hK
        _ = 1 / 2 := by field_simp [ne_of_gt hK]
    have hεsqle : ε ^ 2 ≤ ε := by
      nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hεone.le)]
    have hKεsq : K * ε ^ 2 < 1 / 2 := by
      calc
        K * ε ^ 2 ≤ K * ε := mul_le_mul_of_nonneg_left hεsqle hK.le
        _ < 1 / 2 := hKε
    have hLradial : 1 / 2 < L 1 := by
      have hradialEq : L 1 =
          2 * r + fderiv ℝ (saddleRescaledSphereDefect ε) x y := by
        calc
          L 1 = fderiv ℝ F (y, r) (0, 1) := hLone
          _ = deriv (fun s : ℝ ↦ F (y, s)) r := hpathDerivative.symm
          _ = fderiv ℝ (saddleRescaledSphereLevel ε) x y := hlevelPathDerivative
          _ = 2 * r + fderiv ℝ (saddleRescaledSphereDefect ε) x y := hradialFormula
      rw [hradialEq]
      have hdefectLower := (abs_le.mp hdefectRadial).1
      nlinarith [hr.1, hKεsq]
    have hLradialPos : 0 < L 1 := lt_trans (by norm_num) hLradial
    have hLinverse (b : ℝ) : L.inverse b = (L 1)⁻¹ * b := by
      apply (hLinvert.inverse_apply_eq (x := (L 1)⁻¹ * b) (y := b)).2
      rw [hLformula]
      field_simp [ne_of_gt hLradialPos]
    have hLinverseBound : (L 1)⁻¹ ≤ 2 := by
      have hinv :=
        (inv_le_inv₀ hLradialPos (by norm_num : (0 : ℝ) < 1 / 2)).2 hLradial.le
      norm_num at hinv ⊢
      exact hinv
    calc
      |fderiv ℝ ψ y v| = (L 1)⁻¹ *
          |fderiv ℝ F (y, r) (v, 0)| := by
        rw [hψv, hLinverse, abs_neg, abs_mul,
          abs_of_pos (inv_pos.2 hLradialPos)]
      _ ≤ 2 * ((3 + K) * (3 / 2 : ℝ) * ‖v‖) := by
        exact mul_le_mul hLinverseBound hFdirectionBound
          (abs_nonneg _) (by norm_num)
      _ = 3 * (3 + K) * ‖v‖ := by ring
  · intro w horth
    have hxnorm : ‖x‖ = r := by
      change ‖r • y‖ = r
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, hy]
      ring
    have hxle2 : ‖x‖ ≤ 2 := by rw [hxnorm]; linarith [hr.2]
    have hdefectAt := hdefect ε x hε hεc1' hxle2
    have hdefectNorm : ‖fderiv ℝ (saddleRescaledSphereDefect ε) x‖ ≤
        K * ε ^ 2 := hdefectAt.2
    have hnormDiff : DifferentiableAt ℝ (fun z : ℂ ↦ ‖z‖ ^ 2) x :=
      (hasStrictFDerivAt_norm_sq x).differentiableAt
    have hdefectDiff : DifferentiableAt ℝ (saddleRescaledSphereDefect ε) x :=
      hdefectCinf.differentiableAt (by norm_num)
    have hlevelDeriv : fderiv ℝ (saddleRescaledSphereLevel ε) x =
        fderiv ℝ (fun z : ℂ ↦ ‖z‖ ^ 2) x +
          fderiv ℝ (saddleRescaledSphereDefect ε) x := by
      change fderiv ℝ (fun z : ℂ ↦ ‖z‖ ^ 2 +
        saddleRescaledSphereDefect ε z) x = _
      exact fderiv_add hnormDiff hdefectDiff
    have hcircleRad : fderiv ℝ (fun z : ℂ ↦ ‖z‖ ^ 2) x y = 2 * r := by
      rw [fderiv_norm_sq_apply]
      simp only [smul_apply, innerSL_apply_apply]
      rw [show x = r • y by rfl, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hy]
      ring
    have hradialFormula :
        fderiv ℝ (saddleRescaledSphereLevel ε) x y =
          2 * r + fderiv ℝ (saddleRescaledSphereDefect ε) x y := by
      have h := congrArg (fun T : ℂ →L[ℝ] ℝ ↦ T y) hlevelDeriv
      simpa only [add_apply, hcircleRad] using h
    have hdefectRadial :
        |fderiv ℝ (saddleRescaledSphereDefect ε) x y| ≤ K * ε ^ 2 := by
      calc
        |fderiv ℝ (saddleRescaledSphereDefect ε) x y| =
            ‖fderiv ℝ (saddleRescaledSphereDefect ε) x y‖ :=
              (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (saddleRescaledSphereDefect ε) x‖ * ‖y‖ :=
              (fderiv ℝ (saddleRescaledSphereDefect ε) x).le_opNorm y
        _ ≤ (K * ε ^ 2) * 1 := by
              simpa [hy] using mul_le_mul_of_nonneg_right hdefectNorm (norm_nonneg y)
        _ = K * ε ^ 2 := by ring
    have hKε : K * ε < 1 / 2 := by
      calc
        K * ε < K * (1 / (2 * K)) := mul_lt_mul_of_pos_left hεinv hK
        _ = 1 / 2 := by field_simp [ne_of_gt hK]
    have hεsqle : ε ^ 2 ≤ ε := by
      nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hεone.le)]
    have hKεsq : K * ε ^ 2 < 1 / 2 := by
      calc
        K * ε ^ 2 ≤ K * ε := mul_le_mul_of_nonneg_left hεsqle hK.le
        _ < 1 / 2 := hKε
    have hLradial : 1 / 2 < L 1 := by
      have hradialEq : L 1 =
          2 * r + fderiv ℝ (saddleRescaledSphereDefect ε) x y := by
        calc
          L 1 = fderiv ℝ F (y, r) (0, 1) := hLone
          _ = deriv (fun s : ℝ ↦ F (y, s)) r := hpathDerivative.symm
          _ = fderiv ℝ (saddleRescaledSphereLevel ε) x y := hlevelPathDerivative
          _ = 2 * r + fderiv ℝ (saddleRescaledSphereDefect ε) x y := hradialFormula
      rw [hradialEq]
      have hdefectRadialLower := (abs_le.mp hdefectRadial).1
      nlinarith [hr.1, hKεsq]
    have hline : HasDerivAt (fun s : ℝ ↦ (y + s • w, r)) (w, 0) 0 := by
      have hfirst : HasDerivAt (fun s : ℝ ↦ y + s • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
      simpa using hfirst.prodMk (hasDerivAt_const (0 : ℝ) r)
    have hFcurve : HasDerivAt (fun s : ℝ ↦ F (y + s • w, r))
        (fderiv ℝ F (y, r) (w, 0)) 0 := by
      have hFbase : DifferentiableAt ℝ F (y + (0 : ℝ) • w, r) := by
        simpa using hFdiff
      have hcomp := hFbase.hasFDerivAt.comp_hasDerivAt 0 hline
      have hfun : (fun s : ℝ ↦ F (y + s • w, r)) =
          F ∘ (fun s : ℝ ↦ (y + s • w, r)) := rfl
      rw [show (y + (0 : ℝ) • w, r) = (y, r) by simp] at hcomp
      exact hcomp.congr_of_eventuallyEq hfun.eventuallyEq
    have hcurve : HasDerivAt (fun s : ℝ ↦ r • (y + s • w)) (r • w) 0 := by
      have hbase := ((hasDerivAt_id (0 : ℝ)).smul_const (r • w)).const_add (r • y)
      have hfun : (fun s : ℝ ↦ r • (y + s • w)) =
          fun s : ℝ ↦ r • y + s • (r • w) := by
        funext s
        calc
          r • (y + s • w) = r • y + (r * s) • w := by rw [smul_add, smul_smul]
          _ = r • y + (s * r) • w := by rw [mul_comm r s]
          _ = r • y + s • (r • w) := by rw [smul_smul]
      have hbase' : HasDerivAt (fun s : ℝ ↦ r • y + s • (r • w)) (r • w) 0 := by
        simpa using hbase
      exact hbase'.congr_of_eventuallyEq hfun.eventuallyEq
    have hlevelBase : DifferentiableAt ℝ (saddleRescaledSphereLevel ε)
        (r • (y + (0 : ℝ) • w)) := by
      simpa [x] using hlevelAt.differentiableAt (by norm_num)
    have hlevelCurve : HasDerivAt
        (fun s : ℝ ↦ saddleRescaledSphereLevel ε (r • (y + s • w)))
        (fderiv ℝ (saddleRescaledSphereLevel ε) x (r • w)) 0 := by
      have hcomp := hlevelBase.hasFDerivAt.comp_hasDerivAt 0 hcurve
      have hfun : (fun s : ℝ ↦ saddleRescaledSphereLevel ε (r • (y + s • w))) =
          saddleRescaledSphereLevel ε ∘ (fun s : ℝ ↦ r • (y + s • w)) := rfl
      rw [show r • (y + (0 : ℝ) • w) = x by simp [x]] at hcomp
      exact hcomp.congr_of_eventuallyEq hfun.eventuallyEq
    have hpathEq : (fun s : ℝ ↦ F (y + s • w, r)) =
        fun s ↦ saddleRescaledSphereLevel ε (r • (y + s • w)) := by
      funext s
      rfl
    have hB : fderiv ℝ F (y, r) (w, 0) =
        fderiv ℝ (saddleRescaledSphereLevel ε) x (r • w) := by
      calc
        fderiv ℝ F (y, r) (w, 0) = deriv (fun s : ℝ ↦ F (y + s • w, r)) 0 :=
          hFcurve.deriv.symm
        _ = deriv (fun s : ℝ ↦ saddleRescaledSphereLevel ε (r • (y + s • w))) 0 :=
          congrArg (fun g : ℝ → ℝ ↦ deriv g 0) hpathEq
        _ = fderiv ℝ (saddleRescaledSphereLevel ε) x (r • w) := by
          simpa [x] using hlevelCurve.deriv
    have hcircleTang :
        fderiv ℝ (fun z : ℂ ↦ ‖z‖ ^ 2) x (r • w) = 0 := by
      rw [fderiv_norm_sq_apply]
      simp only [smul_apply, innerSL_apply_apply]
      rw [show x = r • y by rfl, real_inner_smul_left,
        real_inner_smul_right, horth]
      simp
    have hderivTang :
        fderiv ℝ (saddleRescaledSphereLevel ε) x (r • w) =
          fderiv ℝ (saddleRescaledSphereDefect ε) x (r • w) := by
      have h := congrArg (fun T : ℂ →L[ℝ] ℝ ↦ T (r • w)) hlevelDeriv
      simpa only [add_apply, hcircleTang, zero_add] using h
    have hrpos : 0 < r := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hr.1
    have hrwNorm : ‖r • w‖ = r * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos]
    have hBbound :
        |fderiv ℝ F (y, r) (w, 0)| ≤ 2 * K * ε ^ 2 * ‖w‖ := by
      have hdefectDirection := calc
        |fderiv ℝ (saddleRescaledSphereDefect ε) x (r • w)| =
            ‖fderiv ℝ (saddleRescaledSphereDefect ε) x (r • w)‖ :=
              Real.norm_eq_abs _
        _ ≤ ‖fderiv ℝ (saddleRescaledSphereDefect ε) x‖ * ‖r • w‖ :=
              (fderiv ℝ (saddleRescaledSphereDefect ε) x).le_opNorm (r • w)
        _ ≤ (K * ε ^ 2) * (r * ‖w‖) := by
              rw [hrwNorm]
              exact mul_le_mul_of_nonneg_right hdefectNorm
                (mul_nonneg hrpos.le (norm_nonneg w))
        _ ≤ 2 * K * ε ^ 2 * ‖w‖ := by
              have hrle2 : r ≤ 2 := le_trans hr.2.le (by norm_num)
              calc
                (K * ε ^ 2) * (r * ‖w‖) = ((K * ε ^ 2) * r) * ‖w‖ := by ring
                _ ≤ ((K * ε ^ 2) * 2) * ‖w‖ := by
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hrle2 (by positivity)) (norm_nonneg w)
                _ = 2 * K * ε ^ 2 * ‖w‖ := by ring
      calc
        |fderiv ℝ F (y, r) (w, 0)| =
            |fderiv ℝ (saddleRescaledSphereLevel ε) x (r • w)| := by rw [hB]
        _ = |fderiv ℝ (saddleRescaledSphereDefect ε) x (r • w)| := by
              rw [hderivTang]
        _ ≤ 2 * K * ε ^ 2 * ‖w‖ := hdefectDirection
    have hψderiv : fderiv ℝ ψ y =
        -(L.inverse ∘L (fderiv ℝ F (y, r) ∘L
          ContinuousLinearMap.inl ℝ ℂ ℝ)) := by
      simpa [ψ, L] using
        (hF.hasStrictFDerivAt_implicitFunction horder hLinvert).hasFDerivAt.fderiv
    have hψw : fderiv ℝ ψ y w =
        -L.inverse (fderiv ℝ F (y, r) (w, 0)) := by
      have h := congrArg (fun T : ℂ →L[ℝ] ℝ ↦ T w) hψderiv
      simpa using h
    have hLne : L 1 ≠ 0 := ne_of_gt (lt_trans (by norm_num) hLradial)
    have hLinverse (b : ℝ) : L.inverse b = (L 1)⁻¹ * b := by
      apply (hLinvert.inverse_apply_eq (x := (L 1)⁻¹ * b) (y := b)).2
      rw [hLformula]
      field_simp [hLne]
    have hLradialPos : 0 < L 1 := lt_trans (by norm_num) hLradial
    have hLinverseBound : (L 1)⁻¹ ≤ 2 := by
      have hinv := (inv_le_inv₀ hLradialPos (by norm_num : (0 : ℝ) < 1 / 2)).2
        hLradial.le
      norm_num at hinv ⊢
      exact hinv
    calc
      |fderiv ℝ ψ y w| = (L 1)⁻¹ *
        |fderiv ℝ F (y, r) (w, 0)| := by
          rw [hψw, hLinverse, abs_neg, abs_mul,
            abs_of_pos (inv_pos.2 hLradialPos)]
      _ ≤ 2 * (2 * K * ε ^ 2 * ‖w‖) :=
            mul_le_mul hLinverseBound hBbound (abs_nonneg _) (by norm_num)
      _ = 4 * K * ε ^ 2 * ‖w‖ := by ring

end SteklovLean.Costa
