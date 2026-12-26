module

public import SteklovLean.Costa.SaddleRescaledBoundaryGlobalC3

@[expose] public section

set_option maxHeartbeats 2000000

/-! Third-order angular control after transporting the actual Costa
graph-sphere boundary to its article conformal coordinate. -/

noncomputable section
namespace SteklovLean.Costa

open Filter Metric Set
open scoped Topology ContDiff

lemma iteratedDeriv_one_smul_curve_explicit
    (f : ℝ → ℝ) (g : ℝ → ℂ) (t : ℝ)
    (hf : ContDiffAt ℝ 1 f t) (hg : ContDiffAt ℝ 1 g t) :
    deriv (fun s : ℝ ↦ f s • g s) t =
      deriv f t • g t + f t • deriv g t := by
  have hwithin := iteratedDerivWithin_smul
    (hx := Set.mem_univ t) (h := uniqueDiffOn_univ)
    (n := 1) (f := f) (g := g)
    hf.contDiffWithinAt hg.contDiffWithinAt
  rw [iteratedDerivWithin_univ, iteratedDeriv_one] at hwithin
  have hsimp := hwithin
  simp [Finset.sum_range_succ, Nat.choose, iteratedDeriv_succ'] at hsimp
  calc
    _ = f t • deriv g t + deriv f t • g t := hsimp
    _ = _ := by abel

lemma saddleHorizontalInverse_third_iteratedFDeriv_locally_bounded :
    ∃ K > 0, ∃ δ > 0, ∀ q : ℂ, q ∈ Metric.ball 0 δ →
      ‖iteratedFDeriv ℝ 3 (saddleHorizontalChart.symm : ℂ → ℂ) q‖ ≤ K := by
  let H : ℂ → _ :=
    iteratedFDeriv ℝ 3 (saddleHorizontalChart.symm : ℂ → ℂ)
  have hsmooth : ContDiffAt ℝ 3
      (saddleHorizontalChart.symm : ℂ → ℂ) 0 :=
    analyticAt_saddleHorizontalInverse_real.contDiffAt
  have hcont : ContinuousAt H 0 := by
    exact hsmooth.continuousAt_iteratedFDeriv le_rfl
  have hnorm : ContinuousAt (fun q : ℂ ↦ ‖H q‖) 0 := hcont.norm
  have hnear := hnorm.eventually (gt_mem_nhds (lt_add_one ‖H 0‖))
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine ⟨‖H 0‖ + 1, by positivity, δ, hδ, ?_⟩
  intro q hq
  exact (hbound q hq).le

/-- The third angular derivative of the actual boundary in the article
conformal coordinate differs from the unit circle's third derivative by
`O(epsilon^2)`. This is obtained by composing the actual radial root with the
actual analytic inverse horizontal chart and retaining its first three
derivatives in the chain rule. The same root's rescaled vertical graph
coordinate has third derivative `O(epsilon)`. -/
theorem saddleRescaledSphereLevel_global_article_boundary_third_derivative_estimate :
    ∃ K > 0, ∃ Kvertical > 0, ∃ ε₀ > 0,
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
          (∀ t : ℝ,
            saddleRescaledBoundaryArticleCoordinate ε radius y
                (t + 2 * Real.pi) =
              saddleRescaledBoundaryArticleCoordinate ε radius y t) ∧
          ∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                  saddleGraphHeight
                    (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
              ‖iteratedDeriv 3
                    (saddleRescaledBoundaryArticleCoordinate ε radius y) t -
                  iteratedDeriv 3 (saddleUnitCircleDirection y) t‖ ≤ K * ε ^ 2 ∧
              |iteratedDeriv 3 (fun s : ℝ ↦
                    saddleRescaledBoundaryVertical ε
                      (radius s • saddleUnitCircleDirection y s)) t| ≤
                Kvertical * ε := by
  obtain ⟨Kvalue, hKvalue, Kradial, hKradial, Ksecond, hKsecond,
      Kthird, hKthird, εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_global_radial_parameter_third_derivative_estimates
  obtain ⟨Cinv, hCinv, δinv, hδinv, hinverseDeriv⟩ :=
    saddleHorizontalInverse_fderiv_quadratic_remainder
  obtain ⟨Chess, hChess, δHess, hδHess, hinverseHess⟩ :=
    saddleHorizontalInverse_hessian_linear_remainder
  obtain ⟨Mthird, hMthird, δthird, hδthird, hinverseThird⟩ :=
    saddleHorizontalInverse_third_iteratedFDeriv_locally_bounded
  have hInvNear : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ),
      AnalyticAt ℝ (saddleHorizontalChart.symm : ℂ → ℂ) q :=
    analyticAt_saddleHorizontalInverse_real.eventually_analyticAt
  obtain ⟨δanalytic, hδanalytic, hInvBall⟩ :=
    Metric.eventually_nhds_iff_ball.mp hInvNear
  obtain ⟨Kheight, hKheight, εheight, hεheight,
      hheight⟩ := saddleGraphHeight_rescaled_finite_iteratedFDeriv_uniform_bound
        3 2 (by norm_num)
  have hGraphNear : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ),
      AnalyticAt ℝ saddleGraphHeight q :=
    analyticAt_saddleGraphHeight.eventually_analyticAt
  obtain ⟨δgraph, hδgraph, hGraphBall⟩ :=
    Metric.eventually_nhds_iff_ball.mp hGraphNear
  let Bfirst : ℝ := Kvalue + Kradial + 2
  let Bsecond : ℝ := Kvalue + 2 * Kradial + Ksecond + 2
  let Ethird : ℝ := Kthird + 3 * Ksecond + 3 * Kradial + Kvalue
  let Bthird : ℝ := Ethird + 2
  let Kcompose : ℝ := Real.pi * Mthird * Bfirst ^ 3 +
      3 * Real.pi * Chess * (3 / 2) * Bfirst * Bsecond +
      Real.pi * Cinv * (3 / 2) ^ 2 * Bthird
  let K : ℝ := Kcompose + Ethird
  let Kvertical : ℝ := Kheight * Bfirst ^ 3 +
      3 * Kheight * Bsecond * Bfirst + Kheight * Bthird
  let εbase : ℝ := min εroot
    (min (δanalytic / 2)
      (min (δinv / 2)
        (min (δHess / 2)
          (min (δthird / 2) 1))))
  let ε₀ : ℝ := min εbase (min εheight (min (δgraph / 2) 1))
  have hK : 0 < K := by
    dsimp [K, Kcompose, Bfirst, Bsecond, Bthird, Ethird]
    positivity
  have hKvertical : 0 < Kvertical := by
    dsimp [Kvertical, Bfirst, Bsecond, Bthird, Ethird]
    positivity
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀, εbase]
    positivity
  refine ⟨K, hK, Kvertical, hKvertical, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεbase : ε < εbase :=
    lt_of_lt_of_le hεsmall (by dsimp [ε₀]; exact min_le_left _ _)
  have hrest0 : ε < min (δanalytic / 2)
      (min (δinv / 2) (min (δHess / 2) (min (δthird / 2) 1))) :=
    lt_of_lt_of_le hεbase (by dsimp [εbase]; exact min_le_right _ _)
  have hεanalytic : ε < δanalytic / 2 :=
    lt_of_lt_of_le hrest0 (min_le_left _ _)
  have hrest1 : ε < min (δinv / 2) (min (δHess / 2) (min (δthird / 2) 1)) :=
    lt_of_lt_of_le hrest0 (min_le_right _ _)
  have hεinv : ε < δinv / 2 :=
    lt_of_lt_of_le hrest1 (min_le_left _ _)
  have hrest2 : ε < min (δHess / 2) (min (δthird / 2) 1) :=
    lt_of_lt_of_le hrest1 (min_le_right _ _)
  have hεhess : ε < δHess / 2 :=
    lt_of_lt_of_le hrest2 (min_le_left _ _)
  have hrest3 : ε < min (δthird / 2) 1 :=
    lt_of_lt_of_le hrest2 (min_le_right _ _)
  have hεthird : ε < δthird / 2 :=
    lt_of_lt_of_le hrest3 (min_le_left _ _)
  have hεone : ε < 1 := lt_of_lt_of_le hrest3 (min_le_right _ _)
  have hεsq : ε ^ 2 ≤ 1 := by nlinarith [hε, hεone]
  have hεroot' : ε < εroot :=
    lt_of_lt_of_le hεbase (by dsimp [εbase]; exact min_le_left _ _)
  have hεheight' : ε < εheight := by
    have hrest := lt_of_lt_of_le hεsmall
      (by dsimp [ε₀]; exact min_le_right _ _)
    exact lt_of_lt_of_le hrest (min_le_left _ _)
  have hεgraph' : ε < δgraph / 2 := by
    have hrest := lt_of_lt_of_le hεsmall
      (by dsimp [ε₀]; exact min_le_right _ _)
    exact lt_of_lt_of_le hrest (min_le_right _ _ |>.trans (min_le_left _ _))
  obtain ⟨radius, hradius, hperiod, hrootSpec⟩ := hroot ε hε hεroot' y hy
  let γ : ℝ → ℂ := saddleUnitCircleDirection y
  let β : ℝ → ℂ := fun t ↦ radius t • γ t
  let q : ℝ → ℂ := fun t ↦ ε • β t
  let article : ℝ → ℂ := saddleRescaledBoundaryArticleCoordinate ε radius y
  let verticalCurve : ℝ → ℝ := fun t ↦
    saddleRescaledBoundaryVertical ε (β t)
  have hγnorm (t : ℝ) : ‖γ t‖ = 1 := by
    simpa [γ] using saddleUnitCircleDirection_norm hy t
  have hγderivNorm (t : ℝ) : ‖deriv γ t‖ = 1 := by
    simpa [γ] using saddleUnitCircleDirection_fderiv_one_norm hy t
  have hγsecond (t : ℝ) : deriv (deriv γ) t = -γ t := by
    simpa [γ] using saddleUnitCircleDirection_second_derivative y t
  have hγsecondFun : deriv (deriv γ) = -γ := by
    funext t
    exact hγsecond t
  have hγthird (t : ℝ) : iteratedDeriv 3 γ t = -deriv γ t := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    rw [iteratedDeriv_one]
    change deriv (deriv (deriv γ)) t = -deriv γ t
    rw [hγsecondFun]
    simp
  have hγthirdNorm (t : ℝ) : ‖iteratedDeriv 3 γ t‖ = 1 := by
    rw [hγthird, norm_neg, hγderivNorm]
  have hγsmooth (t : ℝ) : ContDiffAt ℝ ∞ γ t := by
    change ContDiffAt ℝ ∞
      (fun s : ℝ ↦ Real.cos s • y + Real.sin s • ((Complex.I : ℂ) • y)) t
    fun_prop
  have hβsmooth (t : ℝ) : ContDiffAt ℝ ∞ β t := by
    change ContDiffAt ℝ ∞ (fun s : ℝ ↦ radius s • γ s) t
    exact (contDiff_iff_contDiffAt.mp hradius t).smul (hγsmooth t)
  have hqsmooth (t : ℝ) : ContDiffAt ℝ ∞ q t := by
    change ContDiffAt ℝ ∞ (fun s : ℝ ↦ ε • β s) t
    exact (hβsmooth t).const_smul ε
  have hrootValue (t : ℝ) :
      |radius t - 1| ≤ Kvalue * ε ^ 2 := (hrootSpec t).2.2.2.1
  have hrootFirst (t : ℝ) :
      |deriv radius t| ≤ Kradial * ε ^ 2 := (hrootSpec t).2.2.2.2.1
  have hrootSecond (t : ℝ) :
      |deriv (deriv radius) t| ≤ Ksecond * ε ^ 2 := (hrootSpec t).2.2.2.2.2.1
  have hrootThird (t : ℝ) :
      |iteratedDeriv 3 radius t| ≤ Kthird * ε ^ 2 := (hrootSpec t).2.2.2.2.2.2
  have hnormRadius (t : ℝ) : ‖(radius t : ℂ) - 1‖ = |radius t - 1| := by
    have hcast : (radius t : ℂ) - 1 = ((radius t - 1 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hγfirst (t : ℝ) : ‖deriv γ t‖ = 1 := hγderivNorm t
  have hγsecondNorm (t : ℝ) : ‖deriv (deriv γ) t‖ = 1 := by
    rw [hγsecond, norm_neg, hγnorm]
  have hβfirst (t : ℝ) :
      deriv β t = deriv radius t • γ t + radius t • deriv γ t := by
    simpa [β] using iteratedDeriv_one_smul_curve_explicit radius γ t
      ((contDiff_iff_contDiffAt.mp hradius t).of_le (by norm_num))
      ((hγsmooth t).of_le (by norm_num))
  have hβsecond (t : ℝ) :
      iteratedDeriv 2 β t =
        deriv (deriv radius) t • γ t +
          2 • (deriv radius t • deriv γ t) +
          radius t • deriv (deriv γ) t := by
    simpa [β, γ, iteratedDeriv_succ'] using
      iteratedDeriv_two_smul_curve_explicit radius γ t
        ((contDiff_iff_contDiffAt.mp hradius t).of_le (by norm_num))
        ((hγsmooth t).of_le (by norm_num))
  have hβthird (t : ℝ) :
      iteratedDeriv 3 β t =
        iteratedDeriv 3 radius t • γ t +
          3 • (deriv (deriv radius) t • deriv γ t) +
          3 • (deriv radius t • deriv (deriv γ) t) +
          radius t • iteratedDeriv 3 γ t := by
    simpa [β, γ, iteratedDeriv_succ'] using
      iteratedDeriv_three_smul_curve_explicit radius γ t
        ((contDiff_iff_contDiffAt.mp hradius t).of_le (by norm_num))
        ((hγsmooth t).of_le (by norm_num))
  have hβfirstError (t : ℝ) :
      ‖deriv β t - deriv γ t‖ ≤ (Kradial + Kvalue) * ε ^ 2 := by
    rw [hβfirst]
    have hdecomp : deriv radius t • γ t + radius t • deriv γ t - deriv γ t =
        deriv radius t • γ t + (radius t - 1) • deriv γ t := by
      module
    rw [hdecomp]
    calc
      ‖deriv radius t • γ t + (radius t - 1) • deriv γ t‖ ≤
          ‖deriv radius t • γ t‖ + ‖(radius t - 1) • deriv γ t‖ := norm_add_le _ _
      _ = |deriv radius t| + |radius t - 1| := by
        simp [Real.norm_eq_abs, Complex.norm_real,
          hγnorm t, hγderivNorm t, hnormRadius t]
      _ ≤ (Kradial + Kvalue) * ε ^ 2 := by
        have h := hrootFirst t
        have hv := hrootValue t
        nlinarith [h, hv]
  have hβsecondError (t : ℝ) :
      ‖iteratedDeriv 2 β t - iteratedDeriv 2 γ t‖ ≤
        (Ksecond + 2 * Kradial + Kvalue) * ε ^ 2 := by
    rw [hβsecond]
    have hγsecondIter : iteratedDeriv 2 γ t = deriv (deriv γ) t := by
      simp [iteratedDeriv_succ']
    rw [hγsecondIter]
    have hdecomp :
        deriv (deriv radius) t • γ t +
          2 • (deriv radius t • deriv γ t) +
          radius t • deriv (deriv γ) t - deriv (deriv γ) t =
        deriv (deriv radius) t • γ t +
          2 • (deriv radius t • deriv γ t) +
          (radius t - 1) • deriv (deriv γ) t := by
      module
    rw [hdecomp]
    calc
      _ ≤ (‖deriv (deriv radius) t • γ t‖ +
            ‖2 • (deriv radius t • deriv γ t)‖) +
              ‖(radius t - 1) • deriv (deriv γ) t‖ := by
        calc
          _ ≤ ‖deriv (deriv radius) t • γ t +
                2 • (deriv radius t • deriv γ t)‖ +
                ‖(radius t - 1) • deriv (deriv γ) t‖ := norm_add_le _ _
          _ ≤ _ := by
            have hab := norm_add_le
              (deriv (deriv radius) t • γ t)
              (2 • (deriv radius t • deriv γ t))
            nlinarith [hab]
      _ = |deriv (deriv radius) t| +
          2 * |deriv radius t| + |radius t - 1| := by
        simp [Real.norm_eq_abs, Complex.norm_real,
          hγnorm t, hγderivNorm t, hγsecondNorm t, hnormRadius t]
      _ ≤ (Ksecond + 2 * Kradial + Kvalue) * ε ^ 2 := by
        have hs := hrootSecond t
        have hf := hrootFirst t
        have hv := hrootValue t
        nlinarith [hs, hf, hv]
  have hβthirdError (t : ℝ) :
      ‖iteratedDeriv 3 β t - iteratedDeriv 3 γ t‖ ≤ Ethird * ε ^ 2 := by
    rw [hβthird, hγthird]
    have hdecomp :
        iteratedDeriv 3 radius t • γ t +
          3 • (deriv (deriv radius) t • deriv γ t) +
          3 • (deriv radius t • deriv (deriv γ) t) +
          radius t • (-deriv γ t) - (-deriv γ t) =
        iteratedDeriv 3 radius t • γ t +
          3 • (deriv (deriv radius) t • deriv γ t) +
          3 • (deriv radius t • deriv (deriv γ) t) +
          (radius t - 1) • (-deriv γ t) := by module
    rw [hdecomp]
    calc
      _ ≤ (‖iteratedDeriv 3 radius t • γ t‖ +
            ‖3 • (deriv (deriv radius) t • deriv γ t)‖ +
            ‖3 • (deriv radius t • deriv (deriv γ) t)‖) +
              ‖(radius t - 1) • (-deriv γ t)‖ := by
        calc
          _ ≤ ‖iteratedDeriv 3 radius t • γ t +
                3 • (deriv (deriv radius) t • deriv γ t) +
                3 • (deriv radius t • deriv (deriv γ) t)‖ +
                ‖(radius t - 1) • (-deriv γ t)‖ := norm_add_le _ _
          _ ≤ _ := by
            have hA := norm_add_le
              (iteratedDeriv 3 radius t • γ t)
              (3 • (deriv (deriv radius) t • deriv γ t) +
                3 • (deriv radius t • deriv (deriv γ) t))
            have hB := norm_add_le
              (3 • (deriv (deriv radius) t • deriv γ t))
              (3 • (deriv radius t • deriv (deriv γ) t))
            have hB' :
                ‖3 • (deriv (deriv radius) t • deriv γ t) +
                    3 • (deriv radius t • deriv (deriv γ) t)‖ ≤
                  ‖3 • (deriv (deriv radius) t • deriv γ t)‖ +
                    ‖3 • (deriv radius t • deriv (deriv γ) t)‖ := hB
            have hA' :
                ‖iteratedDeriv 3 radius t • γ t +
                    3 • (deriv (deriv radius) t • deriv γ t) +
                    3 • (deriv radius t • deriv (deriv γ) t)‖ ≤
                  ‖iteratedDeriv 3 radius t • γ t‖ +
                    ‖3 • (deriv (deriv radius) t • deriv γ t)‖ +
                    ‖3 • (deriv radius t • deriv (deriv γ) t)‖ := by
              calc
                _ = ‖iteratedDeriv 3 radius t • γ t +
                      (3 • (deriv (deriv radius) t • deriv γ t) +
                        3 • (deriv radius t • deriv (deriv γ) t))‖ := by
                  congr 1
                  abel
                _ ≤ ‖iteratedDeriv 3 radius t • γ t‖ +
                    ‖3 • (deriv (deriv radius) t • deriv γ t) +
                      3 • (deriv radius t • deriv (deriv γ) t)‖ := hA
                _ ≤ _ := by nlinarith [hB']
            nlinarith [hA']
      _ = |iteratedDeriv 3 radius t| +
          3 * |deriv (deriv radius) t| +
          3 * |deriv radius t| + |radius t - 1| := by
        simp [Real.norm_eq_abs, Complex.norm_real,
          hγnorm t, hγderivNorm t, hγsecondNorm t, hnormRadius t, norm_neg]
      _ ≤ Ethird * ε ^ 2 := by
        have h3 := hrootThird t
        have h2 := hrootSecond t
        have h1 := hrootFirst t
        have hv := hrootValue t
        dsimp [Ethird]
        nlinarith [h3, h2, h1, hv]
  have hβfirstBound (t : ℝ) : ‖deriv β t‖ ≤ Bfirst := by
    have htri : ‖deriv β t‖ ≤ ‖deriv β t - deriv γ t‖ + ‖deriv γ t‖ := by
      calc
        _ = ‖(deriv β t - deriv γ t) + deriv γ t‖ := by congr 1; module
        _ ≤ _ := norm_add_le _ _
    dsimp [Bfirst]
    nlinarith [htri, hβfirstError t, hγderivNorm t, hεsq]
  have hβsecondBound (t : ℝ) : ‖iteratedDeriv 2 β t‖ ≤ Bsecond := by
    have htri : ‖iteratedDeriv 2 β t‖ ≤
        ‖iteratedDeriv 2 β t - iteratedDeriv 2 γ t‖ +
          ‖iteratedDeriv 2 γ t‖ := by
      calc
        _ = ‖(iteratedDeriv 2 β t - iteratedDeriv 2 γ t) +
              iteratedDeriv 2 γ t‖ := by congr 1; module
        _ ≤ _ := norm_add_le _ _
    have hγ2norm : ‖iteratedDeriv 2 γ t‖ = 1 := by
      rw [show iteratedDeriv 2 γ t = deriv (deriv γ) t by simp [iteratedDeriv_succ'],
        hγsecondNorm]
    dsimp [Bsecond]
    nlinarith [htri, hβsecondError t, hγ2norm, hεsq]
  have hβthirdBound (t : ℝ) : ‖iteratedDeriv 3 β t‖ ≤ Bthird := by
    have htri : ‖iteratedDeriv 3 β t‖ ≤
        ‖iteratedDeriv 3 β t - iteratedDeriv 3 γ t‖ +
          ‖iteratedDeriv 3 γ t‖ := by
      calc
        _ = ‖(iteratedDeriv 3 β t - iteratedDeriv 3 γ t) +
              iteratedDeriv 3 γ t‖ := by congr 1; module
        _ ≤ _ := norm_add_le _ _
    dsimp [Bthird]
    nlinarith [htri, hβthirdError t, hγthirdNorm t, hεsq]
  have hβnorm (t : ℝ) : ‖β t‖ ≤ 2 := by
    have hrpos : 0 < radius t := lt_trans (by norm_num) (hrootSpec t).1.1
    have hrupper : radius t < (3 / 2 : ℝ) := (hrootSpec t).1.2
    rw [show β t = radius t • γ t by rfl, norm_smul,
      Real.norm_eq_abs, abs_of_pos hrpos, hγnorm]
    nlinarith [hrupper]
  have hverticalAt (t : ℝ) :
      ContDiffAt ℝ 3 (saddleRescaledBoundaryVertical ε) (β t) := by
    have hrpos : 0 < radius t := lt_trans (by norm_num) (hrootSpec t).1.1
    have hrupper : radius t < (3 / 2 : ℝ) := (hrootSpec t).1.2
    have hqnormVertical : ‖ε • β t‖ = ε * radius t := by
      rw [show β t = radius t • γ t by rfl,
        norm_smul, Real.norm_eq_abs, abs_of_pos hε,
        norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, hγnorm]
      ring
    have hqsmall : ‖ε • β t‖ < δgraph := by
      calc
        ‖ε • β t‖ = ε * radius t := hqnormVertical
        _ ≤ ε * (3 / 2) :=
          mul_le_mul_of_nonneg_left hrupper.le hε.le
        _ < δgraph := by nlinarith [hεgraph']
    have hqball : ε • β t ∈ Metric.ball (0 : ℂ) δgraph := by
      apply Metric.mem_ball.mpr
      simpa [dist_zero_right] using hqsmall
    have hgraph : ContDiffAt ℝ ∞ saddleGraphHeight (ε • β t) :=
      (hGraphBall (ε • β t) hqball).contDiffAt
    have hgraphScaled : ContDiffAt ℝ ∞
        (fun z : ℂ ↦ ε⁻¹ * saddleGraphHeight z) (ε • β t) := by
      simpa only [smul_eq_mul] using hgraph.const_smul ε⁻¹
    have hscale : ContDiffAt ℝ ∞ (fun z : ℂ ↦ ε • z) (β t) := by
      fun_prop
    change ContDiffAt ℝ 3
      (fun z : ℂ ↦ ε⁻¹ * saddleGraphHeight (ε • z)) (β t)
    exact (hgraphScaled.of_le (by norm_num)).comp (β t)
      (hscale.of_le (by norm_num))
  have hverticalCurveAt (t : ℝ) : ContDiffAt ℝ 3 verticalCurve t := by
    change ContDiffAt ℝ 3
      (saddleRescaledBoundaryVertical ε ∘ β) t
    exact (hverticalAt t).comp t ((hβsmooth t).of_le (by norm_num))
  have hF1 (t : ℝ) :
      ‖fderiv ℝ (saddleRescaledBoundaryVertical ε) (β t)‖ ≤ Kheight * ε := by
    have h := hheight ε 1 (β t) hε hεheight' (by omega) (hβnorm t)
    change ‖iteratedFDeriv ℝ 1
      (fun x : ℂ ↦ ε⁻¹ * saddleGraphHeight (ε • x)) (β t)‖ ≤ _ at h
    change ‖fderiv ℝ
      (fun x : ℂ ↦ ε⁻¹ * saddleGraphHeight (ε • x)) (β t)‖ ≤ _
    simpa only [norm_iteratedFDeriv_one] using h
  have hF2 (t : ℝ) :
      ‖iteratedFDeriv ℝ 2 (saddleRescaledBoundaryVertical ε) (β t)‖ ≤
        Kheight * ε := by
    have h := hheight ε 2 (β t) hε hεheight' (by omega) (hβnorm t)
    change ‖iteratedFDeriv ℝ 2
      (fun x : ℂ ↦ ε⁻¹ * saddleGraphHeight (ε • x)) (β t)‖ ≤ _ at h
    change ‖iteratedFDeriv ℝ 2
      (fun x : ℂ ↦ ε⁻¹ * saddleGraphHeight (ε • x)) (β t)‖ ≤ _
    exact h
  have hF3 (t : ℝ) :
      ‖iteratedFDeriv ℝ 3 (saddleRescaledBoundaryVertical ε) (β t)‖ ≤
        Kheight * ε := by
    have h := hheight ε 3 (β t) hε hεheight' (by omega) (hβnorm t)
    change ‖iteratedFDeriv ℝ 3
      (fun x : ℂ ↦ ε⁻¹ * saddleGraphHeight (ε • x)) (β t)‖ ≤ _ at h
    change ‖iteratedFDeriv ℝ 3
      (fun x : ℂ ↦ ε⁻¹ * saddleGraphHeight (ε • x)) (β t)‖ ≤ _
    exact h
  have hverticalChain (t : ℝ) :
      iteratedDeriv 3 verticalCurve t =
        iteratedFDeriv ℝ 3 (saddleRescaledBoundaryVertical ε) (β t)
            (fun _ ↦ deriv β t) +
          iteratedFDeriv ℝ 2 (saddleRescaledBoundaryVertical ε) (β t)
            ![iteratedDeriv 2 β t, deriv β t] +
          2 • iteratedFDeriv ℝ 2 (saddleRescaledBoundaryVertical ε) (β t)
            ![deriv β t, iteratedDeriv 2 β t] +
          fderiv ℝ (saddleRescaledBoundaryVertical ε) (β t)
            (iteratedDeriv 3 β t) := by
    simpa [verticalCurve, Function.comp_def] using
      iteratedDeriv_vcomp_three (hverticalAt t)
        ((hβsmooth t).of_le (by norm_num))
  have hverticalThird (t : ℝ) :
      |iteratedDeriv 3 verticalCurve t| ≤ Kvertical * ε := by
    have hA3 :
        ‖iteratedFDeriv ℝ 3 (saddleRescaledBoundaryVertical ε) (β t)
            (fun _ ↦ deriv β t)‖ ≤ Kheight * ε * Bfirst ^ 3 := by
      have hop := (iteratedFDeriv ℝ 3
        (saddleRescaledBoundaryVertical ε) (β t)).le_opNorm
          (fun _ : Fin 3 ↦ deriv β t)
      have hprod :
          (∏ i : Fin 3, ‖(fun _ : Fin 3 ↦ deriv β t) i‖) =
            ‖deriv β t‖ ^ 3 := by simp
      calc
        _ ≤ ‖iteratedFDeriv ℝ 3
            (saddleRescaledBoundaryVertical ε) (β t)‖ *
              (∏ i : Fin 3, ‖(fun _ : Fin 3 ↦ deriv β t) i‖) := hop
        _ ≤ (Kheight * ε) * ‖deriv β t‖ ^ 3 := by
          rw [hprod]
          exact mul_le_mul_of_nonneg_right (hF3 t) (by positivity)
        _ ≤ Kheight * ε * Bfirst ^ 3 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hβfirstBound t) 3)
            (mul_nonneg hKheight.le hε.le)
    have hV21 :
        ‖iteratedFDeriv ℝ 2 (saddleRescaledBoundaryVertical ε) (β t)
            ![iteratedDeriv 2 β t, deriv β t]‖ ≤
          Kheight * ε * Bsecond * Bfirst := by
      have hop := (iteratedFDeriv ℝ 2
        (saddleRescaledBoundaryVertical ε) (β t)).le_opNorm
          ![iteratedDeriv 2 β t, deriv β t]
      have hprod :
          (∏ i : Fin 2, ‖(![iteratedDeriv 2 β t, deriv β t] : Fin 2 → ℂ) i‖) =
            ‖iteratedDeriv 2 β t‖ * ‖deriv β t‖ := by
        simp [Fin.prod_univ_two]
      calc
        _ ≤ ‖iteratedFDeriv ℝ 2
            (saddleRescaledBoundaryVertical ε) (β t)‖ *
              (∏ i : Fin 2,
                ‖(![iteratedDeriv 2 β t, deriv β t] : Fin 2 → ℂ) i‖) := hop
        _ ≤ (Kheight * ε) *
              (‖iteratedDeriv 2 β t‖ * ‖deriv β t‖) := by
          rw [hprod]
          exact mul_le_mul_of_nonneg_right (hF2 t) (by positivity)
        _ ≤ Kheight * ε * (Bsecond * Bfirst) := by
          have hprodBound := mul_le_mul (hβsecondBound t) (hβfirstBound t)
            (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hprodBound
            (mul_nonneg hKheight.le hε.le)
        _ = Kheight * ε * Bsecond * Bfirst := by ring
    have hV12 :
        ‖iteratedFDeriv ℝ 2 (saddleRescaledBoundaryVertical ε) (β t)
            ![deriv β t, iteratedDeriv 2 β t]‖ ≤
          Kheight * ε * Bfirst * Bsecond := by
      have hop := (iteratedFDeriv ℝ 2
        (saddleRescaledBoundaryVertical ε) (β t)).le_opNorm
          ![deriv β t, iteratedDeriv 2 β t]
      have hprod :
          (∏ i : Fin 2, ‖(![deriv β t, iteratedDeriv 2 β t] : Fin 2 → ℂ) i‖) =
            ‖deriv β t‖ * ‖iteratedDeriv 2 β t‖ := by
        simp [Fin.prod_univ_two]
      calc
        _ ≤ ‖iteratedFDeriv ℝ 2
            (saddleRescaledBoundaryVertical ε) (β t)‖ *
              (∏ i : Fin 2,
                ‖(![deriv β t, iteratedDeriv 2 β t] : Fin 2 → ℂ) i‖) := hop
        _ ≤ (Kheight * ε) *
              (‖deriv β t‖ * ‖iteratedDeriv 2 β t‖) := by
          rw [hprod]
          exact mul_le_mul_of_nonneg_right (hF2 t) (by positivity)
        _ ≤ Kheight * ε * (Bfirst * Bsecond) := by
          have hprodBound := mul_le_mul (hβfirstBound t) (hβsecondBound t)
            (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hprodBound
            (mul_nonneg hKheight.le hε.le)
        _ = Kheight * ε * Bfirst * Bsecond := by ring
    have hV1 :
        ‖fderiv ℝ (saddleRescaledBoundaryVertical ε) (β t)
            (iteratedDeriv 3 β t)‖ ≤ Kheight * ε * Bthird := by
      calc
        _ ≤ ‖fderiv ℝ (saddleRescaledBoundaryVertical ε) (β t)‖ *
              ‖iteratedDeriv 3 β t‖ :=
          (fderiv ℝ (saddleRescaledBoundaryVertical ε) (β t)).le_opNorm _
        _ ≤ Kheight * ε * Bthird :=
          mul_le_mul (hF1 t) (hβthirdBound t) (norm_nonneg _) (by positivity)
    let A := iteratedFDeriv ℝ 3
      (saddleRescaledBoundaryVertical ε) (β t) (fun _ ↦ deriv β t)
    let B := iteratedFDeriv ℝ 2
      (saddleRescaledBoundaryVertical ε) (β t)
      ![iteratedDeriv 2 β t, deriv β t]
    let C := iteratedFDeriv ℝ 2
      (saddleRescaledBoundaryVertical ε) (β t)
      ![deriv β t, iteratedDeriv 2 β t]
    let D := fderiv ℝ (saddleRescaledBoundaryVertical ε) (β t)
      (iteratedDeriv 3 β t)
    have hchain : iteratedDeriv 3 verticalCurve t = A + B + (2 : ℝ) • C + D := by
      simpa [A, B, C, D] using hverticalChain t
    have hCnorm : ‖A + (B + (2 : ℝ) • C)‖ ≤
        ‖A‖ + ‖B‖ + 2 * ‖C‖ := by
      have hsmul : ‖(2 : ℝ) • C‖ = 2 * ‖C‖ := by
        rw [norm_smul]
        norm_num
      have hBC : ‖B + (2 : ℝ) • C‖ ≤ ‖B‖ + ‖(2 : ℝ) • C‖ :=
        norm_add_le B _
      calc
        _ ≤ ‖A‖ + ‖B + (2 : ℝ) • C‖ := norm_add_le _ _
        _ ≤ ‖A‖ + (‖B‖ + ‖(2 : ℝ) • C‖) := by
          calc
            _ = ‖B + (2 : ℝ) • C‖ + ‖A‖ := by ring
            _ ≤ (‖B‖ + ‖(2 : ℝ) • C‖) + ‖A‖ :=
              add_le_add_left hBC _
            _ = _ := by ring
        _ = _ := by rw [hsmul]; ring
    have hassoc : A + B + (2 : ℝ) • C = A + (B + (2 : ℝ) • C) := by abel
    have hmain : ‖iteratedDeriv 3 verticalCurve t‖ ≤
        ‖A‖ + ‖B‖ + 2 * ‖C‖ + ‖D‖ := by
      rw [hchain]
      calc
        _ = ‖(A + B + (2 : ℝ) • C) + D‖ := rfl
        _ ≤ ‖A + B + (2 : ℝ) • C‖ + ‖D‖ := norm_add_le _ _
        _ = ‖A + (B + (2 : ℝ) • C)‖ + ‖D‖ := by rw [hassoc]
        _ ≤ _ := by nlinarith [hCnorm]
    have htriangle : ‖iteratedDeriv 3 verticalCurve t‖ ≤
        ‖A‖ + ‖B‖ + 2 * ‖C‖ + ‖D‖ := by
      simpa [A, B, C, D] using hmain
    have hsum : ‖A‖ + ‖B‖ + 2 * ‖C‖ + ‖D‖ ≤
        Kheight * ε * Bfirst ^ 3 +
          3 * Kheight * ε * Bsecond * Bfirst +
          Kheight * ε * Bthird := by
      nlinarith [hA3, hV21, hV12, hV1]
    calc
      |iteratedDeriv 3 verticalCurve t| =
          ‖iteratedDeriv 3 verticalCurve t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖A‖ + ‖B‖ + 2 * ‖C‖ + ‖D‖ := htriangle
      _ ≤ Kheight * ε * Bfirst ^ 3 +
          3 * Kheight * ε * Bsecond * Bfirst +
          Kheight * ε * Bthird := hsum
      _ = Kvertical * ε := by dsimp [Kvertical]; ring
  have hqnorm (t : ℝ) : ‖q t‖ = ε * radius t := by
    have hrpos : 0 < radius t := lt_trans (by norm_num) (hrootSpec t).1.1
    rw [show q t = ε • (radius t • γ t) by rfl,
      norm_smul, Real.norm_eq_abs, abs_of_pos hε,
      norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, hγnorm]
    ring
  have hqbound (t : ℝ) : ‖q t‖ ≤ ε * (3 / 2) := by
    rw [hqnorm]
    exact mul_le_mul_of_nonneg_left (hrootSpec t).1.2.le hε.le
  have hqsmall (δ : ℝ) (hδ : ε < δ / 2) (t : ℝ) : ‖q t‖ < δ := by
    rw [hqnorm]
    calc
      ε * radius t ≤ ε * (3 / 2) := mul_le_mul_of_nonneg_left (hrootSpec t).1.2.le hε.le
      _ < δ := by nlinarith [hδ, hε]
  have hqsmallAnalytic (t : ℝ) : q t ∈ Metric.ball (0 : ℂ) δanalytic := by
    apply Metric.mem_ball.mpr
    have hqt : ‖q t‖ < δanalytic := by
      rw [hqnorm]
      nlinarith [hεanalytic, (hrootSpec t).1.2]
    simpa [dist_zero_right] using hqt
  have hInvAt (t : ℝ) : AnalyticAt ℝ
      (saddleHorizontalChart.symm : ℂ → ℂ) (q t) :=
    hInvBall (q t) (hqsmallAnalytic t)
  have harticleAt (t : ℝ) : ContDiffAt ℝ ∞ article t := by
    change ContDiffAt ℝ ∞ (fun s : ℝ ↦
      (Real.pi / ε) • (saddleHorizontalChart.symm (q s) - omega)) t
    exact ((hInvAt t).contDiffAt.comp t (hqsmooth t)).sub contDiffAt_const |>.const_smul _
  have harticle : ContDiff ℝ ∞ article := contDiff_iff_contDiffAt.mpr harticleAt
  have hγperiod (t : ℝ) : γ (t + 2 * Real.pi) = γ t := by
    dsimp [γ, saddleUnitCircleDirection]
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hβperiod (t : ℝ) : β (t + 2 * Real.pi) = β t := by
    simp [β, hperiod t, hγperiod t]
  have hqperiod (t : ℝ) : q (t + 2 * Real.pi) = q t := by
    simp [q, hβperiod t]
  have harticlePeriod (t : ℝ) : article (t + 2 * Real.pi) = article t := by
    change (Real.pi / ε) • (saddleHorizontalChart.symm (q (t + 2 * Real.pi)) - omega) =
      (Real.pi / ε) • (saddleHorizontalChart.symm (q t) - omega)
    rw [hqperiod]
  have hβfirstFun (t : ℝ) : deriv q t = ε • deriv β t := by
    change deriv (fun s : ℝ ↦ ε • β s) t = _
    exact deriv_const_smul_field (x := t) ε β
  have hβsecondFun (t : ℝ) : iteratedDeriv 2 q t =
      ε • iteratedDeriv 2 β t := by
    change iteratedDeriv 2 (fun s : ℝ ↦ ε • β s) t = _
    exact iteratedDeriv_const_smul_field (n := 2) ε β
  have hβthirdFun (t : ℝ) : iteratedDeriv 3 q t =
      ε • iteratedDeriv 3 β t := by
    change iteratedDeriv 3 (fun s : ℝ ↦ ε • β s) t = _
    exact iteratedDeriv_const_smul_field (n := 3) ε β
  have hqfirstBound (t : ℝ) : ‖deriv q t‖ ≤ ε * Bfirst := by
    rw [hβfirstFun, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (hβfirstBound t) hε.le
  have hqsecondBound (t : ℝ) : ‖iteratedDeriv 2 q t‖ ≤ ε * Bsecond := by
    rw [hβsecondFun, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (hβsecondBound t) hε.le
  have hqthirdBound (t : ℝ) : ‖iteratedDeriv 3 q t‖ ≤ ε * Bthird := by
    rw [hβthirdFun, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (hβthirdBound t) hε.le
  have hInvOp (t : ℝ) :
      ‖fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ) (q t) -
        Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ)‖ ≤
          Cinv * ‖q t‖ ^ 2 :=
    hinverseDeriv (q t) (hqsmall δinv (by linarith [hεinv]) t)
  have hHessOp (t : ℝ) :
      ‖fderiv ℝ (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ)) (q t)‖ ≤
        Chess * ‖q t‖ := by
    exact hinverseHess (q t) (hqsmall δHess (by linarith [hεhess]) t)
  have hHessIter (t : ℝ) :
      ‖iteratedFDeriv ℝ 2 (saddleHorizontalChart.symm : ℂ → ℂ) (q t)‖ ≤
        Chess * ‖q t‖ := by
    have hnorm :
        ‖iteratedFDeriv ℝ 2 (saddleHorizontalChart.symm : ℂ → ℂ) (q t)‖ =
          ‖fderiv ℝ (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ)) (q t)‖ := by
      rw [← norm_iteratedFDeriv_fderiv (n := 1)]
      simp [norm_iteratedFDeriv_one]
    rw [hnorm]
    exact hHessOp t
  have hthirdOp (t : ℝ) :
      ‖iteratedFDeriv ℝ 3 (saddleHorizontalChart.symm : ℂ → ℂ) (q t)‖ ≤ Mthird := by
    apply hinverseThird (q t)
    apply Metric.mem_ball.mpr
    simpa [dist_zero_right] using hqsmall δthird (by linarith [hεthird]) t
  have hqAt (t : ℝ) : ContDiffAt ℝ 3 q t := (hqsmooth t).of_le (by norm_num)
  have hInvAt3 (t : ℝ) : ContDiffAt ℝ 3
      (saddleHorizontalChart.symm : ℂ → ℂ) (q t) := (hInvAt t).contDiffAt
  have hchain (t : ℝ) := iteratedDeriv_vcomp_three (hInvAt3 t) (hqAt t)
  have hcompose (t : ℝ) :
      iteratedDeriv 3 ((saddleHorizontalChart.symm : ℂ → ℂ) ∘ q) t =
        iteratedFDeriv ℝ 3 (saddleHorizontalChart.symm : ℂ → ℂ) (q t)
            (fun _ ↦ deriv q t) +
          iteratedFDeriv ℝ 2 (saddleHorizontalChart.symm : ℂ → ℂ) (q t)
            ![iteratedDeriv 2 q t, deriv q t] +
          2 • iteratedFDeriv ℝ 2 (saddleHorizontalChart.symm : ℂ → ℂ) (q t)
            ![deriv q t, iteratedDeriv 2 q t] +
          fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ) (q t)
            (iteratedDeriv 3 q t) := by
    simpa using hchain t
  have harticleFun : article = (Real.pi / ε : ℝ) •
      (fun s : ℝ ↦ (saddleHorizontalChart.symm : ℂ → ℂ) (q s) - omega) := by
    funext t
    simp [article, saddleRescaledBoundaryArticleCoordinate, q, β, γ]
  have harticleThird (t : ℝ) : iteratedDeriv 3 article t =
      (Real.pi / ε : ℝ) •
        iteratedDeriv 3 ((saddleHorizontalChart.symm : ℂ → ℂ) ∘ q) t := by
    have hcomp : ContDiffAt ℝ 3
        ((saddleHorizontalChart.symm : ℂ → ℂ) ∘ q) t :=
      (hInvAt3 t).comp t (hqAt t)
    have hconst : ContDiffAt ℝ 3 (fun _ : ℝ ↦ omega) t := contDiffAt_const
    have hsub := iteratedDeriv_sub hcomp hconst
    rw [harticleFun, iteratedDeriv_const_smul_field]
    have hsub' : iteratedDeriv 3
        (fun s : ℝ ↦ (saddleHorizontalChart.symm : ℂ → ℂ) (q s) - omega) t =
        iteratedDeriv 3 ((saddleHorizontalChart.symm : ℂ → ℂ) ∘ q) t := by
      have hfun :
          ((saddleHorizontalChart.symm : ℂ → ℂ) ∘ q) -
              (fun _ : ℝ ↦ omega) =
            (fun s : ℝ ↦ (saddleHorizontalChart.symm : ℂ → ℂ) (q s) - omega) := by
        funext s
        rfl
      rw [hfun] at hsub
      simpa [iteratedDeriv_const] using hsub
    exact congrArg (fun z : ℂ ↦ (Real.pi / ε : ℝ) • z) hsub'
  have hcoeff : (Real.pi / ε) * ε = Real.pi := by
    field_simp [ne_of_gt hε]
  let D (t : ℝ) : ℂ →L[ℝ] ℂ :=
    fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ) (q t)
  let A3 (t : ℝ) : ℂ :=
    iteratedFDeriv ℝ 3 (saddleHorizontalChart.symm : ℂ → ℂ) (q t)
      (fun _ ↦ deriv q t)
  let A21 (t : ℝ) : ℂ :=
    iteratedFDeriv ℝ 2 (saddleHorizontalChart.symm : ℂ → ℂ) (q t)
      ![iteratedDeriv 2 q t, deriv q t]
  let A12 (t : ℝ) : ℂ :=
    iteratedFDeriv ℝ 2 (saddleHorizontalChart.symm : ℂ → ℂ) (q t)
      ![deriv q t, iteratedDeriv 2 q t]
  have hlastRewrite (t : ℝ) :
      (Real.pi / ε : ℝ) • D t (iteratedDeriv 3 q t) -
        iteratedDeriv 3 β t =
          Real.pi • ((D t - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ))
            (iteratedDeriv 3 β t)) := by
    rw [hβthirdFun, map_smul, smul_smul, hcoeff]
    calc
      Real.pi • D t (iteratedDeriv 3 β t) - iteratedDeriv 3 β t =
          Real.pi • (D t (iteratedDeriv 3 β t) -
            Real.pi⁻¹ • iteratedDeriv 3 β t) := by
              rw [smul_sub, smul_smul, mul_inv_cancel₀ (ne_of_gt Real.pi_pos), one_smul]
      _ = _ := by simp [D]
  have hcomposeScaledIdentity (t : ℝ) :
      (Real.pi / ε : ℝ) •
          iteratedDeriv 3 ((saddleHorizontalChart.symm : ℂ → ℂ) ∘ q) t -
        iteratedDeriv 3 β t =
          (Real.pi / ε) • A3 t + (Real.pi / ε) • A21 t +
            2 • ((Real.pi / ε) • A12 t) +
            Real.pi • ((D t - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ))
              (iteratedDeriv 3 β t)) := by
    have hcomposeLocal : iteratedDeriv 3
        ((saddleHorizontalChart.symm : ℂ → ℂ) ∘ q) t =
        A3 t + A21 t + 2 • A12 t + D t (iteratedDeriv 3 q t) := by
      simpa [A3, A21, A12, D] using hcompose t
    calc
      _ = (Real.pi / ε : ℝ) •
          (A3 t + A21 t + 2 • A12 t + D t (iteratedDeriv 3 q t)) -
            iteratedDeriv 3 β t := by rw [hcomposeLocal]
      _ = (Real.pi / ε : ℝ) • A3 t + (Real.pi / ε : ℝ) • A21 t +
            2 • ((Real.pi / ε : ℝ) • A12 t) +
            ((Real.pi / ε : ℝ) • D t (iteratedDeriv 3 q t) -
              iteratedDeriv 3 β t) := by module
      _ = _ := by rw [hlastRewrite t]
  have hA3 (t : ℝ) : ‖A3 t‖ ≤ Mthird * (ε * Bfirst) ^ 3 := by
    have hop := (iteratedFDeriv ℝ 3
      (saddleHorizontalChart.symm : ℂ → ℂ) (q t)).le_opNorm
        (fun _ : Fin 3 ↦ deriv q t)
    have hprod :
        (∏ i : Fin 3, ‖(fun _ : Fin 3 ↦ deriv q t) i‖) = ‖deriv q t‖ ^ 3 := by
      simp
    calc
      _ ≤ ‖iteratedFDeriv ℝ 3
          (saddleHorizontalChart.symm : ℂ → ℂ) (q t)‖ *
            (∏ i : Fin 3, ‖(fun _ : Fin 3 ↦ deriv q t) i‖) := hop
      _ ≤ Mthird * ‖deriv q t‖ ^ 3 := by
        rw [hprod]
        exact mul_le_mul_of_nonneg_right (hthirdOp t) (by positivity)
      _ ≤ Mthird * (ε * Bfirst) ^ 3 := by
        apply mul_le_mul_of_nonneg_left _ hMthird.le
        exact pow_le_pow_left₀ (norm_nonneg _) (hqfirstBound t) 3
  have hA21 (t : ℝ) :
      ‖A21 t‖ ≤ Chess * (ε * (3 / 2)) * (ε * Bsecond) * (ε * Bfirst) := by
    have hop := (iteratedFDeriv ℝ 2
      (saddleHorizontalChart.symm : ℂ → ℂ) (q t)).le_opNorm
        ![iteratedDeriv 2 q t, deriv q t]
    have hprod :
        (∏ i : Fin 2, ‖(![iteratedDeriv 2 q t, deriv q t] : Fin 2 → ℂ) i‖) =
          ‖iteratedDeriv 2 q t‖ * ‖deriv q t‖ := by simp [Fin.prod_univ_two]
    have hHessBound :
        ‖iteratedFDeriv ℝ 2 (saddleHorizontalChart.symm : ℂ → ℂ) (q t)‖ ≤
          Chess * (ε * (3 / 2)) := by
      calc
        _ ≤ Chess * ‖q t‖ := hHessIter t
        _ ≤ _ := mul_le_mul_of_nonneg_left (hqbound t) hChess.le
    have hproductBound : ‖iteratedDeriv 2 q t‖ * ‖deriv q t‖ ≤
        (ε * Bsecond) * (ε * Bfirst) :=
      mul_le_mul (hqsecondBound t) (hqfirstBound t)
        (norm_nonneg _) (by positivity)
    calc
      _ ≤ ‖iteratedFDeriv ℝ 2
          (saddleHorizontalChart.symm : ℂ → ℂ) (q t)‖ *
            (∏ i : Fin 2, ‖(![iteratedDeriv 2 q t, deriv q t] : Fin 2 → ℂ) i‖) := hop
      _ ≤ (Chess * (ε * (3 / 2))) *
          (‖iteratedDeriv 2 q t‖ * ‖deriv q t‖) := by
        rw [hprod]
        exact mul_le_mul_of_nonneg_right hHessBound (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hproductBound (by positivity)
      _ = _ := by ring
  have hA12 (t : ℝ) :
      ‖A12 t‖ ≤ Chess * (ε * (3 / 2)) * (ε * Bfirst) * (ε * Bsecond) := by
    have hop := (iteratedFDeriv ℝ 2
      (saddleHorizontalChart.symm : ℂ → ℂ) (q t)).le_opNorm
        ![deriv q t, iteratedDeriv 2 q t]
    have hprod :
        (∏ i : Fin 2, ‖(![deriv q t, iteratedDeriv 2 q t] : Fin 2 → ℂ) i‖) =
          ‖deriv q t‖ * ‖iteratedDeriv 2 q t‖ := by simp [Fin.prod_univ_two]
    have hHessBound :
        ‖iteratedFDeriv ℝ 2 (saddleHorizontalChart.symm : ℂ → ℂ) (q t)‖ ≤
          Chess * (ε * (3 / 2)) := by
      calc
        _ ≤ Chess * ‖q t‖ := hHessIter t
        _ ≤ _ := mul_le_mul_of_nonneg_left (hqbound t) hChess.le
    have hproductBound : ‖deriv q t‖ * ‖iteratedDeriv 2 q t‖ ≤
        (ε * Bfirst) * (ε * Bsecond) :=
      mul_le_mul (hqfirstBound t) (hqsecondBound t)
        (norm_nonneg _) (by positivity)
    calc
      _ ≤ ‖iteratedFDeriv ℝ 2
          (saddleHorizontalChart.symm : ℂ → ℂ) (q t)‖ *
            (∏ i : Fin 2, ‖(![deriv q t, iteratedDeriv 2 q t] : Fin 2 → ℂ) i‖) := hop
      _ ≤ (Chess * (ε * (3 / 2))) *
          (‖deriv q t‖ * ‖iteratedDeriv 2 q t‖) := by
        rw [hprod]
        exact mul_le_mul_of_nonneg_right hHessBound (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hproductBound (by positivity)
      _ = _ := by ring
  have hlast (t : ℝ) :
      ‖Real.pi • ((D t - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ))
        (iteratedDeriv 3 β t))‖ ≤
          Real.pi * Cinv * (3 / 2) ^ 2 * Bthird * ε ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    calc
      Real.pi * ‖(D t - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ))
          (iteratedDeriv 3 β t)‖ ≤
        Real.pi * ‖D t - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ)‖ *
          ‖iteratedDeriv 3 β t‖ := by
            have happ := (D t - Real.pi⁻¹ •
              (ContinuousLinearMap.id ℝ ℂ)).le_opNorm (iteratedDeriv 3 β t)
            calc
              _ ≤ Real.pi *
                  (‖D t - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ)‖ *
                    ‖iteratedDeriv 3 β t‖) :=
                mul_le_mul_of_nonneg_left happ Real.pi_pos.le
              _ = _ := by ring
      _ ≤ Real.pi * (Cinv * ‖q t‖ ^ 2) * Bthird := by
        have hstep := mul_le_mul (hInvOp t) (hβthirdBound t)
          (norm_nonneg _) (by positivity)
        have hstepD :
            ‖D t - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ)‖ *
                ‖iteratedDeriv 3 β t‖ ≤
              Cinv * ‖q t‖ ^ 2 * Bthird := by
          simpa [D] using hstep
        calc
          _ = Real.pi *
              (‖D t - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ)‖ *
                ‖iteratedDeriv 3 β t‖) := by ring
          _ ≤ Real.pi * (Cinv * ‖q t‖ ^ 2 * Bthird) :=
            mul_le_mul_of_nonneg_left hstepD Real.pi_pos.le
          _ = Real.pi * (Cinv * ‖q t‖ ^ 2) * Bthird := by ring
      _ ≤ Real.pi * (Cinv * (ε * (3 / 2)) ^ 2) * Bthird := by
        gcongr
        exact hqbound t
      _ = Real.pi * Cinv * (3 / 2) ^ 2 * Bthird * ε ^ 2 := by ring
  have hcomposeError (t : ℝ) :
      ‖(Real.pi / ε : ℝ) •
          iteratedDeriv 3 ((saddleHorizontalChart.symm : ℂ → ℂ) ∘ q) t -
        iteratedDeriv 3 β t‖ ≤ Kcompose * ε ^ 2 := by
    rw [hcomposeScaledIdentity t]
    calc
      _ ≤ ‖(Real.pi / ε : ℝ) • A3 t‖ +
          ‖(Real.pi / ε : ℝ) • A21 t‖ +
          2 * ‖(Real.pi / ε : ℝ) • A12 t‖ +
          ‖Real.pi • ((D t - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ))
            (iteratedDeriv 3 β t))‖ := by
        calc
          _ ≤ ‖(Real.pi / ε : ℝ) • A3 t +
                (Real.pi / ε : ℝ) • A21 t +
                2 • ((Real.pi / ε : ℝ) • A12 t)‖ +
                ‖Real.pi • ((D t - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ))
                  (iteratedDeriv 3 β t))‖ := norm_add_le _ _
          _ ≤ _ := by
            have hA := norm_add_le
              ((Real.pi / ε : ℝ) • A3 t)
              ((Real.pi / ε : ℝ) • A21 t +
                2 • ((Real.pi / ε : ℝ) • A12 t))
            have hB := norm_add_le ((Real.pi / ε : ℝ) • A21 t)
              (2 • ((Real.pi / ε : ℝ) • A12 t))
            have hB' :
                ‖(Real.pi / ε : ℝ) • A21 t +
                    2 • ((Real.pi / ε : ℝ) • A12 t)‖ ≤
                  ‖(Real.pi / ε : ℝ) • A21 t‖ +
                    2 * ‖(Real.pi / ε : ℝ) • A12 t‖ := by
              simpa using hB
            have hA' :
                ‖(Real.pi / ε : ℝ) • A3 t +
                    (Real.pi / ε : ℝ) • A21 t +
                    2 • ((Real.pi / ε : ℝ) • A12 t)‖ ≤
                  ‖(Real.pi / ε : ℝ) • A3 t‖ +
                    ‖(Real.pi / ε : ℝ) • A21 t‖ +
                    2 * ‖(Real.pi / ε : ℝ) • A12 t‖ := by
              calc
                _ = ‖(Real.pi / ε : ℝ) • A3 t +
                      ((Real.pi / ε : ℝ) • A21 t +
                        2 • ((Real.pi / ε : ℝ) • A12 t))‖ := by
                  congr 1
                  abel
                _ ≤ ‖(Real.pi / ε : ℝ) • A3 t‖ +
                    ‖(Real.pi / ε : ℝ) • A21 t +
                      2 • ((Real.pi / ε : ℝ) • A12 t)‖ := hA
                _ ≤ _ := by nlinarith [hB']
            nlinarith [hA']
      _ ≤ Real.pi * Mthird * Bfirst ^ 3 * ε ^ 2 +
          3 * (Real.pi * Chess * (3 / 2) * Bfirst * Bsecond * ε ^ 2) +
          Real.pi * Cinv * (3 / 2) ^ 2 * Bthird * ε ^ 2 := by
        have hfactorPos : 0 < Real.pi / ε := div_pos Real.pi_pos hε
        have hA3scaled : ‖(Real.pi / ε : ℝ) • A3 t‖ ≤
            Real.pi * Mthird * Bfirst ^ 3 * ε ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hfactorPos]
          calc
            (Real.pi / ε) * ‖A3 t‖ ≤
                (Real.pi / ε) * (Mthird * (ε * Bfirst) ^ 3) :=
              mul_le_mul_of_nonneg_left (hA3 t) (le_of_lt hfactorPos)
            _ = Real.pi * Mthird * Bfirst ^ 3 * ε ^ 2 := by
              field_simp [ne_of_gt hε]
        have hA21scaled : ‖(Real.pi / ε : ℝ) • A21 t‖ ≤
            Real.pi * Chess * (3 / 2) * Bfirst * Bsecond * ε ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hfactorPos]
          calc
            (Real.pi / ε) * ‖A21 t‖ ≤
                (Real.pi / ε) *
                  (Chess * (ε * (3 / 2)) * (ε * Bsecond) * (ε * Bfirst)) :=
              mul_le_mul_of_nonneg_left (hA21 t) (le_of_lt hfactorPos)
            _ = Real.pi * Chess * (3 / 2) * Bfirst * Bsecond * ε ^ 2 := by
              field_simp [ne_of_gt hε]
        have hA12scaled : ‖(Real.pi / ε : ℝ) • A12 t‖ ≤
            Real.pi * Chess * (3 / 2) * Bfirst * Bsecond * ε ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hfactorPos]
          calc
            (Real.pi / ε) * ‖A12 t‖ ≤
                (Real.pi / ε) *
                  (Chess * (ε * (3 / 2)) * (ε * Bfirst) * (ε * Bsecond)) :=
              mul_le_mul_of_nonneg_left (hA12 t) (le_of_lt hfactorPos)
            _ = Real.pi * Chess * (3 / 2) * Bfirst * Bsecond * ε ^ 2 := by
              field_simp [ne_of_gt hε]
        nlinarith [hA3scaled, hA21scaled, hA12scaled, hlast t]
      _ = Kcompose * ε ^ 2 := by dsimp [Kcompose]; ring
  have hresult (t : ℝ) :
      ‖iteratedDeriv 3 article t - iteratedDeriv 3 γ t‖ ≤ K * ε ^ 2 := by
    have htriangle :
        ‖iteratedDeriv 3 article t - iteratedDeriv 3 γ t‖ ≤
          ‖iteratedDeriv 3 article t - iteratedDeriv 3 β t‖ +
            ‖iteratedDeriv 3 β t - iteratedDeriv 3 γ t‖ := by
      calc
        _ = ‖(iteratedDeriv 3 article t - iteratedDeriv 3 β t) +
              (iteratedDeriv 3 β t - iteratedDeriv 3 γ t)‖ := by congr 1; module
        _ ≤ _ := norm_add_le _ _
    have hfirstTerm : ‖iteratedDeriv 3 article t - iteratedDeriv 3 β t‖ ≤
        Kcompose * ε ^ 2 := by
      simpa [harticleThird t] using hcomposeError t
    calc
      _ ≤ Kcompose * ε ^ 2 + Ethird * ε ^ 2 :=
        htriangle.trans (add_le_add hfirstTerm (hβthirdError t))
      _ = K * ε ^ 2 := by dsimp [K]; ring
  refine ⟨radius, hradius, hperiod, harticle, harticlePeriod, ?_⟩
  intro t
  refine ⟨(hrootSpec t).1, (hrootSpec t).2.1,
    (hrootSpec t).2.2.1, hresult t, ?_⟩
  simpa [verticalCurve, β, γ] using hverticalThird t

end SteklovLean.Costa
