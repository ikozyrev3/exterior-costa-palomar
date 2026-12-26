module

public import SteklovLean.Costa.SaddleRescaledBoundaryArticleC3

@[expose] public section

/-! Uniform Holder control of the second derivative of the actual article
coordinate for the Costa hole boundary. This is a geometric input for the
rescaled boundary Schauder estimate. -/

noncomputable section
namespace SteklovLean.Costa

open Filter Metric Set
open scoped NNReal Topology ContDiff

set_option maxHeartbeats 2500000

lemma costaLipschitz_bounded_holderWith
    {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    (f : X → F) (C : NNReal) (hf : LipschitzWith C f)
    (hb : ∀ x, ‖f x‖ ≤ (C : ℝ))
    (α : NNReal) (hα : α ≤ 1) : HolderWith (2 * C) α f := by
  apply compactHolderWith_of_dist_bound
  intro x y
  change dist (f x) (f y) ≤ (2 * (C : ℝ)) * dist x y ^ (α : ℝ)
  by_cases hxy : x = y
  · subst y
    simp only [dist_self]
    positivity
  have hd : 0 < dist x y := dist_pos.mpr hxy
  by_cases hsmall : dist x y ≤ 1
  · have hp : dist x y ≤ dist x y ^ (α : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd hsmall
        (show (α : ℝ) ≤ 1 by exact_mod_cast hα)
    calc
      _ ≤ (C : ℝ) * dist x y := hf.dist_le_mul x y
      _ ≤ (C : ℝ) * dist x y ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_left hp C.coe_nonneg
      _ ≤ _ := by
        nlinarith [mul_nonneg C.coe_nonneg
          (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) (α : ℝ))]
  · have hp : 1 ≤ dist x y ^ (α : ℝ) := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
        (le_of_not_ge hsmall) α.coe_nonneg
    have hbound : dist (f x) (f y) ≤ 2 * (C : ℝ) := by
      calc
        _ ≤ ‖f x‖ + ‖f y‖ := dist_le_norm_add_norm _ _
        _ ≤ (C : ℝ) + (C : ℝ) := add_le_add (hb x) (hb y)
        _ = _ := by ring
    exact hbound.trans (le_mul_of_one_le_right (by positivity) hp)

/-- The actual Costa hole boundary, in the article conformal coordinate, has
uniform Holder second derivative for every exponent `alpha ≤ 1`. The curve is
the same unique radial graph-sphere root used in the uniform C² and C³
estimates. Consequently its parametrized boundary charts have uniform
C²,alpha control. Flattening charts and Schauder estimates remain separate
statements. -/
theorem saddleRescaledSphereLevel_global_article_boundary_second_derivative_holder
    (α : NNReal) (hα : α ≤ 1) :
    ∃ C : NNReal, 0 < C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
          (∀ t : ℝ,
            saddleRescaledBoundaryArticleCoordinate ε radius y
                (t + 2 * Real.pi) =
              saddleRescaledBoundaryArticleCoordinate ε radius y t) ∧
          (∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                  saddleGraphHeight
                    (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
              (1 / 2 : ℝ) ≤
                ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ∧
              ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2 ∧
              ‖iteratedDeriv 3
                  (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤ (C : ℝ)) ∧
          HolderWith (2 * C) α
            (fun t : ℝ => iteratedDeriv 2
              (saddleRescaledBoundaryArticleCoordinate ε radius y) t) := by
  obtain ⟨εC2, hεC2, hC2⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_uniform_C2_chart_bounds
  obtain ⟨Kthird, hKthird, _Kvertical, _hKvertical, εC3, hεC3, hC3⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_third_derivative_estimate
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  let C : NNReal := ⟨Kthird + 2, by positivity⟩
  have hCval : (C : ℝ) = Kthird + 2 := rfl
  let ε₀ : ℝ := min εC2 (min εC3 (min εroot 1))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεC2 (lt_min hεC3 (lt_min hεroot (by norm_num)))
  have hCpos : 0 < C := by
    exact_mod_cast (show 0 < (C : ℝ) by rw [hCval]; linarith [hKthird])
  refine ⟨C, hCpos, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεC2' : ε < εC2 := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεC3' : ε < εC3 := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεroot' : ε < εroot := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεone : ε < 1 := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hεsq : ε ^ 2 ≤ 1 := by nlinarith [hε, hεone]
  obtain ⟨radius₂, hradius₂, hperiod₂, hcurve₂, hcurvePeriod₂, hspec₂⟩ :=
    hC2 ε hε hεC2' y hy
  obtain ⟨radius₃, hradius₃, hperiod₃, hcurve₃, hcurvePeriod₃, hspec₃⟩ :=
    hC3 ε hε hεC3' y hy
  let direction : ℝ → ℂ := saddleUnitCircleDirection y
  have hdirectionNorm (t : ℝ) : ‖direction t‖ = 1 := by
    simpa [direction] using saddleUnitCircleDirection_norm hy t
  have hradiusEq (t : ℝ) : radius₂ t = radius₃ t := by
    obtain ⟨_r₀, _hr₀, hunique⟩ :=
      hroot ε hε hεroot' (direction t) (hdirectionNorm t)
    have hroot₂ : radius₂ t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radius₂ t • direction t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (radius₂ t • direction t)‖ ^ 2 +
          saddleGraphHeight (ε • (radius₂ t • direction t)) ^ 2 = ε ^ 2 := by
      obtain ⟨hi, ht, hsphere, _, _⟩ := hspec₂ t
      exact ⟨hi, by simpa [direction] using ht,
        by simpa [direction] using hsphere⟩
    have hroot₃ : radius₃ t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radius₃ t • direction t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (radius₃ t • direction t)‖ ^ 2 +
          saddleGraphHeight (ε • (radius₃ t • direction t)) ^ 2 = ε ^ 2 := by
      obtain ⟨hi, ht, hsphere, _, _⟩ := hspec₃ t
      exact ⟨hi, by simpa [direction] using ht,
        by simpa [direction] using hsphere⟩
    calc
      radius₂ t = _ := hunique (radius₂ t) hroot₂
      _ = radius₃ t := (hunique (radius₃ t) hroot₃).symm
  have hradii : radius₂ = radius₃ := funext hradiusEq
  have hcurveEq :
      saddleRescaledBoundaryArticleCoordinate ε radius₂ y =
        saddleRescaledBoundaryArticleCoordinate ε radius₃ y := by
    funext t
    simp [saddleRescaledBoundaryArticleCoordinate, hradii]
  let γ : ℝ → ℂ := saddleRescaledBoundaryArticleCoordinate ε radius₂ y
  have hthirdEq (t : ℝ) :
      iteratedDeriv 3 γ t = iteratedDeriv 3
        (saddleRescaledBoundaryArticleCoordinate ε radius₃ y) t := by
    exact congrFun (congrArg (fun f : ℝ → ℂ => iteratedDeriv 3 f)
      (by simpa [γ] using hcurveEq)) t
  have hdirectionSecond (t : ℝ) :
      deriv (deriv direction) t = -direction t := by
    simpa [direction] using saddleUnitCircleDirection_second_derivative y t
  have hdirectionSecondFun : deriv (deriv direction) = -direction :=
    funext hdirectionSecond
  have hdirectionDerivNorm (t : ℝ) : ‖deriv direction t‖ = 1 := by
    simpa [direction] using saddleUnitCircleDirection_fderiv_one_norm hy t
  have hdirectionThirdNorm (t : ℝ) : ‖iteratedDeriv 3 direction t‖ = 1 := by
    have hthird : iteratedDeriv 3 direction t = -deriv direction t := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      rw [iteratedDeriv_one]
      change deriv (deriv (deriv direction)) t = -deriv direction t
      rw [hdirectionSecondFun]
      simp
    rw [hthird, norm_neg, hdirectionDerivNorm]
  have hthirdBound (t : ℝ) : ‖iteratedDeriv 3 γ t‖ ≤ Kthird + 1 := by
    have herror := (hspec₃ t).2.2.2.1
    have htriangle : ‖iteratedDeriv 3
        (saddleRescaledBoundaryArticleCoordinate ε radius₃ y) t‖ ≤
          ‖iteratedDeriv 3
            (saddleRescaledBoundaryArticleCoordinate ε radius₃ y) t -
              iteratedDeriv 3 direction t‖ +
            ‖iteratedDeriv 3 direction t‖ := by
      calc
        _ = ‖(iteratedDeriv 3
            (saddleRescaledBoundaryArticleCoordinate ε radius₃ y) t -
              iteratedDeriv 3 direction t) + iteratedDeriv 3 direction t‖ := by
          congr 1
          abel
        _ ≤ _ := norm_add_le _ _
    calc
      ‖iteratedDeriv 3 γ t‖ = ‖iteratedDeriv 3
          (saddleRescaledBoundaryArticleCoordinate ε radius₃ y) t‖ := by
        rw [hthirdEq]
      _ ≤ _ := htriangle.trans (add_le_add herror (le_of_eq (hdirectionThirdNorm t)))
      _ ≤ Kthird + 1 := by nlinarith [hεsq, hKthird]
  have hsecondBound (t : ℝ) : ‖iteratedDeriv 2 γ t‖ ≤ 2 := by
    have h := (hspec₂ t).2.2.2.2
    simpa [γ, iteratedDeriv_succ'] using h
  have hsecondThirdRelation (t : ℝ) :
      deriv (fun s : ℝ => iteratedDeriv 2 γ s) t = iteratedDeriv 3 γ t := by
    simp [iteratedDeriv_succ']
  have hsecondContDiff : ContDiff ℝ 1
      (fun t : ℝ => iteratedDeriv 2 γ t) := by
    have hγ3 : ContDiff ℝ (1 + 1 + 1) γ := hcurve₂.of_le (by norm_num)
    have hderiv : ContDiff ℝ (1 + 1) (deriv γ) := hγ3.deriv'
    have hderiv2 : ContDiff ℝ 1 (deriv (deriv γ)) := hderiv.deriv'
    simpa [iteratedDeriv_succ'] using hderiv2
  have hsecondDifferentiable := hsecondContDiff.differentiable (by norm_num)
  have hLipschitz : LipschitzWith C (fun t : ℝ => iteratedDeriv 2 γ t) := by
    apply lipschitzWith_of_nnnorm_deriv_le hsecondDifferentiable
    intro t
    have hderiv : ‖deriv (fun s : ℝ => iteratedDeriv 2 γ s) t‖ ≤ (C : ℝ) := by
      rw [hsecondThirdRelation]
      rw [hCval]
      linarith [hthirdBound t]
    exact_mod_cast hderiv
  have hsecondBoundC (t : ℝ) : ‖iteratedDeriv 2 γ t‖ ≤ (C : ℝ) := by
    rw [hCval]
    linarith [hsecondBound t, hKthird]
  have hholder := costaLipschitz_bounded_holderWith
    (fun t : ℝ => iteratedDeriv 2 γ t) C hLipschitz hsecondBoundC α hα
  refine ⟨radius₂, hradius₂, hperiod₂, ?_, hcurvePeriod₂, ?_, hholder⟩
  · simpa [γ] using hcurve₂
  · intro t
    obtain ⟨hi, htarget, hsphere, hspeed, hsecond⟩ := hspec₂ t
    exact ⟨hi, htarget, hsphere, hspeed, by simpa [γ] using hsecond,
      by simpa [γ] using le_trans (hthirdBound t) (by rw [hCval]; linarith)⟩


end SteklovLean.Costa
