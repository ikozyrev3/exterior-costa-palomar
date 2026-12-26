module

public import SteklovLean.Costa.SaddleRobinBoundaryNormal
public import SteklovLean.Costa.SaddleRobinFlattenedCoefficientHolder

@[expose] public section

/-! Holder regularity of the exact speed and tangent-projection factor in the
article Robin conormal after flattening the actual boundary. -/

noncomputable section
namespace SteklovLean.Costa

open Metric Set
open scoped NNReal Topology ContDiff

/-- The normal factor `|gamma'|^{-1} p'` in the flattened Robin direction is
Holder on the central chart interval. The proof identifies it with the
projection of the actual unit normal onto the center normal and then composes
the article-parameter Holder estimate with the proved inverse chart bound. -/
theorem CostaBoundaryProjectionFlatteningChart.normal_scale_holderOn
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (hspeed : ∀ t : ℝ, (1 / 2 : ℝ) ≤ ‖deriv γ t‖)
    (t₀ : ℝ) (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (α : NNReal)
    (hnormal : HolderWith (16 : NNReal) α
      (fun t : ℝ => (‖deriv γ t‖⁻¹ : ℝ) • (Complex.I * deriv γ t))) :
    HolderOnWith
        ((2 : NNReal) * (16 : NNReal) * (2 : NNReal) ^ (α : ℝ)) α
        (fun x : ℝ =>
          ‖deriv γ (c.parameterChart.symm x)‖⁻¹ *
            deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x))
        (closedBall 0 (1 / 32 : ℝ)) ∧
      ∀ x ∈ closedBall 0 (1 / 32 : ℝ),
        |‖deriv γ (c.parameterChart.symm x)‖⁻¹ *
          deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x)| ≤ 2 := by
  let N : ℝ → ℂ := fun t ↦ (‖deriv γ t‖⁻¹ : ℝ) • (Complex.I * deriv γ t)
  let v₀ : ℝ := ‖deriv γ t₀‖
  let u₀ : ℂ := v₀⁻¹ • deriv γ t₀
  let n₀ : ℂ := Complex.I * u₀
  let L : ℂ →L[ℝ] ℝ := innerSL ℝ n₀
  let σ : ℝ → ℝ := fun x ↦
    ‖deriv γ (c.parameterChart.symm x)‖⁻¹ *
      deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x)
  have hv₀ : (1 / 2 : ℝ) ≤ v₀ := by simpa [v₀] using hspeed t₀
  have hv₀pos : 0 < v₀ := lt_of_lt_of_le (by norm_num) hv₀
  have hv₀inv : |v₀⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr hv₀pos)]
    exact (inv_le_iff_one_le_mul₀' hv₀pos).2 (by nlinarith [hv₀])
  have hu₀ : ‖v₀⁻¹ • deriv γ t₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv₀pos)]
    change v₀⁻¹ * v₀ = 1
    exact inv_mul_cancel₀ (ne_of_gt hv₀pos)
  have hn₀ : ‖n₀‖ = 1 := by
    calc
      ‖n₀‖ = ‖u₀‖ := by simp [n₀, Complex.norm_I]
      _ = ‖v₀⁻¹ • deriv γ t₀‖ := rfl
      _ = 1 := hu₀
  have hLlip : LipschitzWith (1 : NNReal) L := by
    apply ContinuousLinearMap.lipschitzWith_of_opNorm_le
    simpa [L, hn₀] using (innerSL_apply_norm ℝ n₀)
  have hInvLip : LipschitzOnWith 2 c.parameterChart.symm
      (closedBall 0 (1 / 32 : ℝ)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact c.parameter_inverse_dist_le_two γ hγ hsecond t₀ hv₀ hx hy
  have hInvHolder : HolderOnWith 2 1 c.parameterChart.symm
      (closedBall 0 (1 / 32 : ℝ)) := holderOnWith_one.mpr hInvLip
  have hNlocal : HolderOnWith
      ((16 : NNReal) * (2 : NNReal) ^ (α : ℝ)) α
      (N ∘ c.parameterChart.symm) (closedBall 0 (1 / 32 : ℝ)) := by
    have h := (hnormal.holderOnWith Set.univ).comp hInvHolder
      (fun _ _ ↦ Set.mem_univ _)
    simpa only [Function.comp_def, mul_one] using h
  have hinnerLocal : HolderOnWith
      ((16 : NNReal) * (2 : NNReal) ^ (α : ℝ)) α
      (L ∘ (N ∘ c.parameterChart.symm)) (closedBall 0 (1 / 32 : ℝ)) := by
    have h := (hLlip.holderWith.holderOnWith Set.univ).comp hNlocal
      (fun _ _ ↦ Set.mem_univ _)
    simpa [Function.comp_def] using h
  have hscaleId : ∀ x ∈ closedBall 0 (1 / 32 : ℝ),
      σ x = v₀⁻¹ * L (N (c.parameterChart.symm x)) := by
    intro x hx
    have hxTarget : x ∈ c.parameterChart.target := c.target_uniform_radius hx
    have hcoordinates := c.graph_unit_rotated_tangent_coordinates γ hγ t₀ hv₀pos x hxTarget
    have hsnd := congrArg Prod.snd hcoordinates
    simpa [costaBoundaryProjectionVectorCoordinates, L, innerSL_apply_apply,
      N, v₀, u₀, n₀, σ, smul_eq_mul] using hsnd.symm
  have hscaleLip : LipschitzWith 2 (fun r : ℝ ↦ v₀⁻¹ * r) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq, Real.dist_eq]
    calc
      |v₀⁻¹ * a - v₀⁻¹ * b| = |v₀⁻¹| * |a - b| := by
        rw [← mul_sub, abs_mul]
      _ ≤ 2 * |a - b| := mul_le_mul_of_nonneg_right hv₀inv (abs_nonneg _)
  have hσcomp : HolderOnWith
      ((2 : NNReal) * ((16 : NNReal) * (2 : NNReal) ^ (α : ℝ))) α
      ((fun r : ℝ ↦ v₀⁻¹ * r) ∘ (L ∘ (N ∘ c.parameterChart.symm)))
      (closedBall 0 (1 / 32 : ℝ)) := by
    have h := (hscaleLip.holderWith.holderOnWith Set.univ).comp hinnerLocal
      (fun _ _ ↦ Set.mem_univ _)
    simpa [Function.comp_def, mul_one] using h
  have hσHolder : HolderOnWith
      ((2 : NNReal) * (16 : NNReal) * (2 : NNReal) ^ (α : ℝ)) α σ
      (closedBall 0 (1 / 32 : ℝ)) := by
    intro x hx y hy
    have h := hσcomp.edist_le hx hy
    rw [hscaleId x hx, hscaleId y hy]
    simpa only [Function.comp_def, mul_assoc] using h
  have hσBound : ∀ x ∈ closedBall 0 (1 / 32 : ℝ), |σ x| ≤ 2 := by
    intro x hx
    rw [hscaleId x hx]
    let t : ℝ := c.parameterChart.symm x
    have hunit : ‖N t‖ = 1 := by
      change ‖(‖deriv γ t‖⁻¹ : ℝ) • (Complex.I * deriv γ t)‖ = 1
      have htSpeed := hspeed t
      have htPos : 0 < ‖deriv γ t‖ := lt_of_lt_of_le (by norm_num) htSpeed
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htPos)]
      have hrotate : ‖Complex.I * deriv γ t‖ = ‖deriv γ t‖ := by simp
      rw [hrotate]
      exact inv_mul_cancel₀ (ne_of_gt htPos)
    have hinnerAbs : |inner ℝ n₀ (N t)| ≤ 1 := by
      calc
        |inner ℝ n₀ (N t)| ≤ ‖n₀‖ * ‖N t‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [hn₀, hunit]; norm_num
    change |v₀⁻¹ * L (N t)| ≤ 2
    rw [show L (N t) = inner ℝ n₀ (N t) by simp [L, innerSL_apply_apply]]
    rw [abs_mul]
    exact (mul_le_mul hv₀inv hinnerAbs (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  exact ⟨by simpa only [σ] using hσHolder, by simpa only [σ] using hσBound⟩


end SteklovLean.Costa


noncomputable section
namespace SteklovLean.Costa

open Metric Set
open scoped NNReal Topology ContDiff

lemma holderOnWith_mul_of_bounds
    {α C₁ C₂ M₁ M₂ : NNReal} {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : HolderOnWith C₁ α f s) (hg : HolderOnWith C₂ α g s)
    (hfb : ∀ x ∈ s, |f x| ≤ M₁) (hgb : ∀ x ∈ s, |g x| ≤ M₂) :
    HolderOnWith (M₁ * C₂ + M₂ * C₁) α (fun x ↦ f x * g x) s := by
  let X := {x : ℝ // x ∈ s}
  let f' : X → ℝ := fun x ↦ f x
  let g' : X → ℝ := fun x ↦ g x
  have hproduct : HolderWith (M₁ * C₂ + M₂ * C₁) α
      (fun x : X ↦ f' x * g' x) := by
    apply compactHolderWith_of_dist_bound
    intro x y
    have hfd : |f x - f y| ≤ (C₁ : ℝ) * dist x.val y.val ^ (α : ℝ) := by
      simpa only [Real.dist_eq] using hf.dist_le x.property y.property
    have hgd : |g x - g y| ≤ (C₂ : ℝ) * dist x.val y.val ^ (α : ℝ) := by
      simpa only [Real.dist_eq] using hg.dist_le x.property y.property
    have hdecomp : f x * g x - f y * g y =
        f x * (g x - g y) + (f x - f y) * g y := by ring
    change |f x * g x - f y * g y| ≤
      ((M₁ * C₂ + M₂ * C₁ : NNReal) : ℝ) * dist x y ^ (α : ℝ)
    have hdist : dist x y = dist x.val y.val := rfl
    rw [hdecomp, hdist]
    calc
      |f x * (g x - g y) + (f x - f y) * g y| ≤
          |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
      _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by
        rw [abs_mul, abs_mul]
      _ ≤
          (M₁ : ℝ) * ((C₂ : ℝ) * dist x.val y.val ^ (α : ℝ)) +
            ((C₁ : ℝ) * dist x.val y.val ^ (α : ℝ)) * (M₂ : ℝ) := by
        exact add_le_add
          (mul_le_mul (hfb x x.property) hgd (abs_nonneg _) (by positivity))
          (mul_le_mul hfd (hgb y y.property) (by positivity) (by positivity))
      _ = ((M₁ * C₂ + M₂ * C₁ : NNReal) : ℝ) * dist x.val y.val ^ (α : ℝ) := by
        simp only [NNReal.coe_add, NNReal.coe_mul]
        ring
  intro x hx y hy
  have h := hproduct.edist_le (⟨x, hx⟩ : X) ⟨y, hy⟩
  simpa [X, f', g'] using h

/-- The exact article Robin scale in a genuine flattening chart is Holder.
The scalar coefficient estimate and the unit-normal estimate are both kept
on their actual carriers; the resulting constant is explicit. -/
theorem saddleRescaledBoundaryArticleRobin_flattened_scale_holderOn_chart
    (ε : ℝ) (radius : ℝ → ℝ) (y : ℂ) (t₀ : ℝ)
    (hcurve : ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y))
    (hsecond : ∀ t : ℝ,
      ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2)
    (hspeed : ∀ t : ℝ,
      (1 / 2 : ℝ) ≤ ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖)
    (c : CostaBoundaryProjectionFlatteningChart
      (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀)
    (α Ccoef : NNReal)
    (hcoeff : HolderOnWith Ccoef α
      (fun x : ℝ => costaSaddleNormalizedRobinCoefficientRescaled ε
        (saddleRescaledBoundaryArticleCoordinate ε radius y
          (c.parameterChart.symm x)) - 1)
      (closedBall 0 (1 / 32 : ℝ)))
    (hcoeffError : ∀ x ∈ closedBall 0 (1 / 32 : ℝ),
      |costaSaddleNormalizedRobinCoefficientRescaled ε
        (saddleRescaledBoundaryArticleCoordinate ε radius y (c.parameterChart.symm x)) - 1| ≤ 1)
    (hnormal : HolderWith (16 : NNReal) α
      (fun t : ℝ =>
        (‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖⁻¹ : ℝ) •
          (Complex.I * deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t))) :
    HolderOnWith
      ((2 : NNReal) * ((2 : NNReal) * (16 : NNReal) * (2 : NNReal) ^ (α : ℝ)) +
        (2 : NNReal) * Ccoef) α
      (fun x : ℝ =>
        costaSaddleNormalizedRobinCoefficientRescaled ε
            (saddleRescaledBoundaryArticleCoordinate ε radius y (c.parameterChart.symm x)) *
          (‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)
              (c.parameterChart.symm x)‖⁻¹ *
            deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x)))
      (closedBall 0 (1 / 32 : ℝ)) := by
  let γ : ℝ → ℂ := saddleRescaledBoundaryArticleCoordinate ε radius y
  let robin : ℝ → ℝ := fun x ↦ costaSaddleNormalizedRobinCoefficientRescaled ε
    (γ (c.parameterChart.symm x))
  let σ : ℝ → ℝ := fun x ↦ ‖deriv γ (c.parameterChart.symm x)‖⁻¹ *
    deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x)
  have hcoefLocal : HolderOnWith Ccoef α robin (closedBall 0 (1 / 32 : ℝ)) := by
    intro x hx x₂ hx₂
    have h := hcoeff.edist_le hx hx₂
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq] at h ⊢
    have htranslation :
        (costaSaddleNormalizedRobinCoefficientRescaled ε
          (saddleRescaledBoundaryArticleCoordinate ε radius y
            (c.parameterChart.symm x)) - 1) -
          (costaSaddleNormalizedRobinCoefficientRescaled ε
          (saddleRescaledBoundaryArticleCoordinate ε radius y
              (c.parameterChart.symm x₂)) - 1) =
        costaSaddleNormalizedRobinCoefficientRescaled ε
          (saddleRescaledBoundaryArticleCoordinate ε radius y
            (c.parameterChart.symm x)) -
          costaSaddleNormalizedRobinCoefficientRescaled ε
          (saddleRescaledBoundaryArticleCoordinate ε radius y
              (c.parameterChart.symm x₂)) := by ring
    rw [htranslation] at h
    exact h
  have hcoefLocalBound : ∀ x ∈ closedBall 0 (1 / 32 : ℝ), |robin x| ≤ 2 := by
    intro x hx
    have herr : |robin x - 1| ≤ 1 := by simpa only [robin, γ] using hcoeffError x hx
    calc
      |robin x| = |1 + (robin x - 1)| := by congr 1 <;> ring
      _ ≤ |1| + |robin x - 1| := abs_add_le _ _
      _ ≤ 2 := by norm_num; linarith
  obtain ⟨hσ, hσBound⟩ := c.normal_scale_holderOn γ hcurve hsecond hspeed t₀ α hnormal
  have hproduct := holderOnWith_mul_of_bounds (M₁ := 2) (M₂ := 2)
    hcoefLocal hσ hcoefLocalBound hσBound
  simpa only [robin, σ, γ] using hproduct

/-- Uniformly over the actual small Costa boundary family, the exact scalar
Robin coefficient after flattening is Holder on every genuine central chart.
The radius used by the coefficient, normal, and chart constructions is
identified by uniqueness of the graph-sphere root. -/
theorem saddleRescaledSphereLevel_global_article_boundary_flattened_robin_scale_holder
    (α : NNReal) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, (ContDiff ℝ ∞ radius) ∧
          (ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y)) ∧
          (∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                saddleGraphHeight
                  (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
              (1 / 2 : ℝ) ≤
                ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ∧
              ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2) ∧
          ∀ t₀ : ℝ, ∃ c : CostaBoundaryProjectionFlatteningChart
              (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀,
            HolderOnWith
              ((2 : NNReal) * ((2 : NNReal) * (16 : NNReal) *
                  (2 : NNReal) ^ (α : ℝ)) +
                (2 : NNReal) *
                  (Real.toNNReal (2 * C * ε ^ 2) *
                    (2 : NNReal) ^ (α : ℝ))) α
              (fun x : ℝ =>
                costaSaddleNormalizedRobinCoefficientRescaled ε
                    (saddleRescaledBoundaryArticleCoordinate ε radius y
                      (c.parameterChart.symm x)) *
                  (‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)
                      (c.parameterChart.symm x)‖⁻¹ *
                    deriv (c.parameterChart : ℝ → ℝ)
                      (c.parameterChart.symm x)))
              (closedBall 0 (1 / 32 : ℝ)) ∧
            ∀ x ∈ closedBall 0 (1 / 32 : ℝ),
              |costaSaddleNormalizedRobinCoefficientRescaled ε
                    (saddleRescaledBoundaryArticleCoordinate ε radius y
                      (c.parameterChart.symm x)) *
                  (‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)
                      (c.parameterChart.symm x)‖⁻¹ *
                    deriv (c.parameterChart : ℝ → ℝ)
                      (c.parameterChart.symm x))| ≤ 4 := by
  obtain ⟨C, hC, εcoef, hεcoef, hcoefficient⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_flattened_robin_error_holder
      α hα hα1
  obtain ⟨εnormal, hεnormal, hnormalFamily⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_unit_normal α
      (le_of_lt hα1)
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  let ε₀ : ℝ := min εcoef (min εnormal (min εroot (min 1 (1 / (C + 1)))))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεcoef (lt_min hεnormal (lt_min hεroot (lt_min one_pos (by positivity))))
  have hεcoefLe : ε₀ ≤ εcoef := by dsimp [ε₀]; exact min_le_left _ _
  have hεnormalLe : ε₀ ≤ εnormal := by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hεrootLe : ε₀ ≤ εroot := by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεoneLe : ε₀ ≤ 1 := by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεboundLe : ε₀ ≤ 1 / (C + 1) := by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  refine ⟨C, hC, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεcoef' : ε < εcoef := lt_of_lt_of_le hεsmall hεcoefLe
  have hεnormal' : ε < εnormal := lt_of_lt_of_le hεsmall hεnormalLe
  have hεroot' : ε < εroot := lt_of_lt_of_le hεsmall hεrootLe
  have hεone : ε < 1 := lt_of_lt_of_le hεsmall hεoneLe
  have hεbound : ε < 1 / (C + 1) := lt_of_lt_of_le hεsmall hεboundLe
  have hεsq : ε ^ 2 ≤ ε := by nlinarith [sq_nonneg (ε - 1)]
  have hCε : C * ε < C / (C + 1) := by
    calc
      C * ε < C * (1 / (C + 1)) := mul_lt_mul_of_pos_left hεbound hC
      _ = C / (C + 1) := by ring
  have hfrac : C / (C + 1) < 1 := by
    apply (div_lt_iff₀ (by linarith : 0 < C + 1)).2
    linarith
  have hcoefficientErrorLtOne : C * ε ^ 2 < 1 := by
    calc
      C * ε ^ 2 ≤ C * ε := mul_le_mul_of_nonneg_left hεsq (le_of_lt hC)
      _ < C / (C + 1) := hCε
      _ < 1 := hfrac
  obtain ⟨radiusCoef, hradiusCoef, _hperiodCoef, hcurveCoef,
      hspecCoef, hchartsCoef⟩ := hcoefficient ε hε hεcoef' y hy
  obtain ⟨radiusNormal, _hradiusNormal, _hperiodNormal, hspecNormal,
      _hcurveNormal, _hcurvePeriodNormal, _hspeedNormal, _htangentNormal,
      _hunitNormal, hnormalHolderNormal⟩ :=
    hnormalFamily ε hε hεnormal' y hy
  have hradiusEq : radiusCoef = radiusNormal := by
    funext t
    have hdirectionNorm : ‖saddleUnitCircleDirection y t‖ = 1 :=
      saddleUnitCircleDirection_norm hy t
    obtain ⟨_r₀, _hr₀, hunique⟩ := hroot ε hε hεroot'
      (saddleUnitCircleDirection y t) hdirectionNorm
    have hcoefRoot : radiusCoef t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusCoef t • saddleUnitCircleDirection y t) ∈
          saddleHorizontalChart.target ∧
        ‖ε • (radiusCoef t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusCoef t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 :=
      ⟨(hspecCoef t).1, (hspecCoef t).2.1, (hspecCoef t).2.2.1⟩
    have hnormalRoot : radiusNormal t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusNormal t • saddleUnitCircleDirection y t) ∈
          saddleHorizontalChart.target ∧
        ‖ε • (radiusNormal t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusNormal t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 :=
      hspecNormal t
    exact (hunique (radiusCoef t) hcoefRoot).trans
      (hunique (radiusNormal t) hnormalRoot).symm
  have hnormalHolderCoef : HolderWith (16 : NNReal) α
      (fun t : ℝ =>
        (‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusCoef y) t‖⁻¹ : ℝ) •
          (Complex.I * deriv (saddleRescaledBoundaryArticleCoordinate ε radiusCoef y) t)) := by
    have hnormalFormula : HolderWith (16 : NNReal) α
        (fun t : ℝ =>
          (‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusNormal y) t‖⁻¹ : ℝ) •
            (Complex.I * deriv (saddleRescaledBoundaryArticleCoordinate ε radiusNormal y) t)) := by
      change HolderWith (16 : NNReal) α
        (fun t : ℝ =>
          (‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusNormal y) t‖⁻¹ : ℝ) •
            (Complex.I * deriv (saddleRescaledBoundaryArticleCoordinate ε radiusNormal y) t))
        at hnormalHolderNormal
      exact hnormalHolderNormal
    simpa only [hradiusEq] using hnormalFormula
  refine ⟨radiusCoef, hradiusCoef, hcurveCoef, hspecCoef, ?_⟩
  intro t₀
  rcases hchartsCoef t₀ with ⟨c, hcoeffHolder, hcoeffBound⟩
  have hspeedAll : ∀ t : ℝ, (1 / 2 : ℝ) ≤
      ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusCoef y) t‖ :=
    fun t ↦ (hspecCoef t).2.2.2.1
  have hsecond : ∀ t : ℝ,
      ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radiusCoef y)) t‖ ≤ 2 :=
    fun t ↦ (hspecCoef t).2.2.2.2
  have hcoeffErrorOne : ∀ x ∈ closedBall 0 (1 / 32 : ℝ),
      |costaSaddleNormalizedRobinCoefficientRescaled ε
        (saddleRescaledBoundaryArticleCoordinate ε radiusCoef y
          (c.parameterChart.symm x)) - 1| ≤ 1 := by
    intro x hx
    exact (hcoeffBound x hx).trans (le_of_lt hcoefficientErrorLtOne)
  have hscaleHolder := saddleRescaledBoundaryArticleRobin_flattened_scale_holderOn_chart
    ε radiusCoef y t₀ hcurveCoef hsecond hspeedAll c α
    (Real.toNNReal (2 * C * ε ^ 2) * (2 : NNReal) ^ (α : ℝ))
    hcoeffHolder hcoeffErrorOne hnormalHolderCoef
  obtain ⟨_, hσBound⟩ := c.normal_scale_holderOn
    (saddleRescaledBoundaryArticleCoordinate ε radiusCoef y)
    hcurveCoef hsecond hspeedAll t₀ α hnormalHolderCoef
  have hcoefficientBound : ∀ x ∈ closedBall 0 (1 / 32 : ℝ),
      |costaSaddleNormalizedRobinCoefficientRescaled ε
        (saddleRescaledBoundaryArticleCoordinate ε radiusCoef y
          (c.parameterChart.symm x))| ≤ 2 := by
    intro x hx
    calc
      |costaSaddleNormalizedRobinCoefficientRescaled ε
          (saddleRescaledBoundaryArticleCoordinate ε radiusCoef y
            (c.parameterChart.symm x))| =
        |1 + (costaSaddleNormalizedRobinCoefficientRescaled ε
          (saddleRescaledBoundaryArticleCoordinate ε radiusCoef y
            (c.parameterChart.symm x)) - 1)| := by congr 1 <;> ring
      _ ≤ |1| + |costaSaddleNormalizedRobinCoefficientRescaled ε
          (saddleRescaledBoundaryArticleCoordinate ε radiusCoef y
            (c.parameterChart.symm x)) - 1| := abs_add_le _ _
      _ ≤ 2 := by
        have h := hcoeffErrorOne x hx
        norm_num at h ⊢
        linarith
  have hscaleBound : ∀ x ∈ closedBall 0 (1 / 32 : ℝ),
      |costaSaddleNormalizedRobinCoefficientRescaled ε
          (saddleRescaledBoundaryArticleCoordinate ε radiusCoef y
            (c.parameterChart.symm x)) *
        (‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusCoef y)
            (c.parameterChart.symm x)‖⁻¹ *
          deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x))| ≤ 4 := by
    intro x hx
    calc
      |costaSaddleNormalizedRobinCoefficientRescaled ε
          (saddleRescaledBoundaryArticleCoordinate ε radiusCoef y
            (c.parameterChart.symm x)) *
        (‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusCoef y)
            (c.parameterChart.symm x)‖⁻¹ *
          deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x))| =
        |costaSaddleNormalizedRobinCoefficientRescaled ε
            (saddleRescaledBoundaryArticleCoordinate ε radiusCoef y
              (c.parameterChart.symm x))| *
          |‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusCoef y)
              (c.parameterChart.symm x)‖⁻¹ *
            deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x)| := abs_mul _ _
      _ ≤ 2 * 2 := mul_le_mul
        (hcoefficientBound x hx) (hσBound x hx) (abs_nonneg _) (by norm_num)
      _ ≤ 4 := by norm_num
  exact ⟨c, hscaleHolder, hscaleBound⟩

lemma holderOnWith_mul_of_bounds_local
    {α C₁ C₂ M₁ M₂ : NNReal} {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : HolderOnWith C₁ α f s) (hg : HolderOnWith C₂ α g s)
    (hfb : ∀ x ∈ s, |f x| ≤ M₁) (hgb : ∀ x ∈ s, |g x| ≤ M₂) :
    HolderOnWith (M₁ * C₂ + M₂ * C₁) α (fun x ↦ f x * g x) s := by
  let X := {x : ℝ // x ∈ s}
  let f' : X → ℝ := fun x ↦ f x
  let g' : X → ℝ := fun x ↦ g x
  have hproduct : HolderWith (M₁ * C₂ + M₂ * C₁) α
      (fun x : X ↦ f' x * g' x) := by
    apply compactHolderWith_of_dist_bound
    intro x y
    have hfd : |f x - f y| ≤ (C₁ : ℝ) * dist x.val y.val ^ (α : ℝ) := by
      simpa only [Real.dist_eq] using hf.dist_le x.property y.property
    have hgd : |g x - g y| ≤ (C₂ : ℝ) * dist x.val y.val ^ (α : ℝ) := by
      simpa only [Real.dist_eq] using hg.dist_le x.property y.property
    have hdecomp : f x * g x - f y * g y =
        f x * (g x - g y) + (f x - f y) * g y := by ring
    change |f x * g x - f y * g y| ≤
      ((M₁ * C₂ + M₂ * C₁ : NNReal) : ℝ) * dist x y ^ (α : ℝ)
    rw [hdecomp]
    calc
      |f x * (g x - g y) + (f x - f y) * g y| ≤
          |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
      _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by
        rw [abs_mul, abs_mul]
      _ ≤ (M₁ : ℝ) * ((C₂ : ℝ) * dist x.val y.val ^ (α : ℝ)) +
          ((C₁ : ℝ) * dist x.val y.val ^ (α : ℝ)) * (M₂ : ℝ) := by
        exact add_le_add
          (mul_le_mul (hfb x x.property) hgd (abs_nonneg _) (by positivity))
          (mul_le_mul hfd (hgb y y.property) (by positivity) (by positivity))
      _ = ((M₁ * C₂ + M₂ * C₁ : NNReal) : ℝ) *
          dist x.val y.val ^ (α : ℝ) := by
        simp only [NNReal.coe_add, NNReal.coe_mul]
        ring
  intro x hx y hy
  have h := hproduct.edist_le (⟨x, hx⟩ : X) ⟨y, hy⟩
  simpa [X, f', g'] using h

/-- Holder control of both coefficients of the exact Robin conormal after
the shear. The scalar `q` is the actual article coefficient times the actual
normal projection scale; graph slope and Hessian bounds remain explicit. -/
theorem CostaBoundaryProjectionFlatteningChart.robin_vector_components_holderOn
    {γ : ℝ → ℂ} {t₀ : ℝ}
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (α Cq : NNReal) (hα : α ≤ 1) (q : ℝ → ℝ)
    (hq : HolderOnWith Cq α q (closedBall 0 (1 / 32 : ℝ)))
    (hqBound : ∀ x ∈ closedBall 0 (1 / 32 : ℝ), |q x| ≤ 4)
    (hgraphSlope : ∀ x ∈ closedBall 0 (1 / 32 : ℝ),
      |deriv c.graphFunction x| ≤ 1)
    (hgraphSecond : ∀ x ∈ closedBall 0 (1 / 32 : ℝ),
      ‖iteratedDeriv 2 c.graphFunction x‖ ≤ 32) :
    HolderOnWith ((4 : NNReal) * 32 + (1 : NNReal) * Cq) α
        (fun x : ℝ => q x * (-deriv c.graphFunction x))
        (closedBall 0 (1 / 32 : ℝ)) ∧
      HolderOnWith ((4 : NNReal) * 64 + (2 : NNReal) * Cq) α
        (fun x : ℝ => q x * (1 + (deriv c.graphFunction x) ^ 2))
        (closedBall 0 (1 / 32 : ℝ)) := by
  let slope : ℝ → ℝ := deriv c.graphFunction
  let J : Set ℝ := closedBall 0 (1 / 32 : ℝ)
  have hslopeHolder : HolderOnWith 32 α slope J := by
    simpa only [slope, J] using c.graph_deriv_holderOn α hα hgraphSecond
  have hslopeBound : ∀ x ∈ J, |slope x| ≤ 1 := by
    simpa only [slope, J] using hgraphSlope
  have hnegSlopeBound : ∀ x ∈ J, |(-slope x)| ≤ 1 := by
    intro x hx
    rw [abs_neg]
    exact hslopeBound x hx
  have hnegSlopeHolder : HolderOnWith 32 α (fun x ↦ -slope x) J := by
    intro x hx y hy
    simpa only [edist_neg_neg] using hslopeHolder.edist_le hx hy
  have hfirst := holderOnWith_mul_of_bounds_local
    (M₁ := 4) (M₂ := 1) hq hnegSlopeHolder hqBound (by simpa [J] using hnegSlopeBound)
  have hsquareHolder := holderOnWith_mul_of_bounds_local
    (M₁ := 1) (M₂ := 1) hslopeHolder hslopeHolder hslopeBound hslopeBound
  have hfactorHolder : HolderOnWith 64 α
      (fun x : ℝ => 1 + slope x ^ 2) J := by
    intro x hx y hy
    calc
      edist (1 + slope x ^ 2) (1 + slope y ^ 2) ≤
          edist (1 : ℝ) 1 + edist (slope x ^ 2) (slope y ^ 2) :=
        edist_add_add_le (1 : ℝ) (slope x ^ 2) (1 : ℝ) (slope y ^ 2)
      _ = edist (slope x ^ 2) (slope y ^ 2) := by simp
      _ ≤ 64 * edist x y ^ (α : ℝ) := by
        convert hsquareHolder.edist_le hx hy using 1 <;> norm_num [pow_two]
  have hfactorBound : ∀ x ∈ J, |1 + slope x ^ 2| ≤ 2 := by
    intro x hx
    have hSlopeAbs := hslopeBound x hx
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 + slope x ^ 2)]
    have hSlopeLe : -1 ≤ slope x ∧ slope x ≤ 1 := abs_le.mp hSlopeAbs
    nlinarith
  have hsecond := holderOnWith_mul_of_bounds_local
    (M₁ := 4) (M₂ := 2) hq hfactorHolder hqBound hfactorBound
  constructor
  · simpa only [slope, J] using hfirst
  · simpa only [slope, J] using hsecond


end SteklovLean.Costa


