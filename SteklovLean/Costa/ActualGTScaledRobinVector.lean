module

public import SteklovLean.Costa.ExternalObliqueSchauder
public import SteklovLean.Costa.SaddleBoundaryChartCompatibility
public import SteklovLean.Costa.SaddleRobinFlattenedNormalScaleHolder
public import SteklovLean.Costa.SaddleRobinPositiveFlattening

@[expose] public section

/-! Transport the actual flattened Robin vector to the fixed GT interval.
The inverse spatial dilation appears in both the vector bounds and the
obliqueness lower bound. -/

noncomputable section
namespace SteklovLean.Costa

open Set
open scoped NNReal ContDiff

/-- The article-normalized Robin coefficient times the tangent-chart speed
factor on an actual Costa boundary chart. -/
def costaArticleRobinScaleOnTangentChart
    (ε t₀ : ℝ) (γ : ℝ → ℂ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀) : ℝ → ℝ :=
  fun x => costaSaddleNormalizedRobinCoefficientRescaled ε
      (γ (c.parameterChart.symm x)) *
    (‖deriv γ (c.parameterChart.symm x)‖⁻¹ *
      deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x))

/-- Under the final GT dilation, an article Robin vector is composed with
`x ↦ rho*x` and divided by `rho`. Its component bounds and obliqueness lower
bound scale by `rho⁻¹`; its Holder coefficient scales by
`rho⁻¹ * rho^alpha`. -/
theorem costaGTScaledRobinVector_controls
    (α : ℝ≥0) (ρ B₁ B₂ μ : ℝ) (H₁ H₂ : ℝ≥0)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (β₁ β₂ : ℝ → ℝ)
    (hβ₁ : ∀ x ∈ costaGTBoundaryInterval, |β₁ x| ≤ B₁)
    (hβ₂ : ∀ x ∈ costaGTBoundaryInterval, |β₂ x| ≤ B₂)
    (hβ₂oblique : ∀ x ∈ costaGTBoundaryInterval, μ ≤ β₂ x)
    (hβ₁Holder : HolderOnWith H₁ α β₁ costaGTBoundaryInterval)
    (hβ₂Holder : HolderOnWith H₂ α β₂ costaGTBoundaryInterval) :
    HolderOnWith
      (Real.toNNReal (ρ⁻¹) *
        (H₁ * (Real.toNNReal ρ) ^ (α : ℝ))) α
      (costaGTScaledBeta1 ρ β₁) costaGTBoundaryInterval ∧
    HolderOnWith
      (Real.toNNReal (ρ⁻¹) *
        (H₂ * (Real.toNNReal ρ) ^ (α : ℝ))) α
      (costaGTScaledBeta2 ρ β₂) costaGTBoundaryInterval ∧
    (∀ x ∈ costaGTBoundaryInterval,
      |costaGTScaledBeta1 ρ β₁ x| ≤ B₁ / ρ ∧
      |costaGTScaledBeta2 ρ β₂ x| ≤ B₂ / ρ ∧
      μ / ρ ≤ costaGTScaledBeta2 ρ β₂ x) := by
  let I : Set ℝ := costaGTBoundaryInterval
  let dilate : ℝ → ℝ := fun x => ρ * x
  let L : ℝ≥0 := Real.toNNReal ρ
  let D : ℝ≥0 := Real.toNNReal (ρ⁻¹)
  have hρleOne : ρ ≤ 1 := by linarith
  have hLcoe : (L : ℝ) = ρ := Real.coe_toNNReal _ hρ.le
  have hDcoe : (D : ℝ) = ρ⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hρ.le)
  have hmap : MapsTo dilate I I := by
    intro x hx
    have hxabs : |x| ≤ 1 / 32 := abs_le.mpr (by
      simpa [I, costaGTBoundaryInterval] using hx)
    have hscaled : |ρ * x| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos hρ]
      calc
        ρ * |x| ≤ ρ * (1 / 32) := mul_le_mul_of_nonneg_left hxabs hρ.le
        _ ≤ 1 / 32 := by nlinarith [hρleOne]
    change ρ * x ∈ I
    have hh := abs_le.mp hscaled
    simpa [I, costaGTBoundaryInterval] using hh
  have hDilationLip : LipschitzWith L dilate := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    calc
      |ρ * x - ρ * y| = ρ * |x - y| := by
        rw [show ρ * x - ρ * y = ρ * (x - y) by ring,
          abs_mul, abs_of_pos hρ]
      _ = (L : ℝ) * |x - y| := by rw [hLcoe]
      _ ≤ (L : ℝ) * |x - y| := le_rfl
  have hDilationHolder : HolderOnWith L 1 dilate I :=
    hDilationLip.holderWith.holderOnWith I
  have hInverseDilationLip : LipschitzWith D (fun z : ℝ => ρ⁻¹ * z) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    calc
      |ρ⁻¹ * x - ρ⁻¹ * y| = |ρ⁻¹| * |x - y| := by
        rw [show ρ⁻¹ * x - ρ⁻¹ * y = ρ⁻¹ * (x - y) by ring, abs_mul]
      _ = (D : ℝ) * |x - y| := by
        rw [hDcoe, abs_of_pos (inv_pos.mpr hρ)]
      _ ≤ (D : ℝ) * |x - y| := le_rfl
  have hInverseDilationHolder :
      HolderWith D 1 (fun z : ℝ => ρ⁻¹ * z) := hInverseDilationLip.holderWith
  have hscaled₁Composed : HolderOnWith (H₁ * L ^ (α : ℝ)) α
      (β₁ ∘ dilate) I := by
    simpa only [mul_one] using hβ₁Holder.comp hDilationHolder hmap
  have hscaled₂Composed : HolderOnWith (H₂ * L ^ (α : ℝ)) α
      (β₂ ∘ dilate) I := by
    simpa only [mul_one] using hβ₂Holder.comp hDilationHolder hmap
  have hscaled₁ : HolderOnWith (D * (H₁ * L ^ (α : ℝ))) α
      (costaGTScaledBeta1 ρ β₁) I := by
    have h := hInverseDilationHolder.comp_holderOnWith hscaled₁Composed
    have h' : HolderOnWith (D * (H₁ * L ^ (α : ℝ))) α
        (fun x => ρ⁻¹ * β₁ (ρ * x)) I := by
      simpa only [Function.comp_def, dilate, NNReal.coe_one, one_mul,
        mul_one, NNReal.rpow_one, mul_assoc] using h
    have heq (x : ℝ) : costaGTScaledBeta1 ρ β₁ x = ρ⁻¹ * β₁ (ρ * x) := by
      simp [costaGTScaledBeta1, div_eq_mul_inv]
      ring
    intro x hx y hy
    rw [heq x, heq y]
    exact h' x hx y hy
  have hscaled₂ : HolderOnWith (D * (H₂ * L ^ (α : ℝ))) α
      (costaGTScaledBeta2 ρ β₂) I := by
    have h := hInverseDilationHolder.comp_holderOnWith hscaled₂Composed
    have h' : HolderOnWith (D * (H₂ * L ^ (α : ℝ))) α
        (fun x => ρ⁻¹ * β₂ (ρ * x)) I := by
      simpa only [Function.comp_def, dilate, NNReal.coe_one, one_mul,
        mul_one, NNReal.rpow_one, mul_assoc] using h
    have heq (x : ℝ) : costaGTScaledBeta2 ρ β₂ x = ρ⁻¹ * β₂ (ρ * x) := by
      simp [costaGTScaledBeta2, div_eq_mul_inv]
      ring
    intro x hx y hy
    rw [heq x, heq y]
    exact h' x hx y hy
  refine ⟨?_, ?_, ?_⟩
  · simpa only [D, L, mul_assoc] using hscaled₁
  · simpa only [D, L, mul_assoc] using hscaled₂
  · intro x hx
    have hxρ : ρ * x ∈ I := hmap hx
    have hβ₁bound := hβ₁ (ρ * x) hxρ
    have hβ₂bound := hβ₂ (ρ * x) hxρ
    have hβ₂positive := hβ₂oblique (ρ * x) hxρ
    have hρinv : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
    have hβ₁scale :
        |costaGTScaledBeta1 ρ β₁ x| = |β₁ (ρ * x)| / ρ := by
      simp [costaGTScaledBeta1, abs_div, abs_of_pos hρ]
    have hβ₂scale :
        |costaGTScaledBeta2 ρ β₂ x| = |β₂ (ρ * x)| / ρ := by
      simp [costaGTScaledBeta2, abs_div, abs_of_pos hρ]
    have hβ₂obliqueScale :
        costaGTScaledBeta2 ρ β₂ x = β₂ (ρ * x) / ρ := by
      rfl
    rw [hβ₁scale, hβ₂scale, hβ₂obliqueScale]
    exact ⟨div_le_div_of_nonneg_right hβ₁bound hρ.le,
      div_le_div_of_nonneg_right hβ₂bound hρ.le,
      div_le_div_of_nonneg_right hβ₂positive hρ.le⟩

/-- Rebase a Robin vector already controlled at radius `1/8` to the smaller
collar radius used by an actual one-sided solution chart. The factor `8*rho`
maps the GT interval into itself, and the inverse factor is retained exactly
in both the Holder constants and obliqueness bound. -/
theorem costaGTScaledRobinVector_controls_from_eighth
    (α : ℝ≥0) (ρ : ℝ) (H₁ H₂ B₁ B₂ : ℝ≥0) (μ : ℝ)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (β₁ β₂ : ℝ → ℝ)
    (hβ₁Holder : HolderOnWith H₁ α
      (costaGTScaledBeta1 (1 / 8) β₁) costaGTBoundaryInterval)
    (hβ₂Holder : HolderOnWith H₂ α
      (costaGTScaledBeta2 (1 / 8) β₂) costaGTBoundaryInterval)
    (hβ₁Bound : ∀ x ∈ costaGTBoundaryInterval,
      |costaGTScaledBeta1 (1 / 8) β₁ x| ≤ (B₁ : ℝ))
    (hβ₂Bound : ∀ x ∈ costaGTBoundaryInterval,
      |costaGTScaledBeta2 (1 / 8) β₂ x| ≤ (B₂ : ℝ))
    (hβ₂Oblique : ∀ x ∈ costaGTBoundaryInterval,
      μ ≤ costaGTScaledBeta2 (1 / 8) β₂ x) :
    HolderOnWith
      (Real.toNNReal ((8 * ρ)⁻¹) *
        (H₁ * (Real.toNNReal (8 * ρ)) ^ (α : ℝ))) α
      (costaGTScaledBeta1 ρ β₁) costaGTBoundaryInterval ∧
    HolderOnWith
      (Real.toNNReal ((8 * ρ)⁻¹) *
        (H₂ * (Real.toNNReal (8 * ρ)) ^ (α : ℝ))) α
      (costaGTScaledBeta2 ρ β₂) costaGTBoundaryInterval ∧
    (∀ x ∈ costaGTBoundaryInterval,
      |costaGTScaledBeta1 ρ β₁ x| ≤ B₁ / (8 * ρ) ∧
      |costaGTScaledBeta2 ρ β₂ x| ≤ B₂ / (8 * ρ) ∧
      μ / (8 * ρ) ≤ costaGTScaledBeta2 ρ β₂ x) := by
  let scaleFactor : ℝ := 8 * ρ
  let L : ℝ≥0 := Real.toNNReal scaleFactor
  let D : ℝ≥0 := Real.toNNReal (scaleFactor⁻¹)
  let I : Set ℝ := costaGTBoundaryInterval
  have hscaleFactorpos : 0 < scaleFactor := by dsimp [scaleFactor]; positivity
  have hscaleFactorle : scaleFactor ≤ 1 := by dsimp [scaleFactor]; nlinarith
  have hLcoe : (L : ℝ) = scaleFactor := Real.coe_toNNReal _ hscaleFactorpos.le
  have hDcoe : (D : ℝ) = scaleFactor⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hscaleFactorpos.le)
  have hmap : MapsTo (fun x : ℝ => scaleFactor * x) I I := by
    intro x hx
    have hxabs : |x| ≤ 1 / 32 := abs_le.mpr (by
      simpa [I, costaGTBoundaryInterval] using hx)
    have hscaled : |scaleFactor * x| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos hscaleFactorpos]
      calc
        scaleFactor * |x| ≤ scaleFactor * (1 / 32) := mul_le_mul_of_nonneg_left hxabs hscaleFactorpos.le
        _ ≤ 1 * (1 / 32) := mul_le_mul_of_nonneg_right hscaleFactorle (by norm_num)
        _ = 1 / 32 := by ring
    change scaleFactor * x ∈ I
    have hpair := abs_le.mp hscaled
    simpa [I, costaGTBoundaryInterval] using hpair
  have hlinLip : LipschitzWith L (fun x : ℝ => scaleFactor * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    calc
      |scaleFactor * x - scaleFactor * y| = scaleFactor * |x - y| := by
        rw [show scaleFactor * x - scaleFactor * y = scaleFactor * (x - y) by ring,
          abs_mul, abs_of_pos hscaleFactorpos]
      _ = (L : ℝ) * |x - y| := by rw [hLcoe]
      _ ≤ (L : ℝ) * |x - y| := le_rfl
  have hlinHolder : HolderOnWith L 1 (fun x : ℝ => scaleFactor * x) I :=
    hlinLip.holderWith.holderOnWith I
  have hscaleLip : LipschitzWith D (fun x : ℝ => scaleFactor⁻¹ * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    calc
      |scaleFactor⁻¹ * x - scaleFactor⁻¹ * y| = |scaleFactor⁻¹| * |x - y| := by
        rw [show scaleFactor⁻¹ * x - scaleFactor⁻¹ * y = scaleFactor⁻¹ * (x - y) by ring, abs_mul]
      _ = (D : ℝ) * |x - y| := by
        rw [hDcoe, abs_of_pos (inv_pos.mpr hscaleFactorpos)]
      _ ≤ (D : ℝ) * |x - y| := le_rfl
  have hscaleHolder : HolderWith D 1 (fun x : ℝ => scaleFactor⁻¹ * x) :=
    hscaleLip.holderWith
  have hcomposed₁ : HolderOnWith (H₁ * L ^ (α : ℝ)) α
      (costaGTScaledBeta1 (1 / 8) β₁ ∘ fun x : ℝ => scaleFactor * x) I := by
    simpa only [mul_one] using hβ₁Holder.comp hlinHolder hmap
  have hcomposed₂ : HolderOnWith (H₂ * L ^ (α : ℝ)) α
      (costaGTScaledBeta2 (1 / 8) β₂ ∘ fun x : ℝ => scaleFactor * x) I := by
    simpa only [mul_one] using hβ₂Holder.comp hlinHolder hmap
  have hscaled₁ : HolderOnWith (D * (H₁ * L ^ (α : ℝ))) α
      (fun x => scaleFactor⁻¹ * costaGTScaledBeta1 (1 / 8) β₁ (scaleFactor * x)) I := by
    have h := hscaleHolder.comp_holderOnWith hcomposed₁
    simpa only [Function.comp_def, NNReal.coe_one, one_mul, mul_one,
      NNReal.rpow_one, mul_assoc] using h
  have hscaled₂ : HolderOnWith (D * (H₂ * L ^ (α : ℝ))) α
      (fun x => scaleFactor⁻¹ * costaGTScaledBeta2 (1 / 8) β₂ (scaleFactor * x)) I := by
    have h := hscaleHolder.comp_holderOnWith hcomposed₂
    simpa only [Function.comp_def, NNReal.coe_one, one_mul, mul_one,
      NNReal.rpow_one, mul_assoc] using h
  have hformula₁ (x : ℝ) :
      costaGTScaledBeta1 ρ β₁ x = scaleFactor⁻¹ * costaGTScaledBeta1 (1 / 8) β₁ (scaleFactor * x) := by
    dsimp [costaGTScaledBeta1, scaleFactor]
    field_simp [ne_of_gt hρ]
  have hformula₂ (x : ℝ) :
      costaGTScaledBeta2 ρ β₂ x = scaleFactor⁻¹ * costaGTScaledBeta2 (1 / 8) β₂ (scaleFactor * x) := by
    dsimp [costaGTScaledBeta2, scaleFactor]
    field_simp [ne_of_gt hρ]
  have hnew₁ : HolderOnWith (D * (H₁ * L ^ (α : ℝ))) α
      (costaGTScaledBeta1 ρ β₁) I := by
    intro x hx y hy
    rw [hformula₁ x, hformula₁ y]
    exact hscaled₁ x hx y hy
  have hnew₂ : HolderOnWith (D * (H₂ * L ^ (α : ℝ))) α
      (costaGTScaledBeta2 ρ β₂) I := by
    intro x hx y hy
    rw [hformula₂ x, hformula₂ y]
    exact hscaled₂ x hx y hy
  refine ⟨?_, ?_, ?_⟩
  · simpa [D, L, scaleFactor, mul_assoc] using hnew₁
  · simpa [D, L, scaleFactor, mul_assoc] using hnew₂
  · intro x hx
    have hxscaleFactor : scaleFactor * x ∈ I := hmap hx
    have hbound₁ := hβ₁Bound (scaleFactor * x) hxscaleFactor
    have hbound₂ := hβ₂Bound (scaleFactor * x) hxscaleFactor
    have hoblique := hβ₂Oblique (scaleFactor * x) hxscaleFactor
    have hformula₁' : |costaGTScaledBeta1 ρ β₁ x| =
        |costaGTScaledBeta1 (1 / 8) β₁ (scaleFactor * x)| / scaleFactor := by
      rw [hformula₁ x, abs_mul, abs_of_pos (inv_pos.mpr hscaleFactorpos)]
      simp [div_eq_mul_inv]
      ring
    have hformula₂' : |costaGTScaledBeta2 ρ β₂ x| =
        |costaGTScaledBeta2 (1 / 8) β₂ (scaleFactor * x)| / scaleFactor := by
      rw [hformula₂ x, abs_mul, abs_of_pos (inv_pos.mpr hscaleFactorpos)]
      simp [div_eq_mul_inv]
      ring
    rw [hformula₁', hformula₂']
    have hμ : μ / scaleFactor ≤ costaGTScaledBeta2 ρ β₂ x := by
      rw [hformula₂ x]
      calc
        μ / scaleFactor ≤
            costaGTScaledBeta2 (1 / 8) β₂ (scaleFactor * x) / scaleFactor :=
          div_le_div_of_nonneg_right hoblique hscaleFactorpos.le
        _ = scaleFactor⁻¹ * costaGTScaledBeta2 (1 / 8) β₂ (scaleFactor * x) := by ring
    refine ⟨?_, ?_, ?_⟩
    · exact div_le_div_of_nonneg_right hbound₁ hscaleFactorpos.le
    · exact div_le_div_of_nonneg_right hbound₂ hscaleFactorpos.le
    · simpa [scaleFactor] using hμ

/-- The actual article Robin vector on a genuine tangent-normal flattening
chart has uniform pointwise controls after fixing the GT radius to `1/8`.
The input Holder and positivity estimates are on the actual article chart;
the proof derives both shear components from the graph and then applies the
inverse-dilation transport. -/
theorem costaActualGTRobinVector_fixedChart_controls
    (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (ε t₀ : ℝ) (γ : ℝ → ℂ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (Cq : ℝ≥0)
    (hcurve : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (hspeed₀ : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hqHolder : HolderOnWith Cq α
      (costaArticleRobinScaleOnTangentChart ε t₀ γ c)
      (Metric.closedBall 0 (1 / 32 : ℝ)))
    (hqBound : ∀ x ∈ Metric.closedBall 0 (1 / 32 : ℝ),
      |costaArticleRobinScaleOnTangentChart ε t₀ γ c x| ≤ 4)
    (hqLower : ∀ x ∈ Metric.closedBall 0 (1 / 32 : ℝ),
      (1 / 8 : ℝ) ≤ costaArticleRobinScaleOnTangentChart ε t₀ γ c x) :
    HolderOnWith
      (Real.toNNReal (8 : ℝ) *
        (((4 : ℝ≥0) * 32 + (1 : ℝ≥0) * Cq) *
          (Real.toNNReal (1 / 8 : ℝ)) ^ (α : ℝ))) α
      (costaGTScaledBeta1 (1 / 8)
        (costaGTActualFlattenedRobinBeta1 c.graphFunction
          (costaArticleRobinScaleOnTangentChart ε t₀ γ c)))
      costaGTBoundaryInterval ∧
    HolderOnWith
      (Real.toNNReal (8 : ℝ) *
        (((4 : ℝ≥0) * 64 + (2 : ℝ≥0) * Cq) *
          (Real.toNNReal (1 / 8 : ℝ)) ^ (α : ℝ))) α
      (costaGTScaledBeta2 (1 / 8)
        (costaGTActualFlattenedRobinBeta2 c.graphFunction
          (costaArticleRobinScaleOnTangentChart ε t₀ γ c)))
      costaGTBoundaryInterval ∧
    (∀ x ∈ costaGTBoundaryInterval,
      |costaGTScaledBeta1 (1 / 8)
        (costaGTActualFlattenedRobinBeta1 c.graphFunction
          (costaArticleRobinScaleOnTangentChart ε t₀ γ c)) x| ≤ 32 ∧
      |costaGTScaledBeta2 (1 / 8)
        (costaGTActualFlattenedRobinBeta2 c.graphFunction
          (costaArticleRobinScaleOnTangentChart ε t₀ γ c)) x| ≤ 64 ∧
      1 ≤ costaGTScaledBeta2 (1 / 8)
        (costaGTActualFlattenedRobinBeta2 c.graphFunction
          (costaArticleRobinScaleOnTangentChart ε t₀ γ c)) x) := by
  let q := costaArticleRobinScaleOnTangentChart ε t₀ γ c
  let J : Set ℝ := Metric.closedBall 0 (1 / 32 : ℝ)
  let I : Set ℝ := costaGTBoundaryInterval
  let β₁ := costaGTActualFlattenedRobinBeta1 c.graphFunction q
  let β₂ := costaGTActualFlattenedRobinBeta2 c.graphFunction q
  let H₁ : ℝ≥0 := (4 : ℝ≥0) * 32 + (1 : ℝ≥0) * Cq
  let H₂ : ℝ≥0 := (4 : ℝ≥0) * 64 + (2 : ℝ≥0) * Cq
  have hI : I = J := by
    ext x
    simp [I, J, costaGTBoundaryInterval, Metric.mem_closedBall,
      dist_eq_norm, Real.norm_eq_abs, abs_le]
  have hgraphSlopeNorm := CostaBoundaryProjectionFlatteningChart.graph_deriv_norm_le_one
    γ hcurve hsecond t₀ hspeed₀ c
  have hgraphSlope : ∀ x ∈ J, |deriv c.graphFunction x| ≤ 1 := by
    intro x hx
    simpa only [Real.norm_eq_abs] using hgraphSlopeNorm x hx
  have hgraphSecond := CostaBoundaryProjectionFlatteningChart.graph_iteratedDeriv_two_norm_le_32
    γ hcurve hsecond t₀ hspeed₀ c
  have hgraphSecond' : ∀ x ∈ J,
      ‖iteratedDeriv 2 c.graphFunction x‖ ≤ 32 := by
    simpa only [J] using hgraphSecond
  have hcomponents := c.robin_vector_components_holderOn
    α Cq (le_of_lt hα1) q hqHolder hqBound hgraphSlope hgraphSecond'
  have hβ₁HolderJ : HolderOnWith H₁ α β₁ J := by
    change HolderOnWith H₁ α
      (fun x => q x * (-deriv c.graphFunction x)) J
    simpa only [H₁] using hcomponents.1
  have hβ₂HolderJ : HolderOnWith H₂ α β₂ J := by
    change HolderOnWith H₂ α
      (fun x => q x * (1 + (deriv c.graphFunction x) ^ 2)) J
    simpa only [H₂] using hcomponents.2
  have hβ₁Holder : HolderOnWith H₁ α β₁ I := by
    intro x hx y hy
    exact hβ₁HolderJ x (hI ▸ hx) y (hI ▸ hy)
  have hβ₂Holder : HolderOnWith H₂ α β₂ I := by
    intro x hx y hy
    exact hβ₂HolderJ x (hI ▸ hx) y (hI ▸ hy)
  have hβ₁Bound : ∀ x ∈ I, |β₁ x| ≤ 4 := by
    intro x hx
    have hxJ : x ∈ J := hI ▸ hx
    calc
      |β₁ x| = |q x| * |-(deriv c.graphFunction x)| := by
        simp [β₁, costaGTActualFlattenedRobinBeta1, abs_mul]
      _ ≤ 4 * 1 := mul_le_mul (hqBound x hxJ)
          (by rw [abs_neg]; exact hgraphSlope x hxJ)
          (abs_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have hfactorBound : ∀ x ∈ I,
      |1 + (deriv c.graphFunction x) ^ 2| ≤ 2 := by
    intro x hx
    have hxJ : x ∈ J := hI ▸ hx
    have hs := hgraphSlope x hxJ
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 + (deriv c.graphFunction x) ^ 2)]
    have hs' := abs_le.mp hs
    nlinarith
  have hβ₂Bound : ∀ x ∈ I, |β₂ x| ≤ 8 := by
    intro x hx
    have hxJ : x ∈ J := hI ▸ hx
    calc
      |β₂ x| = |q x| * |1 + (deriv c.graphFunction x) ^ 2| := by
        simp [β₂, costaGTActualFlattenedRobinBeta2, abs_mul]
      _ ≤ 4 * 2 := mul_le_mul (hqBound x hxJ) (hfactorBound x hx)
          (abs_nonneg _) (by norm_num)
      _ = 8 := by norm_num
  have hβ₂Lower : ∀ x ∈ I, (1 / 8 : ℝ) ≤ β₂ x := by
    intro x hx
    have hxJ : x ∈ J := hI ▸ hx
    have hq := hqLower x hxJ
    have hfactor : 1 ≤ 1 + (deriv c.graphFunction x) ^ 2 := by
      nlinarith [sq_nonneg (deriv c.graphFunction x)]
    calc
      (1 / 8 : ℝ) ≤ q x := hq
      _ ≤ q x * (1 + (deriv c.graphFunction x) ^ 2) := by
        exact le_mul_of_one_le_right (by linarith : 0 ≤ q x) hfactor
  have hscaled := costaGTScaledRobinVector_controls α (1 / 8 : ℝ)
    4 8 (1 / 8 : ℝ) H₁ H₂ (by norm_num) (by norm_num)
    β₁ β₂ hβ₁Bound hβ₂Bound hβ₂Lower hβ₁Holder hβ₂Holder
  refine ⟨?_, ?_, ?_⟩
  · simpa [H₁, H₂, β₁, q, costaArticleRobinScaleOnTangentChart,
      costaGTActualFlattenedRobinBeta1] using hscaled.1
  · simpa [H₁, H₂, β₂, q, costaArticleRobinScaleOnTangentChart,
      costaGTActualFlattenedRobinBeta2] using hscaled.2.1
  · intro x hx
    rcases hscaled.2.2 x hx with ⟨hfirst, hsecond, hoblique⟩
    refine ⟨?_, ?_, ?_⟩
    · norm_num at hfirst ⊢
      exact hfirst
    · norm_num at hsecond ⊢
      exact hsecond
    · norm_num at hoblique ⊢
      exact hoblique

/-- Uniform GT-scale controls for the actual article Robin vector on the
genuine Costa boundary charts. The smallness threshold also absorbs the
article's `C ε²` error into an α-only Holder constant. The chart family from
the coefficient estimate is matched to the positive family by uniqueness of
the radial graph-sphere intersection. -/
theorem saddleRescaledSphereLevel_global_article_GT_robin_vector_controls
    (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
      ∃ radius : ℝ → ℝ,
        ContDiff ℝ ∞ radius ∧
        ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
        (∀ t : ℝ,
          (1 / 2 : ℝ) ≤
            ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ∧
          ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2) ∧
        (∀ t : ℝ,
          radius t ∈ Ioo (1 / 2) (3 / 2) ∧
            ε • (radius t • saddleUnitCircleDirection y t) ∈
              saddleHorizontalChart.target ∧
            ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
              saddleGraphHeight
                (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2) ∧
        ∀ t₀ : ℝ, ∀ c : CostaBoundaryProjectionFlatteningChart
            (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀,
          HolderOnWith
            (Real.toNNReal (8 : ℝ) *
              (((128 : ℝ≥0) + (68 : ℝ≥0) * (2 : ℝ≥0) ^ (α : ℝ)) *
                (Real.toNNReal (1 / 8 : ℝ)) ^ (α : ℝ))) α
            (costaGTScaledBeta1 (1 / 8)
              (costaGTActualFlattenedRobinBeta1 c.graphFunction
                (costaArticleRobinScaleOnTangentChart ε t₀
                  (saddleRescaledBoundaryArticleCoordinate ε radius y) c)))
            costaGTBoundaryInterval ∧
          HolderOnWith
            (Real.toNNReal (8 : ℝ) *
              (((256 : ℝ≥0) + (136 : ℝ≥0) * (2 : ℝ≥0) ^ (α : ℝ)) *
                (Real.toNNReal (1 / 8 : ℝ)) ^ (α : ℝ))) α
            (costaGTScaledBeta2 (1 / 8)
              (costaGTActualFlattenedRobinBeta2 c.graphFunction
                (costaArticleRobinScaleOnTangentChart ε t₀
                  (saddleRescaledBoundaryArticleCoordinate ε radius y) c)))
            costaGTBoundaryInterval ∧
          ∀ x ∈ costaGTBoundaryInterval,
            |costaGTScaledBeta1 (1 / 8)
              (costaGTActualFlattenedRobinBeta1 c.graphFunction
                (costaArticleRobinScaleOnTangentChart ε t₀
                  (saddleRescaledBoundaryArticleCoordinate ε radius y) c)) x| ≤ 32 ∧
            |costaGTScaledBeta2 (1 / 8)
              (costaGTActualFlattenedRobinBeta2 c.graphFunction
                (costaArticleRobinScaleOnTangentChart ε t₀
                  (saddleRescaledBoundaryArticleCoordinate ε radius y) c)) x| ≤ 64 ∧
            1 ≤ costaGTScaledBeta2 (1 / 8)
              (costaGTActualFlattenedRobinBeta2 c.graphFunction
                (costaArticleRobinScaleOnTangentChart ε t₀
                  (saddleRescaledBoundaryArticleCoordinate ε radius y) c)) x := by
  obtain ⟨C, hC, εholder, hεholder, hholderFamily⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_flattened_robin_scale_holder
      α hα hα1
  obtain ⟨εpositive, hεpositive, hpositiveFamily⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_positive_robin_charts
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  let ε₀ : ℝ := min εholder (min εpositive (min εroot (1 / (C + 1))))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεholder (lt_min hεpositive
      (lt_min hεroot (by positivity)))
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεholder' : ε < εholder :=
    lt_of_lt_of_le hεsmall (by dsimp [ε₀]; exact min_le_left _ _)
  have hεpositive' : ε < εpositive :=
    lt_of_lt_of_le hεsmall (by
      dsimp [ε₀]
      exact le_trans (min_le_right _ _) (min_le_left _ _))
  have hεroot' : ε < εroot :=
    lt_of_lt_of_le hεsmall (by
      dsimp [ε₀]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεC : ε < 1 / (C + 1) :=
    lt_of_lt_of_le hεsmall (by
      dsimp [ε₀]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hεone : ε < 1 := by
    have hfrac : 1 / (C + 1) < 1 := by
      apply (div_lt_iff₀ (by linarith : 0 < C + 1)).2
      linarith
    exact lt_trans hεC hfrac
  have hεsq : ε ^ 2 ≤ ε := by nlinarith [sq_nonneg (ε - 1)]
  have hCε : C * ε < C / (C + 1) := by
    calc
      C * ε < C * (1 / (C + 1)) := mul_lt_mul_of_pos_left hεC hC
      _ = C / (C + 1) := by ring
  have hfrac : C / (C + 1) < 1 := by
    apply (div_lt_iff₀ (by linarith : 0 < C + 1)).2
    linarith
  have hCεsq : C * ε ^ 2 < 1 := by
    calc
      C * ε ^ 2 ≤ C * ε := mul_le_mul_of_nonneg_left hεsq (le_of_lt hC)
      _ < C / (C + 1) := hCε
      _ < 1 := hfrac
  obtain ⟨radiusHolder, hradiusHolder, hcurveHolder, hspecHolder,
      hchartsHolder⟩ := hholderFamily ε hε hεholder' y hy
  obtain ⟨radiusPositive, _hradiusPositive, _hperiodPositive,
      hcurvePositive, _hcurvePeriodPositive, hspecPositive,
      _hchartsPositive, _hcoefficientPositive, hscalePositive⟩ :=
    hpositiveFamily ε hε hεpositive' y hy
  have hradiusEq : radiusHolder = radiusPositive := by
    funext t
    have hdirectionNorm : ‖saddleUnitCircleDirection y t‖ = 1 :=
      saddleUnitCircleDirection_norm hy t
    obtain ⟨_r, _hr, hunique⟩ := hroot ε hε hεroot'
      (saddleUnitCircleDirection y t) hdirectionNorm
    have hrootHolder : radiusHolder t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusHolder t • saddleUnitCircleDirection y t) ∈
          saddleHorizontalChart.target ∧
        ‖ε • (radiusHolder t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusHolder t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 :=
      ⟨(hspecHolder t).1, (hspecHolder t).2.1,
        (hspecHolder t).2.2.1⟩
    have hrootPositive : radiusPositive t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusPositive t • saddleUnitCircleDirection y t) ∈
          saddleHorizontalChart.target ∧
        ‖ε • (radiusPositive t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusPositive t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 :=
      ⟨(hspecPositive t).1, (hspecPositive t).2.1,
        (hspecPositive t).2.2.1⟩
    exact (hunique (radiusHolder t) hrootHolder).trans
      (hunique (radiusPositive t) hrootPositive).symm
  cases hradiusEq
  let γ : ℝ → ℂ := saddleRescaledBoundaryArticleCoordinate ε radiusHolder y
  let K : ℝ≥0 := (2 : ℝ≥0) ^ (α : ℝ)
  let U₁ : ℝ≥0 := 128 + 68 * K
  let U₂ : ℝ≥0 := 256 + 136 * K
  have hcoefficientRemainder :
      Real.toNNReal (2 * C * ε ^ 2) ≤ (2 : ℝ≥0) := by
    have harg : 2 * C * ε ^ 2 ≤ 2 := by nlinarith [hCεsq]
    rw [← NNReal.coe_le_coe,
      Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * C * ε ^ 2)]
    exact harg
  let Cq : ℝ≥0 :=
    (2 : ℝ≥0) * ((2 : ℝ≥0) * 16 * K) +
      2 * (Real.toNNReal (2 * C * ε ^ 2) * K)
  have hCq : Cq ≤ 68 * K := by
    dsimp [Cq, K]
    calc
      (2 : ℝ≥0) * ((2 : ℝ≥0) * 16 * (2 : ℝ≥0) ^ (α : ℝ)) +
          2 * (Real.toNNReal (2 * C * ε ^ 2) * (2 : ℝ≥0) ^ (α : ℝ))
          = 64 * (2 : ℝ≥0) ^ (α : ℝ) +
              2 * (Real.toNNReal (2 * C * ε ^ 2) * (2 : ℝ≥0) ^ (α : ℝ)) := by
            ring
      _ ≤ 64 * (2 : ℝ≥0) ^ (α : ℝ) +
            2 * (2 * (2 : ℝ≥0) ^ (α : ℝ)) := by
          have hK : 0 ≤ (2 : ℝ≥0) ^ (α : ℝ) := by positivity
          exact add_le_add_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcoefficientRemainder hK)
              (by norm_num : 0 ≤ (2 : ℝ≥0))) _
      _ = 68 * (2 : ℝ≥0) ^ (α : ℝ) := by ring
  have hHolderCoefficients :
      (4 : ℝ≥0) * 32 + Cq ≤ U₁ ∧
      (4 : ℝ≥0) * 64 + 2 * Cq ≤ U₂ := by
    constructor
    · dsimp [U₁]
      calc
        (4 : ℝ≥0) * 32 + Cq = 128 + Cq := by norm_num
        _ ≤ 128 + 68 * K := by nlinarith [hCq]
    · dsimp [U₂]
      calc
        (4 : ℝ≥0) * 64 + 2 * Cq = 256 + 2 * Cq := by norm_num
        _ ≤ 256 + 136 * K := by nlinarith [hCq]
  have hspeed : ∀ t : ℝ, (1 / 2 : ℝ) ≤ ‖deriv γ t‖ := by
    intro t
    simpa only [γ] using (hspecHolder t).2.2.2.1
  have hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2 := by
    intro t
    simpa only [γ] using (hspecHolder t).2.2.2.2
  refine ⟨radiusHolder, hradiusHolder, ?_, ?_, ?_, ?_⟩
  · simpa only [γ] using hcurveHolder
  · intro t
    exact ⟨hspeed t, hsecond t⟩
  · intro t
    exact ⟨(hspecHolder t).1, (hspecHolder t).2.1,
      (hspecHolder t).2.2.1⟩
  · intro t₀ c
    obtain ⟨cHolder, hqHolderHolder, hqBoundHolder⟩ := hchartsHolder t₀
    let q := costaArticleRobinScaleOnTangentChart ε t₀ γ c
    let qHolder := costaArticleRobinScaleOnTangentChart ε t₀ γ cHolder
    have hqEq : ∀ x ∈ Metric.closedBall 0 (1 / 32 : ℝ), q x = qHolder x := by
      intro x hx
      have hinverse := c.parameterChart_symm_eqOn cHolder
        (cHolder.target_uniform_radius hx)
      have hparameter := c.parameterChart_deriv_symm_eqOn cHolder
        (cHolder.target_uniform_radius hx)
      change costaSaddleNormalizedRobinCoefficientRescaled ε
          (γ (c.parameterChart.symm x)) *
            (‖deriv γ (c.parameterChart.symm x)‖⁻¹ *
              deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x)) =
        costaSaddleNormalizedRobinCoefficientRescaled ε
          (γ (cHolder.parameterChart.symm x)) *
            (‖deriv γ (cHolder.parameterChart.symm x)‖⁻¹ *
              deriv (cHolder.parameterChart : ℝ → ℝ)
                (cHolder.parameterChart.symm x))
      rw [hparameter, hinverse]
    have hqHolderBase : HolderOnWith Cq α qHolder
        (Metric.closedBall 0 (1 / 32 : ℝ)) := by
      change HolderOnWith Cq α
        (fun x => costaSaddleNormalizedRobinCoefficientRescaled ε
          (γ (cHolder.parameterChart.symm x)) *
          (‖deriv γ (cHolder.parameterChart.symm x)‖⁻¹ *
            deriv (cHolder.parameterChart : ℝ → ℝ)
              (cHolder.parameterChart.symm x)))
        (Metric.closedBall 0 (1 / 32 : ℝ))
      simpa only [Cq, K] using hqHolderHolder
    have hqBoundBase : ∀ x ∈ Metric.closedBall 0 (1 / 32 : ℝ),
        |qHolder x| ≤ 4 := by
      change ∀ x ∈ Metric.closedBall 0 (1 / 32 : ℝ),
        |costaSaddleNormalizedRobinCoefficientRescaled ε
          (γ (cHolder.parameterChart.symm x)) *
          (‖deriv γ (cHolder.parameterChart.symm x)‖⁻¹ *
            deriv (cHolder.parameterChart : ℝ → ℝ)
              (cHolder.parameterChart.symm x))| ≤ 4
      exact hqBoundHolder
    have hqHolder' : HolderOnWith Cq α q
        (Metric.closedBall 0 (1 / 32 : ℝ)) := by
      intro x hx y hy
      rw [hqEq x hx, hqEq y hy]
      exact hqHolderBase x hx y hy
    have hqBound' : ∀ x ∈ Metric.closedBall 0 (1 / 32 : ℝ), |q x| ≤ 4 := by
      intro x hx
      rw [hqEq x hx]
      exact hqBoundBase x hx
    have hqLowerRaw : ∀ x ∈ Metric.closedBall 0 (1 / 32 : ℝ),
        (1 / 8 : ℝ) ≤
          costaSaddleNormalizedRobinCoefficientRescaled ε
            (γ (c.parameterChart.symm x)) *
          (‖deriv γ (c.parameterChart.symm x)‖⁻¹ *
            deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x)) := by
      intro x hx
      have h := hscalePositive t₀ c x hx
      change (1 / 8 : ℝ) ≤
        costaSaddleNormalizedRobinCoefficientRescaled ε
          (γ (c.parameterChart.symm x)) *
          (‖deriv γ (c.parameterChart.symm x)‖⁻¹ *
            deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x))
      simpa only [γ] using h
    have hqLower : ∀ x ∈ Metric.closedBall 0 (1 / 32 : ℝ),
        (1 / 8 : ℝ) ≤ costaArticleRobinScaleOnTangentChart ε t₀ γ c x := by
      intro x hx
      change (1 / 8 : ℝ) ≤
        costaSaddleNormalizedRobinCoefficientRescaled ε
          (γ (c.parameterChart.symm x)) *
          (‖deriv γ (c.parameterChart.symm x)‖⁻¹ *
            deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x))
      exact hqLowerRaw x hx
    have hqHolderChart : HolderOnWith Cq α
        (costaArticleRobinScaleOnTangentChart ε t₀ γ c)
        (Metric.closedBall 0 (1 / 32 : ℝ)) := by
      change HolderOnWith Cq α q (Metric.closedBall 0 (1 / 32 : ℝ))
      exact hqHolder'
    have hqBoundChart : ∀ x ∈ Metric.closedBall 0 (1 / 32 : ℝ),
        |costaArticleRobinScaleOnTangentChart ε t₀ γ c x| ≤ 4 := by
      change ∀ x ∈ Metric.closedBall 0 (1 / 32 : ℝ), |q x| ≤ 4
      exact hqBound'
    have hfixed := costaActualGTRobinVector_fixedChart_controls
      α hα hα1 ε t₀ γ c Cq hcurveHolder hsecond (hspeed t₀)
      hqHolderChart hqBoundChart hqLower
    have hfirstConst : Real.toNNReal (8 : ℝ) *
        (((4 : ℝ≥0) * 32 + Cq) *
          (Real.toNNReal (1 / 8 : ℝ)) ^ (α : ℝ)) ≤
        Real.toNNReal (8 : ℝ) *
          (U₁ * (Real.toNNReal (1 / 8 : ℝ)) ^ (α : ℝ)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hHolderCoefficients.1 (by positivity))
        (by positivity)
    have hsecondConst : Real.toNNReal (8 : ℝ) *
        (((4 : ℝ≥0) * 64 + 2 * Cq) *
          (Real.toNNReal (1 / 8 : ℝ)) ^ (α : ℝ)) ≤
        Real.toNNReal (8 : ℝ) *
          (U₂ * (Real.toNNReal (1 / 8 : ℝ)) ^ (α : ℝ)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hHolderCoefficients.2 (by positivity))
        (by positivity)
    refine ⟨hfixed.1.mono_const (by simpa [U₁, K] using hfirstConst),
      hfixed.2.1.mono_const (by simpa [U₂, K] using hsecondConst),
      hfixed.2.2⟩

/-- The actual Costa Robin vector controls are available at every fixed
positive GT radius up to `1/8`, including the collar radius delivered by the
one-sided solution construction. The constants retain their exact dependence
on that radius instead of silently replacing it by `1/8`. -/
theorem saddleRescaledSphereLevel_global_article_GT_robin_vector_controls_at_radius
    (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
      ∃ radius : ℝ → ℝ,
        ContDiff ℝ ∞ radius ∧
        ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
        (∀ t : ℝ,
          (1 / 2 : ℝ) ≤
            ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ∧
          ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2) ∧
        (∀ t : ℝ,
          radius t ∈ Ioo (1 / 2) (3 / 2) ∧
            ε • (radius t • saddleUnitCircleDirection y t) ∈
              saddleHorizontalChart.target ∧
            ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
              saddleGraphHeight
                (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2) ∧
        ∀ t₀ : ℝ, ∀ c : CostaBoundaryProjectionFlatteningChart
            (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 8 →
            let β₁ := costaGTActualFlattenedRobinBeta1 c.graphFunction
              (costaArticleRobinScaleOnTangentChart ε t₀
                (saddleRescaledBoundaryArticleCoordinate ε radius y) c)
            let β₂ := costaGTActualFlattenedRobinBeta2 c.graphFunction
              (costaArticleRobinScaleOnTangentChart ε t₀
                (saddleRescaledBoundaryArticleCoordinate ε radius y) c)
            HolderOnWith
              (Real.toNNReal ((8 * ρ)⁻¹) *
                ((Real.toNNReal (8 : ℝ) *
                  ((128 : ℝ≥0) + (68 : ℝ≥0) * (2 : ℝ≥0) ^ (α : ℝ)) *
                  (Real.toNNReal (1 / 8 : ℝ)) ^ (α : ℝ)) *
                  (Real.toNNReal (8 * ρ)) ^ (α : ℝ))) α
              (costaGTScaledBeta1 ρ β₁) costaGTBoundaryInterval ∧
            HolderOnWith
              (Real.toNNReal ((8 * ρ)⁻¹) *
                ((Real.toNNReal (8 : ℝ) *
                  ((256 : ℝ≥0) + (136 : ℝ≥0) * (2 : ℝ≥0) ^ (α : ℝ)) *
                  (Real.toNNReal (1 / 8 : ℝ)) ^ (α : ℝ)) *
                  (Real.toNNReal (8 * ρ)) ^ (α : ℝ))) α
              (costaGTScaledBeta2 ρ β₂) costaGTBoundaryInterval ∧
            ∀ x ∈ costaGTBoundaryInterval,
              |costaGTScaledBeta1 ρ β₁ x| ≤ ((32 : ℝ≥0) : ℝ) / (8 * ρ) ∧
              |costaGTScaledBeta2 ρ β₂ x| ≤ ((64 : ℝ≥0) : ℝ) / (8 * ρ) ∧
              1 / (8 * ρ) ≤ costaGTScaledBeta2 ρ β₂ x := by
  obtain ⟨ε₀, hε₀, hfixed⟩ :=
    saddleRescaledSphereLevel_global_article_GT_robin_vector_controls α hα hα1
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  obtain ⟨radius, hradius, hcurve, hspec, hrootSpec, hcharts⟩ :=
    hfixed ε hε hεsmall y hy
  refine ⟨radius, hradius, hcurve, hspec, hrootSpec, ?_⟩
  intro t₀ c ρ hρ hρle
  let β₁ := costaGTActualFlattenedRobinBeta1 c.graphFunction
    (costaArticleRobinScaleOnTangentChart ε t₀
      (saddleRescaledBoundaryArticleCoordinate ε radius y) c)
  let β₂ := costaGTActualFlattenedRobinBeta2 c.graphFunction
    (costaArticleRobinScaleOnTangentChart ε t₀
      (saddleRescaledBoundaryArticleCoordinate ε radius y) c)
  have hbase := hcharts t₀ c
  have hrebased := costaGTScaledRobinVector_controls_from_eighth α ρ
    (Real.toNNReal (8 : ℝ) *
      (((128 : ℝ≥0) + (68 : ℝ≥0) * (2 : ℝ≥0) ^ (α : ℝ)) *
        (Real.toNNReal (1 / 8 : ℝ)) ^ (α : ℝ)))
    (Real.toNNReal (8 : ℝ) *
      (((256 : ℝ≥0) + (136 : ℝ≥0) * (2 : ℝ≥0) ^ (α : ℝ)) *
        (Real.toNNReal (1 / 8 : ℝ)) ^ (α : ℝ)))
    32 64 1 hρ hρle β₁ β₂ hbase.1 hbase.2.1
    (by intro x hx; exact (hbase.2.2 x hx).1)
    (by intro x hx; exact (hbase.2.2 x hx).2.1)
    (by intro x hx; exact (hbase.2.2 x hx).2.2)
  simpa only [β₁, β₂, mul_assoc] using hrebased

end SteklovLean.Costa


