module

public import SteklovLean.Costa.EndInversionGraphOperator
public import SteklovLean.Costa.PlanarEndEstimates

@[expose] public section

/-! The article's Euclidean graph-slope factor in the compactified planar-end
coordinate. -/

noncomputable section
namespace SteklovLean.Costa
open Complex Filter Metric
open scoped Topology ContDiff ComplexConjugate

/-- Squared gradient of the compactified planar graph height, in the fixed
Cartesian directions of its actual chart coordinate. -/
def costaPlanarChartGradientSquare (q : ℂ) : ℝ :=
  (fderiv ℝ costaPlanarChartHeight q 1) ^ 2 +
    (fderiv ℝ costaPlanarChartHeight q Complex.I) ^ 2

/-- The physical graph-slope square expressed in the compactified coordinate.
The factor `4 * ‖q‖^4` is the squared scale of the derivative of the article's
horizontal inversion. -/
def costaPlanarEndSlopeSquare (q : ℂ) : ℝ :=
  1 + 4 * ‖q‖ ^ 4 * costaPlanarChartGradientSquare q

/-- Smooth candidate for the article's positive normal-to-vertical graph
multiplier at the compactified planar end. -/
def costaPlanarEndSlopeFactor (q : ℂ) : ℝ :=
  Real.sqrt (costaPlanarEndSlopeSquare q)

lemma costaCLM_gradient_square (L : ℂ →L[ℝ] ℝ) (a : ℂ) :
    (L a) ^ 2 + (L (-a * Complex.I)) ^ 2 =
      ‖a‖ ^ 2 * ((L 1) ^ 2 + (L Complex.I) ^ 2) := by
  have ha : a = a.re • (1 : ℂ) + a.im • Complex.I := by
    apply Complex.ext <;> simp
  have hia : -a * Complex.I = a.im • (1 : ℂ) + (-a.re) • Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hLa : L a = a.re * L 1 + a.im * L Complex.I := by
    calc
      L a = L (a.re • (1 : ℂ) + a.im • Complex.I) := congrArg L ha
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul]
  have hLia : L (-a * Complex.I) = a.im * L 1 - a.re * L Complex.I := by
    calc
      L (-a * Complex.I) = L (a.im • (1 : ℂ) + (-a.re) • Complex.I) := congrArg L hia
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul]; ring
  rw [hLa, hLia]
  simp only [Complex.sq_norm, Complex.normSq_apply]
  ring

lemma costaHorizontalInversion_deriv_at_inverse {q : ℂ} (hq : q ≠ 0) :
    fderiv ℝ costaHorizontalInversion (costaHorizontalInversion q) =
      (2 * q ^ 2) • Complex.conjCLE.toContinuousLinearMap := by
  have hq' : costaHorizontalInversion q ≠ 0 := costaHorizontalInversion_ne_zero hq
  rw [(hasFDerivAt_costaHorizontalInversion hq').fderiv]
  have hconj : conj (costaHorizontalInversion q) = -1 / (2 * q) := by
    simp [costaHorizontalInversion, div_eq_mul_inv, map_ofNat]
  rw [hconj]
  congr 1
  field_simp

lemma costaPlanarGraphHeight_fderiv_at_inversion {q : ℂ} (hq : q ≠ 0)
    (hH : ContDiffAt ℝ 1 costaPlanarChartHeight q) :
    fderiv ℝ costaPlanarGraphHeight (costaHorizontalInversion q) =
      (fderiv ℝ costaPlanarChartHeight q).comp
        (fderiv ℝ costaHorizontalInversion (costaHorizontalInversion q)) := by
  have hu : costaHorizontalInversion q ≠ 0 := costaHorizontalInversion_ne_zero hq
  have hH' : ContDiffAt ℝ 1 costaPlanarChartHeight
      (costaHorizontalInversion (costaHorizontalInversion q)) := by
    rw [costaHorizontalInversion_involutive q]
    exact hH
  change fderiv ℝ (costaPlanarChartHeight ∘ costaHorizontalInversion)
      (costaHorizontalInversion q) = _
  rw [fderiv_comp (costaHorizontalInversion q)
    (hH'.differentiableAt (by norm_num))
    (hasFDerivAt_costaHorizontalInversion hu).differentiableAt]
  rw [costaHorizontalInversion_involutive q]

lemma costaPlanarGraphHeight_slopes_at_inversion {q : ℂ} (hq : q ≠ 0)
    (hH : ContDiffAt ℝ 1 costaPlanarChartHeight q) :
    graphSlopeX costaPlanarGraphHeight (costaHorizontalInversion q) =
        (fderiv ℝ costaPlanarChartHeight q) (2 * q ^ 2) ∧
      graphSlopeY costaPlanarGraphHeight (costaHorizontalInversion q) =
        (fderiv ℝ costaPlanarChartHeight q) (-2 * q ^ 2 * Complex.I) := by
  have hchain := costaPlanarGraphHeight_fderiv_at_inversion hq hH
  have hInv := costaHorizontalInversion_deriv_at_inverse hq
  have hX : graphSlopeX costaPlanarGraphHeight (costaHorizontalInversion q) =
      (fderiv ℝ costaPlanarChartHeight q) (2 * q ^ 2) := by
    change (fderiv ℝ costaPlanarGraphHeight (costaHorizontalInversion q)) 1 = _
    rw [hchain, ContinuousLinearMap.comp_apply, hInv]
    simp
  have hY : graphSlopeY costaPlanarGraphHeight (costaHorizontalInversion q) =
      (fderiv ℝ costaPlanarChartHeight q) (-2 * q ^ 2 * Complex.I) := by
    change (fderiv ℝ costaPlanarGraphHeight (costaHorizontalInversion q)) Complex.I = _
    rw [hchain, ContinuousLinearMap.comp_apply, hInv]
    simp
  exact ⟨hX, hY⟩

lemma costaComplexInversion_scale_norm (q : ℂ) :
      ‖(2 : ℂ) * q ^ 2‖ ^ 2 = 4 * ‖q‖ ^ 4 := by
  rw [norm_mul, norm_ofNat, norm_pow]
  ring

/-- Exact identification of the article's physical graph-slope square with
its compactified-coordinate expression. The physical graph is evaluated at
the actual horizontal inverse point, and the chart height is differentiated
on the actual compactified coordinate. -/
theorem costaPlanarEndSlopeSquare_eq_graphSlopeSquare {q : ℂ} (hq : q ≠ 0)
    (hH : ContDiffAt ℝ 1 costaPlanarChartHeight q) :
    costaPlanarEndSlopeSquare q =
      graphSlopeSquare costaPlanarGraphHeight (costaHorizontalInversion q) := by
  obtain ⟨hX, hY⟩ := costaPlanarGraphHeight_slopes_at_inversion hq hH
  rw [graphSlopeSquare, costaPlanarEndSlopeSquare,
    costaPlanarChartGradientSquare, hX, hY]
  have harg : (-2 : ℂ) * q ^ 2 * Complex.I = -((2 : ℂ) * q ^ 2) * Complex.I := by ring
  rw [harg]
  calc
    1 + 4 * ‖q‖ ^ 4 * costaPlanarChartGradientSquare q =
        1 + ‖(2 : ℂ) * q ^ 2‖ ^ 2 * costaPlanarChartGradientSquare q := by
          rw [costaComplexInversion_scale_norm]
    _ = 1 + ((fderiv ℝ costaPlanarChartHeight q (2 * q ^ 2)) ^ 2 +
        (fderiv ℝ costaPlanarChartHeight q (-((2 : ℂ) * q ^ 2) * Complex.I)) ^ 2) := by
          rw [costaCLM_gradient_square (fderiv ℝ costaPlanarChartHeight q) ((2 : ℂ) * q ^ 2)]
          rfl
    _ = 1 + (fderiv ℝ costaPlanarChartHeight q (2 * q ^ 2)) ^ 2 +
        (fderiv ℝ costaPlanarChartHeight q (-((2 : ℂ) * q ^ 2) * Complex.I)) ^ 2 := by ring


lemma costaPlanarEndSlopeSquare_pos (q : ℂ) : 0 < costaPlanarEndSlopeSquare q := by
  dsimp [costaPlanarEndSlopeSquare, costaPlanarChartGradientSquare]
  positivity

/-- C³ regularity of the actual compactified graph height gives C²
regularity of its physical graph-slope factor. -/
lemma costaPlanarEndSlopeFactor_contDiffAt_of_chart_C3 {q : ℂ}
    (hH : ContDiffAt ℝ 3 costaPlanarChartHeight q) :
    ContDiffAt ℝ 2 costaPlanarEndSlopeFactor q := by
  have hDx := ((hH.fderiv_right (m := 2) (by norm_num)).clm_apply
    (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℂ => (1 : ℂ)) q))
  have hDy := ((hH.fderiv_right (m := 2) (by norm_num)).clm_apply
    (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℂ => Complex.I) q))
  have hGrad : ContDiffAt ℝ 2 costaPlanarChartGradientSquare q := by
    change ContDiffAt ℝ 2
      (fun z : ℂ => (fderiv ℝ costaPlanarChartHeight z 1) ^ 2 +
        (fderiv ℝ costaPlanarChartHeight z Complex.I) ^ 2) q
    exact (hDx.pow 2).add (hDy.pow 2)
  have hnormSq : ContDiffAt ℝ 2 (fun z : ℂ => ‖z‖ ^ 2) q :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hnorm4 : ContDiffAt ℝ 2 (fun z : ℂ => ‖z‖ ^ 4) q := by
    have hEq : (fun z : ℂ => ‖z‖ ^ 4) = (fun z => (‖z‖ ^ 2) ^ 2) := by
      funext z
      ring
    rw [hEq]
    exact hnormSq.pow 2
  have hprod : ContDiffAt ℝ 2
      (fun z : ℂ => 4 * ‖z‖ ^ 4 * costaPlanarChartGradientSquare z) q :=
    (contDiffAt_const.mul hnorm4).mul hGrad
  have hSquare : ContDiffAt ℝ 2 costaPlanarEndSlopeSquare q := by
    change ContDiffAt ℝ 2
      (fun z : ℂ => 1 + 4 * ‖z‖ ^ 4 * costaPlanarChartGradientSquare z) q
    exact contDiffAt_const.add hprod
  change ContDiffAt ℝ 2 (Real.sqrt ∘ costaPlanarEndSlopeSquare) q
  exact (Real.contDiffAt_sqrt (costaPlanarEndSlopeSquare_pos q).ne').comp q hSquare


/-- The article multiplier has C² regularity on a fixed compactified disk.
The radius is chosen strictly inside the neighborhood where the actual
Weierstrass chart height is C³. -/
theorem exists_costaPlanarEndSlopeFactor_C2_disk :
    ∃ ρ : ℝ, 0 < ρ ∧
      ContDiffOn ℝ 2 costaPlanarEndSlopeFactor (Metric.closedBall (0 : ℂ) ρ) := by
  have hHeight : ContDiffAt ℝ 3 costaPlanarChartHeight 0 :=
    contDiffAt_costaPlanarChartHeight.of_le (by norm_num)
  obtain ⟨U, hU, hHeightOn⟩ := hHeight.contDiffOn (m := 3) le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let ρ : ℝ := r / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hHeightBall : ContDiffOn ℝ 3 costaPlanarChartHeight (Metric.ball (0 : ℂ) r) :=
    hHeightOn.mono hball
  have hHeightAt (q : Metric.closedBall (0 : ℂ) ρ) :
      ContDiffAt ℝ 3 costaPlanarChartHeight (q : ℂ) := by
    apply hHeightBall.contDiffAt
    apply isOpen_ball.mem_nhds
    change dist (q : ℂ) 0 < r
    have hq : dist (q : ℂ) 0 ≤ ρ := Metric.mem_closedBall.mp q.property
    dsimp [ρ] at hq
    linarith
  refine ⟨ρ, hρ, ?_⟩
  intro q hq
  exact (costaPlanarEndSlopeFactor_contDiffAt_of_chart_C3
    (hHeightAt ⟨q, hq⟩)).contDiffWithinAt


/-- The compactified multiplier is exactly the article's physical slope
factor at every nonzero point where the actual inverse chart is regular. -/
theorem costaPlanarEndSlopeFactor_eq_article {q : ℂ} (hq : q ≠ 0)
    (hH : ContDiffAt ℝ 1 costaPlanarChartHeight q) :
    costaPlanarEndSlopeFactor q =
      Real.sqrt (graphSlopeSquare costaPlanarGraphHeight (costaHorizontalInversion q)) := by
  apply congrArg Real.sqrt
  exact costaPlanarEndSlopeSquare_eq_graphSlopeSquare hq hH

lemma costaPlanarEndSlopeFactor_eq_article_eventually :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ),
      costaPlanarEndSlopeFactor q =
        Real.sqrt (graphSlopeSquare costaPlanarGraphHeight (costaHorizontalInversion q)) := by
  have hH : ∀ᶠ q in 𝓝 (0 : ℂ), ContDiffAt ℝ 1 costaPlanarChartHeight q :=
    (contDiffAt_costaPlanarChartHeight.of_le (by simp) :
      ContDiffAt ℝ 1 costaPlanarChartHeight 0).eventually (by norm_num)
  filter_upwards [hH.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hqH hq
  exact costaPlanarEndSlopeFactor_eq_article hq hqH

end SteklovLean.Costa
