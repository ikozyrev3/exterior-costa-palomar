module

public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import SteklovLean.Costa.SaddleRescaledBoundaryC2Holder
public import SteklovLean.Costa.SaddleRescaledBoundaryUniformProjectionChart

@[expose] public section

/-! Uniform two-dimensional shear charts that flatten the actual article
boundary. The construction uses its genuine tangent-normal frame and its
quantitative one-dimensional projection chart. -/

noncomputable section
namespace SteklovLean.Costa

open Metric Set
open scoped Topology ContDiff NNReal ENNReal unitInterval

set_option maxHeartbeats 2000000

/-- The normalized tangent coordinate of a smooth plane curve at a regular
point. -/
def costaBoundaryTangentProjection (γ : ℝ → ℂ) (t₀ : ℝ) : ℝ → ℝ :=
  let u := (‖deriv γ t₀‖)⁻¹ • deriv γ t₀
  let q := fun t ↦ innerSL ℝ u (γ t)
  fun t ↦ (‖deriv γ t₀‖)⁻¹ * (q t - q t₀)

/-- The normalized coordinate perpendicular to the tangent at a regular point. -/
def costaBoundaryNormalProjection (γ : ℝ → ℂ) (t₀ : ℝ) : ℝ → ℝ :=
  let n := Complex.I * ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀)
  let q := fun t ↦ innerSL ℝ n (γ t)
  fun t ↦ (‖deriv γ t₀‖)⁻¹ * (q t - q t₀)

/-- Linear coordinates of a plane vector in the actual centered
tangent-normal frame used by `CostaBoundaryProjectionFlatteningChart`. -/
def costaBoundaryProjectionVectorCoordinates (γ : ℝ → ℂ) (t₀ : ℝ)
    (w : ℂ) : ℝ × ℝ :=
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n : ℂ := Complex.I * u
  (v⁻¹ * inner ℝ u w, v⁻¹ * inner ℝ n w)

theorem costaBoundaryProjectionVectorCoordinates_smul
    (γ : ℝ → ℂ) (t₀ a : ℝ) (w : ℂ) :
    costaBoundaryProjectionVectorCoordinates γ t₀ (a • w) =
      a • costaBoundaryProjectionVectorCoordinates γ t₀ w := by
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n : ℂ := Complex.I * u
  change (v⁻¹ * inner ℝ u (a • w), v⁻¹ * inner ℝ n (a • w)) =
    (a * (v⁻¹ * inner ℝ u w), a * (v⁻¹ * inner ℝ n w))
  rw [real_inner_smul_right, real_inner_smul_right]
  ext <;> ring

/-- The open product strip over the projected parameter chart. -/
def costaBoundaryProjectionStrip (e : OpenPartialHomeomorph ℝ ℝ) : Set (ℝ × ℝ) :=
  e.target ×ˢ (Set.univ : Set ℝ)

/-- Subtract the boundary graph from the normal coordinate. -/
def costaBoundaryProjectionFlattening (g : ℝ → ℝ) : ℝ × ℝ → ℝ × ℝ :=
  fun z ↦ (z.1, z.2 - g z.1)

/-- The inverse shear adds the boundary graph back to the normal coordinate. -/
def costaBoundaryProjectionUnflattening (g : ℝ → ℝ) : ℝ × ℝ → ℝ × ℝ :=
  fun z ↦ (z.1, z.2 + g z.1)

/-- Mixed principal coefficient of the Euclidean Laplacian in the flattened
coordinates. -/
def costaFlattenedLaplacianA12 (g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  -deriv g z.1

/-- Normal principal coefficient of the Euclidean Laplacian in the flattened
coordinates. -/
def costaFlattenedLaplacianA22 (g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  1 + (deriv g z.1) ^ 2

/-- Normal first-order coefficient of the Euclidean Laplacian in the flattened
coordinates. -/
def costaFlattenedLaplacianB2 (g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  -iteratedDeriv 2 g z.1

/-- The exact second-order expression for the Euclidean Laplacian after the
actual boundary shear `(x,y) ↦ (x,y-g(x))`. Derivatives on the right are
taken in the flattened coordinates, and the coefficient functions are those
defined above from the same graph `g`. -/
def costaFlattenedLaplacianOperator
    (g : ℝ → ℝ) (v : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  iteratedFDeriv ℝ 2 v (costaBoundaryProjectionFlattening g z)
      (fun _ : Fin 2 ↦ (1, 0)) +
    costaFlattenedLaplacianA12 g z *
      (iteratedFDeriv ℝ 2 v (costaBoundaryProjectionFlattening g z)
          ![(1, 0), (0, 1)] +
        iteratedFDeriv ℝ 2 v (costaBoundaryProjectionFlattening g z)
          ![(0, 1), (1, 0)]) +
    costaFlattenedLaplacianA22 g z *
      iteratedFDeriv ℝ 2 v (costaBoundaryProjectionFlattening g z)
        (fun _ : Fin 2 ↦ (0, 1)) +
    costaFlattenedLaplacianB2 g z *
      fderiv ℝ v (costaBoundaryProjectionFlattening g z) (0, 1)

/-- The quadratic principal symbol in the flattened coordinates. -/
def costaFlattenedLaplacianPrincipalForm (g : ℝ → ℝ) (z ξ : ℝ × ℝ) : ℝ :=
  ξ.1 ^ 2 + 2 * costaFlattenedLaplacianA12 g z * ξ.1 * ξ.2 +
    costaFlattenedLaplacianA22 g z * ξ.2 ^ 2

theorem costaFlattenedLaplacianPrincipalForm_eq_sum_squares
    (g : ℝ → ℝ) (z ξ : ℝ × ℝ) :
    costaFlattenedLaplacianPrincipalForm g z ξ =
      (ξ.1 - deriv g z.1 * ξ.2) ^ 2 + ξ.2 ^ 2 := by
  simp [costaFlattenedLaplacianPrincipalForm, costaFlattenedLaplacianA12,
    costaFlattenedLaplacianA22]
  ring

/-- A unit slope bound gives explicit uniform ellipticity constants for the
principal matrix of the flattened Euclidean Laplacian. The coordinate norm is
written as the sum of coordinate squares, independently of the product norm
used for chart estimates. -/
theorem costaFlattenedLaplacianPrincipalForm_uniform_elliptic
    (g : ℝ → ℝ) (z ξ : ℝ × ℝ)
    (hslope : ‖deriv g z.1‖ ≤ 1) :
    (1 / 3 : ℝ) * (ξ.1 ^ 2 + ξ.2 ^ 2) ≤
        costaFlattenedLaplacianPrincipalForm g z ξ ∧
      costaFlattenedLaplacianPrincipalForm g z ξ ≤
        3 * (ξ.1 ^ 2 + ξ.2 ^ 2) := by
  have habs : |deriv g z.1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using hslope
  have ha2 : (deriv g z.1) ^ 2 ≤ 1 := by
    rcases abs_le.mp habs with ⟨hneg, hpos⟩
    nlinarith
  have hprod : 0 ≤ (1 - (deriv g z.1) ^ 2) * ξ.2 ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg ξ.2)
  rw [costaFlattenedLaplacianPrincipalForm_eq_sum_squares]
  constructor
  · nlinarith [sq_nonneg (ξ.1 - (3 / 2 : ℝ) * deriv g z.1 * ξ.2),
      sq_nonneg (deriv g z.1 * ξ.2), hprod]
  · nlinarith [sq_nonneg (ξ.1 + (1 / 2 : ℝ) * deriv g z.1 * ξ.2),
      sq_nonneg (deriv g z.1 * ξ.2), hprod]

/-- The affine parameter line through `z` in coordinate direction `v`. -/
def costaAffinePlaneLine (z v : ℝ × ℝ) : ℝ → ℝ × ℝ :=
  fun t ↦ z + t • v

theorem costaAffinePlaneLine_deriv (z v : ℝ × ℝ) (t : ℝ) :
    deriv (costaAffinePlaneLine z v) t = v := by
  change deriv (fun s : ℝ ↦ z + s • v) t = v
  have h : HasDerivAt (fun s : ℝ ↦ z + s • v) ((1 : ℝ) • v) t :=
    ((hasDerivAt_id' t).smul_const v).const_add z
  rw [h.deriv]
  simp

theorem costaAffinePlaneLine_iteratedDeriv_two (z v : ℝ × ℝ) (t : ℝ) :
    iteratedDeriv 2 (costaAffinePlaneLine z v) t = 0 := by
  have hderiv : deriv (costaAffinePlaneLine z v) = fun _ ↦ v :=
    funext (costaAffinePlaneLine_deriv z v)
  simp [iteratedDeriv_succ', hderiv]

theorem costaIteratedDeriv_prodMk {f g : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    iteratedDeriv n (fun t ↦ (f t, g t)) x =
      (iteratedDeriv n f x, iteratedDeriv n g x) := by
  change (iteratedFDeriv ℝ n (fun t ↦ (f t, g t)) x) (fun _ ↦ 1) = _
  rw [iteratedFDeriv_prodMk hf hg le_rfl]
  simp [iteratedDeriv]

lemma costaBoundary_inner_I_mul_self_zero (z : ℂ) :
    inner ℝ (Complex.I * z) z = 0 := by
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma costaBoundary_inner_right_rotate (u z : ℂ) :
    inner ℝ u (Complex.I * z) = -inner ℝ (Complex.I * u) z := by
  simp only [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma costaBoundary_inner_rotate_both (u z : ℂ) :
    inner ℝ (Complex.I * u) (Complex.I * z) = inner ℝ u z := by
  simp only [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  simp [Complex.mul_re, Complex.mul_im]

/-- A certificate for a genuine smooth graph chart obtained from the tangent
projection of a plane curve. The shear and its inverse are explicit maps on an
open strip, and the actual curve segment is carried to the horizontal axis. -/
structure CostaBoundaryProjectionFlatteningChart (γ : ℝ → ℂ) (t₀ : ℝ) where
  parameterChart : OpenPartialHomeomorph ℝ ℝ
  graphFunction : ℝ → ℝ
  parameter_source : parameterChart.source = ball t₀ (1 / 8)
  parameter_formula :
    (parameterChart : ℝ → ℝ) = costaBoundaryTangentProjection γ t₀
  parameter_center : parameterChart t₀ = 0
  target_uniform_radius : closedBall 0 (1 / 32) ⊆ parameterChart.target
  parameter_smooth : ContDiffOn ℝ ∞ parameterChart parameterChart.source
  parameter_inverse_smooth : ContDiffOn ℝ ∞ parameterChart.symm parameterChart.target
  tangent_direction_unit :
    ‖(‖deriv γ t₀‖)⁻¹ • deriv γ t₀‖ = 1
  normal_direction_unit :
    ‖Complex.I * ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀)‖ = 1
  tangent_normal_orthogonal :
    inner ℝ ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀)
      (Complex.I * ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀)) = 0
  graph_formula :
    graphFunction = costaBoundaryNormalProjection γ t₀ ∘ parameterChart.symm
  graph_smooth : ContDiffOn ℝ ∞ graphFunction parameterChart.target
  flattening_smooth :
    ContDiffOn ℝ ∞ (costaBoundaryProjectionFlattening graphFunction)
      (costaBoundaryProjectionStrip parameterChart)
  unflattening_smooth :
    ContDiffOn ℝ ∞ (costaBoundaryProjectionUnflattening graphFunction)
      (costaBoundaryProjectionStrip parameterChart)
  flattening_maps_to :
    MapsTo (costaBoundaryProjectionFlattening graphFunction)
      (costaBoundaryProjectionStrip parameterChart) (costaBoundaryProjectionStrip parameterChart)
  unflattening_maps_to :
    MapsTo (costaBoundaryProjectionUnflattening graphFunction)
      (costaBoundaryProjectionStrip parameterChart) (costaBoundaryProjectionStrip parameterChart)
  unflatten_after_flatten :
    ∀ z ∈ costaBoundaryProjectionStrip parameterChart,
      costaBoundaryProjectionUnflattening graphFunction
        (costaBoundaryProjectionFlattening graphFunction z) = z
  flatten_after_unflatten :
    ∀ z ∈ costaBoundaryProjectionStrip parameterChart,
      costaBoundaryProjectionFlattening graphFunction
        (costaBoundaryProjectionUnflattening graphFunction z) = z
  boundary_flattens :
    ∀ t, t ∈ parameterChart.source →
      costaBoundaryProjectionFlattening graphFunction
        (parameterChart t, costaBoundaryNormalProjection γ t₀ t) =
          (parameterChart t, 0)
  strip_is_open : IsOpen (costaBoundaryProjectionStrip parameterChart)

/-- The graph in a centered tangent-normal chart passes through the origin. -/
theorem CostaBoundaryProjectionFlatteningChart.graph_value_center
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀) :
    c.graphFunction 0 = 0 := by
  have ht₀ : t₀ ∈ c.parameterChart.source := by
    rw [c.parameter_source]
    exact mem_ball_self (by norm_num)
  have hsymm : c.parameterChart.symm 0 = t₀ := by
    calc
      c.parameterChart.symm 0 = c.parameterChart.symm (c.parameterChart t₀) := by
        rw [c.parameter_center]
      _ = t₀ := c.parameterChart.left_inv ht₀
  rw [c.graph_formula, Function.comp_apply, hsymm]
  simp [costaBoundaryNormalProjection]

/-- Smoothness of both directions of the actual parameter chart forces its
one-dimensional derivative to be nonzero everywhere on the target. -/
theorem CostaBoundaryProjectionFlatteningChart.parameter_deriv_ne_zero
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀) :
    ∀ x ∈ c.parameterChart.target,
      deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x) ≠ 0 := by
  intro x hx
  let t : ℝ := c.parameterChart.symm x
  have htSource : t ∈ c.parameterChart.source := by
    dsimp [t]
    exact c.parameterChart.map_target hx
  have hparameterSmooth : ContDiffAt ℝ ∞ (c.parameterChart : ℝ → ℝ) t :=
    (c.parameter_smooth t htSource).contDiffAt
      (c.parameterChart.open_source.mem_nhds htSource)
  have hinverseSmooth : ContDiffAt ℝ ∞ c.parameterChart.symm x :=
    (c.parameter_inverse_smooth x hx).contDiffAt
      (c.parameterChart.open_target.mem_nhds hx)
  have hparameter : HasDerivAt (c.parameterChart : ℝ → ℝ)
      (deriv (c.parameterChart : ℝ → ℝ) t) t :=
    (hparameterSmooth.differentiableAt (by simp)).hasDerivAt
  have hinverse : HasDerivAt c.parameterChart.symm
      (deriv c.parameterChart.symm x) x :=
    (hinverseSmooth.differentiableAt (by simp)).hasDerivAt
  have hcompose := hparameter.comp x hinverse
  have heventually : id =ᶠ[𝓝 x]
      (c.parameterChart : ℝ → ℝ) ∘ c.parameterChart.symm := by
    filter_upwards [c.parameterChart.open_target.mem_nhds hx] with w hw
    simpa only [Function.comp_apply, id_eq] using
      (c.parameterChart.right_inv hw).symm
  have hcompose' := hcompose.congr_of_eventuallyEq heventually
  have hproduct : 1 = deriv (c.parameterChart : ℝ → ℝ) t *
      deriv c.parameterChart.symm x := by
    simpa [t] using hcompose'.deriv
  intro hzero
  rw [hzero] at hproduct
  simp at hproduct

lemma costaBoundaryProjection_inner_deriv
    {γ : ℝ → ℂ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) (u : ℂ) :
    deriv (fun s : ℝ ↦ innerSL ℝ u (γ s)) t = innerSL ℝ u (deriv γ t) := by
  have h := (innerSL ℝ u).hasFDerivAt.comp t hγ.hasFDerivAt
  have hd := h.hasDerivAt.deriv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    fderiv_apply_one_eq_deriv] using hd

/-- The actual tangent-projection chart has derivative at least `1/2`
throughout its fixed central interval. This quantitative lower bound follows
from the curvature and speed bounds, not from a convention on the chart. -/
theorem CostaBoundaryProjectionFlatteningChart.parameter_deriv_ge_half
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (t₀ : ℝ) (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀) :
    ∀ x ∈ closedBall 0 (1 / 32 : ℝ),
      (1 / 2 : ℝ) ≤ deriv (c.parameterChart : ℝ → ℝ)
        (c.parameterChart.symm x) := by
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let p : ℝ → ℝ := costaBoundaryTangentProjection γ t₀
  have hvpos : 0 < v := by dsimp [v]; linarith
  have hvne : v ≠ 0 := ne_of_gt hvpos
  have hu : ‖u‖ = 1 := by
    change ‖(v⁻¹ : ℝ) • deriv γ t₀‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos)]
    dsimp [v]
    field_simp [hvne]
  have hvInv : v⁻¹ ≤ 2 := by
    calc
      v⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
        (inv_le_inv₀ hvpos (by norm_num)).2 (by simpa [v] using hspeed)
      _ = 2 := by norm_num
  have hγ2 : ContDiff ℝ 2 γ := hγ.of_le (by norm_num)
  have hderivC1 : ContDiff ℝ 1 (deriv γ) := hγ2.deriv'
  have hderivDiff : Differentiable ℝ (deriv γ) :=
    hderivC1.differentiable (by norm_num)
  have htangentLip : LipschitzWith (2 : NNReal) (deriv γ) := by
    apply lipschitzWith_of_nnnorm_deriv_le hderivDiff
    intro t
    exact_mod_cast hsecond t
  have hcurveDiff : Differentiable ℝ γ := hγ.differentiable (by simp)
  have hnormdiff (t : ℝ) :
      ‖deriv γ t - deriv γ t₀‖ ≤ 2 * |t - t₀| := by
    have hdist := htangentLip.dist_le_mul t t₀
    rw [Real.dist_eq] at hdist
    simpa [dist_eq_norm, Real.norm_eq_abs] using hdist
  have hpderiv (t : ℝ) :
      deriv p t = v⁻¹ * inner ℝ u (deriv γ t) := by
    change deriv (fun s : ℝ ↦ v⁻¹ *
      (innerSL ℝ u (γ s) - innerSL ℝ u (γ t₀))) t =
        v⁻¹ * inner ℝ u (deriv γ t)
    rw [deriv_const_mul_field, deriv_sub_const,
      costaBoundaryProjection_inner_deriv (hcurveDiff t) u,
      innerSL_apply_apply]
  have hpcenter : deriv p t₀ = 1 := by
    rw [hpderiv]
    change v⁻¹ * innerSL ℝ (v⁻¹ • deriv γ t₀) (deriv γ t₀) = 1
    rw [innerSL_apply_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    dsimp [v]
    field_simp [hvne]
  have hpError (t : ℝ) : |deriv p t - 1| ≤ 4 * |t - t₀| := by
    rw [← hpcenter, hpderiv t, hpderiv t₀, ← mul_sub, ← inner_sub_right]
    have hinner := abs_real_inner_le_norm u (deriv γ t - deriv γ t₀)
    calc
      |v⁻¹ * inner ℝ u (deriv γ t - deriv γ t₀)| =
          v⁻¹ * |inner ℝ u (deriv γ t - deriv γ t₀)| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hvpos)]
      _ ≤ v⁻¹ * (‖u‖ * ‖deriv γ t - deriv γ t₀‖) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = v⁻¹ * ‖deriv γ t - deriv γ t₀‖ := by rw [hu]; ring
      _ ≤ 2 * ‖deriv γ t - deriv γ t₀‖ :=
        mul_le_mul_of_nonneg_right hvInv (norm_nonneg _)
      _ ≤ 2 * (2 * |t - t₀|) :=
        mul_le_mul_of_nonneg_left (hnormdiff t) (by norm_num)
      _ = 4 * |t - t₀| := by ring
  intro x hx
  have hxTarget : x ∈ c.parameterChart.target := by
    apply c.target_uniform_radius
    exact hx
  let t : ℝ := c.parameterChart.symm x
  have htSource : t ∈ c.parameterChart.source := by
    dsimp [t]
    exact c.parameterChart.map_target hxTarget
  have htdist : |t - t₀| < (1 / 8 : ℝ) := by
    have htBall : t ∈ ball t₀ (1 / 8 : ℝ) := by
      simpa [t, c.parameter_source] using htSource
    simpa [Real.dist_eq] using htBall
  have hpLower : (1 / 2 : ℝ) ≤ deriv p t := by
    have h := abs_le.mp (hpError t)
    nlinarith [htdist, h.1]
  have hparameterDerivEq : deriv (c.parameterChart : ℝ → ℝ) t = deriv p t :=
    congrArg (fun f : ℝ → ℝ ↦ deriv f t) c.parameter_formula
  rw [hparameterDerivEq]
  exact hpLower

/-- The tangent-projection chart preserves the article parameter's
orientation throughout the fixed central interval. -/
theorem CostaBoundaryProjectionFlatteningChart.parameter_deriv_pos
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (t₀ : ℝ) (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀) :
    ∀ x ∈ closedBall 0 (1 / 32 : ℝ),
      0 < deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x) := by
  intro x hx
  have h := c.parameter_deriv_ge_half γ hγ hsecond t₀ hspeed x hx
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) h

/-- The inverse tangent projection is `2`-Lipschitz on the fixed central
coordinate interval. The estimate follows from the actual inverse-function
derivative and the quantitative lower bound on the forward derivative. -/
theorem CostaBoundaryProjectionFlatteningChart.parameter_inverse_dist_le_two
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (t₀ : ℝ) (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    {x y : ℝ} (hx : x ∈ closedBall 0 (1 / 32 : ℝ))
    (hy : y ∈ closedBall 0 (1 / 32 : ℝ)) :
    dist (c.parameterChart.symm x) (c.parameterChart.symm y) ≤ 2 * dist x y := by
  have hderivBound (z : ℝ) (hz : z ∈ closedBall 0 (1 / 32 : ℝ)) :
      ‖deriv c.parameterChart.symm z‖ ≤ 2 := by
    have hzTarget : z ∈ c.parameterChart.target := c.target_uniform_radius hz
    let t : ℝ := c.parameterChart.symm z
    have htSource : t ∈ c.parameterChart.source := by
      dsimp [t]
      exact c.parameterChart.map_target hzTarget
    have hchartLower := c.parameter_deriv_ge_half γ hγ hsecond t₀ hspeed z hz
    have hchartPos : 0 < deriv (c.parameterChart : ℝ → ℝ) t :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hchartLower
    have hchartNe : deriv (c.parameterChart : ℝ → ℝ) t ≠ 0 := ne_of_gt hchartPos
    have hchartSmooth : ContDiffAt ℝ ∞ (c.parameterChart : ℝ → ℝ) t :=
      (c.parameter_smooth t htSource).contDiffAt
        (c.parameterChart.open_source.mem_nhds htSource)
    have hchartHas : HasDerivAt (c.parameterChart : ℝ → ℝ)
        (deriv (c.parameterChart : ℝ → ℝ) t) t :=
      (hchartSmooth.differentiableAt (by simp)).hasDerivAt
    have hinverseHas : HasDerivAt c.parameterChart.symm
        (deriv (c.parameterChart : ℝ → ℝ) t)⁻¹ z :=
      c.parameterChart.hasDerivAt_symm hzTarget hchartNe hchartHas
    have hinvBound : (deriv (c.parameterChart : ℝ → ℝ) t)⁻¹ ≤ 2 := by
      apply (inv_le_iff_one_le_mul₀' hchartPos).2
      nlinarith [hchartLower]
    rw [hinverseHas.deriv, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hchartPos)]
    exact hinvBound
  have hsymmDiff (z : ℝ) (hz : z ∈ closedBall 0 (1 / 32 : ℝ)) :
      DifferentiableAt ℝ c.parameterChart.symm z := by
    have hzTarget : z ∈ c.parameterChart.target := c.target_uniform_radius hz
    exact (c.parameter_inverse_smooth z hzTarget).contDiffAt
      (c.parameterChart.open_target.mem_nhds hzTarget) |>.differentiableAt (by simp)
  have hmv : ‖c.parameterChart.symm x - c.parameterChart.symm y‖ ≤
      2 * ‖x - y‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (C := 2)
      (s := closedBall 0 (1 / 32 : ℝ)) (f := c.parameterChart.symm)
      hsymmDiff hderivBound (convex_closedBall 0 _) hy hx
  simpa [dist_eq_norm] using hmv


/-- The actual graph in a tangent-normal chart has slope at most one on the
uniform central interval. The bound follows from the curve's curvature bound,
the speed lower bound, and the quantitative inverse chart; it is independent
of the particular curve and center. -/
theorem CostaBoundaryProjectionFlatteningChart.graph_deriv_norm_le_one
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (t₀ : ℝ) (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀) :
    ∀ x ∈ closedBall 0 (1 / 32 : ℝ), ‖deriv c.graphFunction x‖ ≤ 1 := by
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n : ℂ := Complex.I * u
  let p : ℝ → ℝ := costaBoundaryTangentProjection γ t₀
  let q : ℝ → ℝ := costaBoundaryNormalProjection γ t₀
  have hvpos : 0 < v := by dsimp [v]; linarith
  have hvne : v ≠ 0 := ne_of_gt hvpos
  have hu : ‖u‖ = 1 := by
    change ‖(v⁻¹ : ℝ) • deriv γ t₀‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos)]
    dsimp [v]
    field_simp [hvne]
  have hn : ‖n‖ = 1 := by
    dsimp [n]
    rw [norm_mul, Complex.norm_I, hu]
    norm_num
  have horth : inner ℝ n u = 0 := by
    change inner ℝ (Complex.I * u) u = 0
    exact costaBoundary_inner_I_mul_self_zero u
  have hvInv : v⁻¹ ≤ 2 := by
    calc
      v⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
        (inv_le_inv₀ hvpos (by norm_num)).2 (by simpa [v] using hspeed)
      _ = 2 := by norm_num
  have hγ2 : ContDiff ℝ 2 γ := hγ.of_le (by norm_num)
  have hderivC1 : ContDiff ℝ 1 (deriv γ) := hγ2.deriv'
  have hderivDiff : Differentiable ℝ (deriv γ) :=
    hderivC1.differentiable (by norm_num)
  have htangentLip : LipschitzWith (2 : NNReal) (deriv γ) := by
    apply lipschitzWith_of_nnnorm_deriv_le hderivDiff
    intro t
    exact_mod_cast hsecond t
  have hcurveDiff : Differentiable ℝ γ := hγ.differentiable (by simp)
  have hnormdiff (t : ℝ) :
      ‖deriv γ t - deriv γ t₀‖ ≤ 2 * |t - t₀| := by
    have hdist := htangentLip.dist_le_mul t t₀
    rw [Real.dist_eq] at hdist
    simpa [dist_eq_norm, Real.norm_eq_abs] using hdist
  have hpderiv (t : ℝ) :
      deriv p t = v⁻¹ * inner ℝ u (deriv γ t) := by
    change deriv (fun s : ℝ ↦ v⁻¹ *
      (innerSL ℝ u (γ s) - innerSL ℝ u (γ t₀))) t =
        v⁻¹ * inner ℝ u (deriv γ t)
    rw [deriv_const_mul_field, deriv_sub_const,
      costaBoundaryProjection_inner_deriv (hcurveDiff t) u,
      innerSL_apply_apply]
  have hpcenter : deriv p t₀ = 1 := by
    rw [hpderiv]
    change v⁻¹ * innerSL ℝ (v⁻¹ • deriv γ t₀) (deriv γ t₀) = 1
    rw [innerSL_apply_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    dsimp [v]
    field_simp [hvne]
  have hpError (t : ℝ) : |deriv p t - 1| ≤ 4 * |t - t₀| := by
    rw [← hpcenter, hpderiv t, hpderiv t₀, ← mul_sub, ← inner_sub_right]
    have hinner := abs_real_inner_le_norm u (deriv γ t - deriv γ t₀)
    calc
      |v⁻¹ * inner ℝ u (deriv γ t - deriv γ t₀)| =
          v⁻¹ * |inner ℝ u (deriv γ t - deriv γ t₀)| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hvpos)]
      _ ≤ v⁻¹ * (‖u‖ * ‖deriv γ t - deriv γ t₀‖) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = v⁻¹ * ‖deriv γ t - deriv γ t₀‖ := by rw [hu]; ring
      _ ≤ 2 * ‖deriv γ t - deriv γ t₀‖ :=
        mul_le_mul_of_nonneg_right hvInv (norm_nonneg _)
      _ ≤ 2 * (2 * |t - t₀|) :=
        mul_le_mul_of_nonneg_left (hnormdiff t) (by norm_num)
      _ = 4 * |t - t₀| := by ring
  have hqderiv (t : ℝ) :
      deriv q t = v⁻¹ * inner ℝ n (deriv γ t) := by
    change deriv (fun s : ℝ ↦ v⁻¹ *
      (innerSL ℝ n (γ s) - innerSL ℝ n (γ t₀))) t =
        v⁻¹ * inner ℝ n (deriv γ t)
    rw [deriv_const_mul_field, deriv_sub_const,
      costaBoundaryProjection_inner_deriv (hcurveDiff t) n,
      innerSL_apply_apply]
  have hγcenter : deriv γ t₀ = v • u := by
    change deriv γ t₀ = v • (v⁻¹ • deriv γ t₀)
    rw [smul_smul, mul_inv_cancel₀ hvne, one_smul]
  have hnormalCenter : inner ℝ n (deriv γ t₀) = 0 := by
    rw [hγcenter, real_inner_smul_right, horth]
    simp
  have hqError (t : ℝ) : |deriv q t| ≤ 4 * |t - t₀| := by
    rw [hqderiv]
    have hinner := abs_real_inner_le_norm n (deriv γ t - deriv γ t₀)
    have hrewrite : inner ℝ n (deriv γ t) =
        inner ℝ n (deriv γ t - deriv γ t₀) := by
      rw [inner_sub_right, hnormalCenter, sub_zero]
    rw [hrewrite]
    calc
      |v⁻¹ * inner ℝ n (deriv γ t - deriv γ t₀)| =
          v⁻¹ * |inner ℝ n (deriv γ t - deriv γ t₀)| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hvpos)]
      _ ≤ v⁻¹ * (‖n‖ * ‖deriv γ t - deriv γ t₀‖) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = v⁻¹ * ‖deriv γ t - deriv γ t₀‖ := by rw [hn]; ring
      _ ≤ 2 * ‖deriv γ t - deriv γ t₀‖ :=
        mul_le_mul_of_nonneg_right hvInv (norm_nonneg _)
      _ ≤ 2 * (2 * |t - t₀|) :=
        mul_le_mul_of_nonneg_left (hnormdiff t) (by norm_num)
      _ = 4 * |t - t₀| := by ring
  intro x hx
  have hxTarget : x ∈ c.parameterChart.target := by
    apply c.target_uniform_radius
    exact hx
  let t : ℝ := c.parameterChart.symm x
  have htSource : t ∈ c.parameterChart.source := by
    dsimp [t]
    exact c.parameterChart.map_target hxTarget
  have htdist : |t - t₀| < (1 / 8 : ℝ) := by
    have htBall : t ∈ ball t₀ (1 / 8 : ℝ) := by
      simpa [c.parameter_source] using htSource
    simpa [Real.dist_eq] using htBall
  have hpLower : (1 / 2 : ℝ) ≤ deriv p t := by
    have h := abs_le.mp (hpError t)
    nlinarith [htdist, h.1]
  have hpPositive : 0 < deriv p t := by linarith
  have hqSmall : |deriv q t| ≤ (1 / 2 : ℝ) := by
    calc
      |deriv q t| ≤ 4 * |t - t₀| := hqError t
      _ ≤ 4 * (1 / 8 : ℝ) := by gcongr
      _ = 1 / 2 := by norm_num
  have hpInverse : |(deriv p t)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr hpPositive)]
    apply (inv_le_iff_one_le_mul₀' hpPositive).2
    nlinarith [hpLower]
  have hederivEq :
      deriv (c.parameterChart : ℝ → ℝ) t = deriv p t :=
    congrArg (fun f : ℝ → ℝ ↦ deriv f t) c.parameter_formula
  have hederiv : HasDerivAt (c.parameterChart : ℝ → ℝ) (deriv p t) t := by
    have hAt := (c.parameter_smooth t htSource).contDiffAt
      (c.parameterChart.open_source.mem_nhds htSource)
    have h := hAt.differentiableAt (by simp)
    simpa only [hederivEq] using h.hasDerivAt
  have hinvderiv : HasDerivAt c.parameterChart.symm (deriv p t)⁻¹ x :=
    c.parameterChart.hasDerivAt_symm hxTarget (ne_of_gt hpPositive) hederiv
  have hnormalSmooth : ContDiff ℝ ∞ q := by
    dsimp [q, costaBoundaryNormalProjection]
    exact contDiff_const.mul
      (((innerSL ℝ n).contDiff.comp hγ).sub contDiff_const)
  have hnormalDeriv : HasDerivAt q (deriv q t) t := by
    exact (hnormalSmooth.differentiable (by simp) t).hasDerivAt
  have hnormalDeriv' :
      HasDerivAt (costaBoundaryNormalProjection γ t₀) (deriv q t) t := by
    simpa only [q] using hnormalDeriv
  have hgraphComp := hnormalDeriv'.comp x hinvderiv
  have hgraphDeriv :
      deriv c.graphFunction x = deriv q t * (deriv p t)⁻¹ := by
    calc
      deriv c.graphFunction x =
          deriv (costaBoundaryNormalProjection γ t₀ ∘ c.parameterChart.symm) x :=
        congrArg (fun f : ℝ → ℝ ↦ deriv f x) c.graph_formula
      _ = deriv q t * (deriv p t)⁻¹ := by
        simpa [t] using hgraphComp.deriv
  rw [hgraphDeriv]
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |deriv q t| * |(deriv p t)⁻¹| ≤ (1 / 2 : ℝ) * 2 :=
      mul_le_mul hqSmall hpInverse (abs_nonneg _) (by norm_num)
    _ = 1 := by norm_num

/-- Rotating the actual curve tangent by ninety degrees and expressing it in
the article's centered tangent-normal coordinates gives the graph conormal
`(-g',1)`, up to the parameter speed. This is the exact direction needed to
transport the article's Robin operator through the flattening shear. -/
theorem CostaBoundaryProjectionFlatteningChart.graph_rotated_tangent_coordinates
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
    (hspeed : 0 < ‖deriv γ t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (x : ℝ) (hx : x ∈ c.parameterChart.target) :
    costaBoundaryProjectionVectorCoordinates γ t₀
        (Complex.I * deriv γ (c.parameterChart.symm x)) =
      deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x) •
        (-deriv c.graphFunction x, 1) := by
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n : ℂ := Complex.I * u
  let p : ℝ → ℝ := costaBoundaryTangentProjection γ t₀
  let q : ℝ → ℝ := costaBoundaryNormalProjection γ t₀
  let t : ℝ := c.parameterChart.symm x
  have hvne : v ≠ 0 := ne_of_gt (by simpa [v] using hspeed)
  have hcurveDiff : Differentiable ℝ γ := hγ.differentiable (by simp)
  have hpderiv : deriv p t = v⁻¹ * inner ℝ u (deriv γ t) := by
    change deriv (fun s : ℝ ↦ v⁻¹ *
      (innerSL ℝ u (γ s) - innerSL ℝ u (γ t₀))) t =
        v⁻¹ * inner ℝ u (deriv γ t)
    rw [deriv_const_mul_field, deriv_sub_const,
      costaBoundaryProjection_inner_deriv (hcurveDiff t) u,
      innerSL_apply_apply]
  have hqderiv : deriv q t = v⁻¹ * inner ℝ n (deriv γ t) := by
    change deriv (fun s : ℝ ↦ v⁻¹ *
      (innerSL ℝ n (γ s) - innerSL ℝ n (γ t₀))) t =
        v⁻¹ * inner ℝ n (deriv γ t)
    rw [deriv_const_mul_field, deriv_sub_const,
      costaBoundaryProjection_inner_deriv (hcurveDiff t) n,
      innerSL_apply_apply]
  have hxTarget : x ∈ c.parameterChart.target := hx
  have ht : t = c.parameterChart.symm x := rfl
  have htSource : t ∈ c.parameterChart.source := by
    rw [ht]
    exact c.parameterChart.map_target hxTarget
  have hparameterDerivEq :
      deriv (c.parameterChart : ℝ → ℝ) t = deriv p t := by
    exact congrArg (fun f : ℝ → ℝ ↦ deriv f t) c.parameter_formula
  have hparameterSmooth :
      ContDiffAt ℝ ∞ (c.parameterChart : ℝ → ℝ) t := by
    exact (c.parameter_smooth t htSource).contDiffAt
      (c.parameterChart.open_source.mem_nhds htSource)
  have hparameterHas : HasDerivAt (c.parameterChart : ℝ → ℝ)
      (deriv p t) t := by
    have h := hparameterSmooth.differentiableAt (by simp)
    simpa only [hparameterDerivEq] using h.hasDerivAt
  have hparameterNe : deriv p t ≠ 0 := by
    have h := c.parameter_deriv_ne_zero γ t₀ x hxTarget
    rw [← hparameterDerivEq, ht]
    exact h
  have hinverseHas : HasDerivAt c.parameterChart.symm
      (deriv p t)⁻¹ x :=
    c.parameterChart.hasDerivAt_symm hxTarget hparameterNe hparameterHas
  have hqSmooth : ContDiff ℝ ∞ q := by
    dsimp [q, costaBoundaryNormalProjection]
    exact contDiff_const.mul
      (((innerSL ℝ n).contDiff.comp hγ).sub contDiff_const)
  have hqHas : HasDerivAt q (deriv q t) t :=
    (hqSmooth.differentiable (by simp) t).hasDerivAt
  have hqProjectionHas : HasDerivAt (costaBoundaryNormalProjection γ t₀)
      (deriv q t) t := by
    simpa only [q] using hqHas
  have hgraphComp := hqProjectionHas.comp x hinverseHas
  have hgraphDeriv : deriv c.graphFunction x =
      deriv q t * (deriv p t)⁻¹ := by
    calc
      deriv c.graphFunction x =
          deriv (costaBoundaryNormalProjection γ t₀ ∘ c.parameterChart.symm) x :=
        congrArg (fun f : ℝ → ℝ ↦ deriv f x) c.graph_formula
      _ = deriv q t * (deriv p t)⁻¹ := by
        simpa [t] using hgraphComp.deriv
  change (v⁻¹ * inner ℝ u (Complex.I * deriv γ t),
      v⁻¹ * inner ℝ n (Complex.I * deriv γ t)) =
    (deriv (c.parameterChart : ℝ → ℝ) t * (-deriv c.graphFunction x),
      deriv (c.parameterChart : ℝ → ℝ) t * 1)
  apply Prod.ext
  · change v⁻¹ * inner ℝ u (Complex.I * deriv γ t) =
      deriv (c.parameterChart : ℝ → ℝ) t * (-deriv c.graphFunction x)
    have hqderiv' : deriv q t =
        v⁻¹ * inner ℝ (Complex.I * u) (deriv γ t) := hqderiv
    rw [costaBoundary_inner_right_rotate, mul_neg, ← hqderiv',
      hparameterDerivEq, hgraphDeriv]
    field_simp [hparameterNe]
  · change v⁻¹ * inner ℝ (Complex.I * u) (Complex.I * deriv γ t) =
      deriv (c.parameterChart : ℝ → ℝ) t * 1
    rw [costaBoundary_inner_rotate_both, ← hpderiv, hparameterDerivEq]
    simp

/-- The normalized unit normal direction has the same graph-conormal
coordinates, with the exact nonzero scalar determined by curve speed and the
parameter-chart derivative. -/
theorem CostaBoundaryProjectionFlatteningChart.graph_unit_rotated_tangent_coordinates
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
    (hspeed : 0 < ‖deriv γ t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (x : ℝ) (hx : x ∈ c.parameterChart.target) :
    costaBoundaryProjectionVectorCoordinates γ t₀
        ((‖deriv γ (c.parameterChart.symm x)‖⁻¹ : ℝ) •
          (Complex.I * deriv γ (c.parameterChart.symm x))) =
      (‖deriv γ (c.parameterChart.symm x)‖⁻¹ *
          deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x)) •
        (-deriv c.graphFunction x, 1) := by
  rw [costaBoundaryProjectionVectorCoordinates_smul]
  rw [c.graph_rotated_tangent_coordinates γ hγ t₀ hspeed x hx]
  rw [smul_smul]

lemma costaBoundaryFrame_decomposition (u w : ℂ) (hu : ‖u‖ = 1) :
    inner ℝ u w • u + inner ℝ (Complex.I * u) w • (Complex.I * u) = w := by
  have hnormSq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h : Complex.normSq u = 1 := by rw [← Complex.sq_norm, hu]; norm_num
    rw [Complex.normSq_apply] at h
    nlinarith [h]
  apply Complex.ext
  · simp [Complex.inner, Complex.mul_re, Complex.mul_im]
    ring_nf
    calc
      w.re * u.re ^ 2 + w.re * u.im ^ 2 = w.re * (u.re ^ 2 + u.im ^ 2) := by ring
      _ = w.re := by rw [hnormSq]; ring
  · simp [Complex.inner, Complex.mul_re, Complex.mul_im]
    ring_nf
    calc
      u.re ^ 2 * w.im + w.im * u.im ^ 2 = w.im * (u.re ^ 2 + u.im ^ 2) := by ring
      _ = w.im := by rw [hnormSq]; ring

/-- The tangent-normal projection coordinates reconstruct every complex
vector in the actual orthonormal frame at the center of the chart. -/
theorem costaBoundaryProjectionVectorCoordinates_reconstruct
    (γ : ℝ → ℂ) (t₀ : ℝ) (hspeed : 0 < ‖deriv γ t₀‖) (w : ℂ) :
    let v : ℝ := ‖deriv γ t₀‖
    let u : ℂ := v⁻¹ • deriv γ t₀
    let n : ℂ := Complex.I * u
    w = (v * (costaBoundaryProjectionVectorCoordinates γ t₀ w).1) • u +
      (v * (costaBoundaryProjectionVectorCoordinates γ t₀ w).2) • n := by
  dsimp only
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n : ℂ := Complex.I * u
  have hvpos : 0 < v := by dsimp [v]; exact hspeed
  have hvne : v ≠ 0 := ne_of_gt hvpos
  have hu : ‖u‖ = 1 := by
    change ‖v⁻¹ • deriv γ t₀‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos)]
    dsimp [v]
    field_simp [hvne]
  have hfirst : v * (costaBoundaryProjectionVectorCoordinates γ t₀ w).1 =
      inner ℝ u w := by
    simp [costaBoundaryProjectionVectorCoordinates, v, u, n, mul_assoc, hvne]
  have hsecond : v * (costaBoundaryProjectionVectorCoordinates γ t₀ w).2 =
      inner ℝ n w := by
    simp [costaBoundaryProjectionVectorCoordinates, v, u, n, mul_assoc, hvne]
  rw [hfirst, hsecond]
  exact (costaBoundaryFrame_decomposition u w hu).symm

/-- In a tangent-normal chart, the affine frame image of each graph point is
the corresponding point of the original boundary curve. -/
theorem CostaBoundaryProjectionFlatteningChart.graph_parameter_affine_identity
    (γ : ℝ → ℂ) (t₀ : ℝ) (hspeed : 0 < ‖deriv γ t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (x : ℝ) (hx : x ∈ c.parameterChart.target) :
    let v : ℝ := ‖deriv γ t₀‖
    let u : ℂ := v⁻¹ • deriv γ t₀
    let n : ℂ := Complex.I * u
    γ (c.parameterChart.symm x) = γ t₀ + (v * x) • u +
      (v * c.graphFunction x) • n := by
  dsimp only
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n : ℂ := Complex.I * u
  let t : ℝ := c.parameterChart.symm x
  have hparameter : costaBoundaryTangentProjection γ t₀ t = x := by
    dsimp [t]
    rw [← c.parameter_formula]
    exact c.parameterChart.right_inv hx
  have hgraphProjection : costaBoundaryNormalProjection γ t₀ t =
      c.graphFunction x := by
    rw [c.graph_formula]
    rfl
  have hcoordinates : costaBoundaryProjectionVectorCoordinates γ t₀
      (γ t - γ t₀) = (x, c.graphFunction x) := by
    apply Prod.ext
    · change (v⁻¹ * inner ℝ u (γ t - γ t₀)) = x
      have hproj : v⁻¹ * inner ℝ u (γ t - γ t₀) =
          costaBoundaryTangentProjection γ t₀ t := by
        simp [costaBoundaryProjectionVectorCoordinates, costaBoundaryTangentProjection,
          v, u, inner_sub_right, innerSL_apply_apply]
      exact hproj.trans hparameter
    · change (v⁻¹ * inner ℝ n (γ t - γ t₀)) = c.graphFunction x
      have hproj : v⁻¹ * inner ℝ n (γ t - γ t₀) =
          costaBoundaryNormalProjection γ t₀ t := by
        simp [costaBoundaryProjectionVectorCoordinates, costaBoundaryNormalProjection,
          v, u, n, inner_sub_right, innerSL_apply_apply]
      exact hproj.trans hgraphProjection
  have hbase := costaBoundaryProjectionVectorCoordinates_reconstruct γ t₀ hspeed
    (γ t - γ t₀)
  have hreconstruct : γ t - γ t₀ =
      (v * (costaBoundaryProjectionVectorCoordinates γ t₀ (γ t - γ t₀)).1) • u +
        (v * (costaBoundaryProjectionVectorCoordinates γ t₀ (γ t - γ t₀)).2) • n := by
    simpa only [v, u, n] using hbase
  have hreconstruct' : γ t - γ t₀ =
      (v * x) • u + (v * c.graphFunction x) • n := by
    calc
      γ t - γ t₀ =
          (v * (costaBoundaryProjectionVectorCoordinates γ t₀ (γ t - γ t₀)).1) • u +
            (v * (costaBoundaryProjectionVectorCoordinates γ t₀ (γ t - γ t₀)).2) • n :=
        hreconstruct
      _ = (v * x) • u + (v * c.graphFunction x) • n := by rw [hcoordinates]
  have hsum : γ t₀ + (γ t - γ t₀) = γ t := by abel
  rw [← hsum, hreconstruct']
  abel

/-- The graph in a tangent-normal chart has a universal second-derivative
bound on the same central interval. This is obtained by differentiating the
actual graph identity twice and using the explicit tangent and normal
projection formulas. -/
theorem CostaBoundaryProjectionFlatteningChart.graph_iteratedDeriv_two_norm_le_32
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (t₀ : ℝ) (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀) :
    ∀ x ∈ closedBall 0 (1 / 32 : ℝ),
      ‖iteratedDeriv 2 c.graphFunction x‖ ≤ 32 := by
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n : ℂ := Complex.I * u
  let p : ℝ → ℝ := costaBoundaryTangentProjection γ t₀
  let q : ℝ → ℝ := costaBoundaryNormalProjection γ t₀
  have hvpos : 0 < v := by dsimp [v]; linarith
  have hvne : v ≠ 0 := ne_of_gt hvpos
  have hu : ‖u‖ = 1 := by
    change ‖(v⁻¹ : ℝ) • deriv γ t₀‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos)]
    dsimp [v]
    field_simp [hvne]
  have hn : ‖n‖ = 1 := by
    dsimp [n]
    rw [norm_mul, Complex.norm_I, hu]
    norm_num
  have horth : inner ℝ n u = 0 := by
    change inner ℝ (Complex.I * u) u = 0
    exact costaBoundary_inner_I_mul_self_zero u
  have hvInv : v⁻¹ ≤ 2 := by
    calc
      v⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
        (inv_le_inv₀ hvpos (by norm_num)).2 (by simpa [v] using hspeed)
      _ = 2 := by norm_num
  have hγ2 : ContDiff ℝ 2 γ := hγ.of_le (by norm_num)
  have hderivC1 : ContDiff ℝ 1 (deriv γ) := hγ2.deriv'
  have hderivDiff : Differentiable ℝ (deriv γ) :=
    hderivC1.differentiable (by norm_num)
  have htangentLip : LipschitzWith (2 : NNReal) (deriv γ) := by
    apply lipschitzWith_of_nnnorm_deriv_le hderivDiff
    intro t
    exact_mod_cast hsecond t
  have hcurveDiff : Differentiable ℝ γ := hγ.differentiable (by simp)
  have hnormdiff (t : ℝ) :
      ‖deriv γ t - deriv γ t₀‖ ≤ 2 * |t - t₀| := by
    have hdist := htangentLip.dist_le_mul t t₀
    rw [Real.dist_eq] at hdist
    simpa [dist_eq_norm, Real.norm_eq_abs] using hdist
  have hpderivSL (t : ℝ) :
      deriv p t = v⁻¹ * innerSL ℝ u (deriv γ t) := by
    change deriv (fun s : ℝ ↦ v⁻¹ *
      (innerSL ℝ u (γ s) - innerSL ℝ u (γ t₀))) t = _
    rw [deriv_const_mul_field, deriv_sub_const,
      costaBoundaryProjection_inner_deriv (hcurveDiff t) u]
  have hpderiv :
      ∀ t : ℝ, deriv p t = v⁻¹ * inner ℝ u (deriv γ t) := by
    intro t
    rw [hpderivSL, innerSL_apply_apply]
  have hpderivFun : deriv p = fun t ↦ v⁻¹ * innerSL ℝ u (deriv γ t) :=
    funext hpderivSL
  have hpcenter : deriv p t₀ = 1 := by
    rw [hpderiv t₀]
    change v⁻¹ * innerSL ℝ (v⁻¹ • deriv γ t₀) (deriv γ t₀) = 1
    rw [innerSL_apply_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    dsimp [v]
    field_simp [hvne]
  have hpError (t : ℝ) : |deriv p t - 1| ≤ 4 * |t - t₀| := by
    rw [← hpcenter, hpderiv t, hpderiv t₀, ← mul_sub, ← inner_sub_right]
    have hinner := abs_real_inner_le_norm u (deriv γ t - deriv γ t₀)
    calc
      |v⁻¹ * inner ℝ u (deriv γ t - deriv γ t₀)| =
          v⁻¹ * |inner ℝ u (deriv γ t - deriv γ t₀)| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hvpos)]
      _ ≤ v⁻¹ * (‖u‖ * ‖deriv γ t - deriv γ t₀‖) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = v⁻¹ * ‖deriv γ t - deriv γ t₀‖ := by rw [hu]; ring
      _ ≤ 2 * ‖deriv γ t - deriv γ t₀‖ :=
        mul_le_mul_of_nonneg_right hvInv (norm_nonneg _)
      _ ≤ 2 * (2 * |t - t₀|) :=
        mul_le_mul_of_nonneg_left (hnormdiff t) (by norm_num)
      _ = 4 * |t - t₀| := by ring
  have hpSecond :
      ∀ t : ℝ, iteratedDeriv 2 p t =
        v⁻¹ * inner ℝ u (deriv (deriv γ) t) := by
    intro t
    rw [iteratedDeriv_succ, iteratedDeriv_one, hpderivFun]
    change deriv (fun s : ℝ ↦ v⁻¹ * innerSL ℝ u (deriv γ s)) t = _
    rw [deriv_const_mul_field,
      costaBoundaryProjection_inner_deriv (hderivDiff t),
      innerSL_apply_apply]
  have hqderivSL (t : ℝ) :
      deriv q t = v⁻¹ * innerSL ℝ n (deriv γ t) := by
    change deriv (fun s : ℝ ↦ v⁻¹ *
      (innerSL ℝ n (γ s) - innerSL ℝ n (γ t₀))) t = _
    rw [deriv_const_mul_field, deriv_sub_const,
      costaBoundaryProjection_inner_deriv (hcurveDiff t) n]
  have hqderiv :
      ∀ t : ℝ, deriv q t = v⁻¹ * inner ℝ n (deriv γ t) := by
    intro t
    rw [hqderivSL, innerSL_apply_apply]
  have hqderivFun : deriv q = fun t ↦ v⁻¹ * innerSL ℝ n (deriv γ t) :=
    funext hqderivSL
  have hqSecond :
      ∀ t : ℝ, iteratedDeriv 2 q t =
        v⁻¹ * inner ℝ n (deriv (deriv γ) t) := by
    intro t
    rw [iteratedDeriv_succ, iteratedDeriv_one, hqderivFun]
    change deriv (fun s : ℝ ↦ v⁻¹ * innerSL ℝ n (deriv γ s)) t = _
    rw [deriv_const_mul_field,
      costaBoundaryProjection_inner_deriv (hderivDiff t),
      innerSL_apply_apply]
  have hpSecondBound (t : ℝ) : |iteratedDeriv 2 p t| ≤ 4 := by
    rw [hpSecond]
    have hinner := abs_real_inner_le_norm u (deriv (deriv γ) t)
    calc
      |v⁻¹ * inner ℝ u (deriv (deriv γ) t)| =
          v⁻¹ * |inner ℝ u (deriv (deriv γ) t)| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hvpos)]
      _ ≤ v⁻¹ * (‖u‖ * ‖deriv (deriv γ) t‖) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = v⁻¹ * ‖deriv (deriv γ) t‖ := by rw [hu]; ring
      _ ≤ 2 * ‖deriv (deriv γ) t‖ :=
        mul_le_mul_of_nonneg_right hvInv (norm_nonneg _)
      _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left (hsecond t) (by norm_num)
      _ = 4 := by norm_num
  have hqSecondBound (t : ℝ) : |iteratedDeriv 2 q t| ≤ 4 := by
    rw [hqSecond]
    have hinner := abs_real_inner_le_norm n (deriv (deriv γ) t)
    calc
      |v⁻¹ * inner ℝ n (deriv (deriv γ) t)| =
          v⁻¹ * |inner ℝ n (deriv (deriv γ) t)| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hvpos)]
      _ ≤ v⁻¹ * (‖n‖ * ‖deriv (deriv γ) t‖) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = v⁻¹ * ‖deriv (deriv γ) t‖ := by rw [hn]; ring
      _ ≤ 2 * ‖deriv (deriv γ) t‖ :=
        mul_le_mul_of_nonneg_right hvInv (norm_nonneg _)
      _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left (hsecond t) (by norm_num)
      _ = 4 := by norm_num
  intro x hx
  have hxTarget : x ∈ c.parameterChart.target := by
    apply c.target_uniform_radius
    exact hx
  let t : ℝ := c.parameterChart.symm x
  have htSource : t ∈ c.parameterChart.source := by
    dsimp [t]
    exact c.parameterChart.map_target hxTarget
  have htdist : |t - t₀| < (1 / 8 : ℝ) := by
    have htBall : t ∈ ball t₀ (1 / 8 : ℝ) := by
      simpa [c.parameter_source] using htSource
    simpa [Real.dist_eq] using htBall
  have hpLower : (1 / 2 : ℝ) ≤ deriv p t := by
    have h := abs_le.mp (hpError t)
    nlinarith [htdist, h.1]
  have hxEq : c.parameterChart t = x := by
    dsimp [t]
    exact c.parameterChart.right_inv hxTarget
  have hlocal : q =ᶠ[𝓝 t] c.graphFunction ∘ (c.parameterChart : ℝ → ℝ) := by
    filter_upwards [c.parameterChart.open_source.mem_nhds htSource] with s hs
    have heq := congrFun c.graph_formula (c.parameterChart s)
    change c.graphFunction (c.parameterChart s) =
      costaBoundaryNormalProjection γ t₀
        (c.parameterChart.symm (c.parameterChart s)) at heq
    rw [c.parameterChart.left_inv hs] at heq
    exact heq.symm
  have hgAt : ContDiffAt ℝ 2 c.graphFunction (c.parameterChart t) := by
    have h := c.graph_smooth (c.parameterChart t) (c.parameterChart.map_source htSource)
    exact (h.contDiffAt (c.parameterChart.open_target.mem_nhds
      (c.parameterChart.map_source htSource))).of_le (by norm_num)
  have heAt : ContDiffAt ℝ 2 (c.parameterChart : ℝ → ℝ) t := by
    have h := c.parameter_smooth t htSource
    exact (h.contDiffAt (c.parameterChart.open_source.mem_nhds htSource)).of_le
      (by norm_num)
  have hchain := iteratedDeriv_comp_two hgAt heAt
  have hformula₂ :
      iteratedDeriv 2 q t =
        iteratedDeriv 2 c.graphFunction (c.parameterChart t) *
            deriv (c.parameterChart : ℝ → ℝ) t ^ 2 +
          deriv c.graphFunction (c.parameterChart t) *
            iteratedDeriv 2 (c.parameterChart : ℝ → ℝ) t := by
    calc
      iteratedDeriv 2 q t =
          iteratedDeriv 2 (c.graphFunction ∘ (c.parameterChart : ℝ → ℝ)) t :=
        hlocal.iteratedDeriv_eq 2
      _ = _ := hchain
  have hederiv :
      deriv (c.parameterChart : ℝ → ℝ) t = deriv p t :=
    congrArg (fun f : ℝ → ℝ ↦ deriv f t) c.parameter_formula
  have heiterated :
      iteratedDeriv 2 (c.parameterChart : ℝ → ℝ) t = iteratedDeriv 2 p t :=
    congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv 2 f t) c.parameter_formula
  have hformulaGraph :
      iteratedDeriv 2 q t =
        iteratedDeriv 2 c.graphFunction x * (deriv p t) ^ 2 +
          deriv c.graphFunction x * iteratedDeriv 2 p t := by
    simpa [hxEq, hederiv, heiterated] using hformula₂
  have hgFirst : |deriv c.graphFunction x| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using
      c.graph_deriv_norm_le_one γ hγ hsecond t₀ hspeed x hx
  have hproductEq :
      iteratedDeriv 2 c.graphFunction x * (deriv p t) ^ 2 =
        iteratedDeriv 2 q t - deriv c.graphFunction x * iteratedDeriv 2 p t := by
    linarith [hformulaGraph]
  have hproductBound :
      |iteratedDeriv 2 c.graphFunction x| * (deriv p t) ^ 2 ≤ 8 := by
    calc
      |iteratedDeriv 2 c.graphFunction x| * (deriv p t) ^ 2 =
          |iteratedDeriv 2 c.graphFunction x| * |(deriv p t) ^ 2| := by
        rw [abs_of_nonneg (sq_nonneg (deriv p t))]
      _ = |iteratedDeriv 2 c.graphFunction x * (deriv p t) ^ 2| := by
        rw [← abs_mul]
      _ = |iteratedDeriv 2 q t - deriv c.graphFunction x * iteratedDeriv 2 p t| := by
        rw [hproductEq]
      _ ≤ |iteratedDeriv 2 q t| +
            |deriv c.graphFunction x * iteratedDeriv 2 p t| := by
        simpa using (abs_sub_le (iteratedDeriv 2 q t) 0
          (deriv c.graphFunction x * iteratedDeriv 2 p t))
      _ = |iteratedDeriv 2 q t| +
            |deriv c.graphFunction x| * |iteratedDeriv 2 p t| := by rw [abs_mul]
      _ ≤ 4 + 1 * 4 := by
        exact add_le_add (hqSecondBound t)
          (mul_le_mul hgFirst (hpSecondBound t) (abs_nonneg _) (by norm_num))
      _ = 8 := by norm_num
  have hpSquare : (1 / 4 : ℝ) ≤ (deriv p t) ^ 2 := by nlinarith [hpLower]
  have hproductAbs :
      |iteratedDeriv 2 c.graphFunction x * (deriv p t) ^ 2| =
        |iteratedDeriv 2 c.graphFunction x| * (deriv p t) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (deriv p t))]
  have hsmall : |iteratedDeriv 2 c.graphFunction x| * (1 / 4 : ℝ) ≤ 8 := by
    have hproductBound' :
        |iteratedDeriv 2 c.graphFunction x * (deriv p t) ^ 2| ≤ 8 := by
      rw [hproductAbs]
      exact hproductBound
    calc
      |iteratedDeriv 2 c.graphFunction x| * (1 / 4 : ℝ) ≤
          |iteratedDeriv 2 c.graphFunction x| * (deriv p t) ^ 2 :=
        mul_le_mul_of_nonneg_left hpSquare (abs_nonneg _)
      _ = |iteratedDeriv 2 c.graphFunction x * (deriv p t) ^ 2| :=
        hproductAbs.symm
      _ ≤ 8 := hproductBound'
  rw [Real.norm_eq_abs]
  nlinarith [hsmall]

/-- The second derivative of the tangent-normal graph is Holder on its fixed
central interval whenever the actual curve has a uniform third-derivative
bound. The proof differentiates the actual projection identity three times;
it does not extend the graph outside the chart or assume a Holder estimate. -/
theorem CostaBoundaryProjectionFlatteningChart.graph_second_deriv_holderOn
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (M : NNReal) (hthird : ∀ t : ℝ, ‖iteratedDeriv 3 γ t‖ ≤ (M : ℝ))
    (t₀ : ℝ) (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (α : NNReal) (hα : α ≤ 1) :
    HolderOnWith (32 * M + 4608) α
      (fun x : ℝ ↦ iteratedDeriv 2 c.graphFunction x)
      (closedBall 0 (1 / 32 : ℝ)) := by
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n : ℂ := Complex.I * u
  let p : ℝ → ℝ := costaBoundaryTangentProjection γ t₀
  let q : ℝ → ℝ := costaBoundaryNormalProjection γ t₀
  let B : NNReal := 32 * M + 4608
  have hvpos : 0 < v := by dsimp [v]; linarith
  have hvne : v ≠ 0 := ne_of_gt hvpos
  have hu : ‖u‖ = 1 := by
    change ‖(v⁻¹ : ℝ) • deriv γ t₀‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos)]
    dsimp [v]
    field_simp [hvne]
  have hn : ‖n‖ = 1 := by
    dsimp [n]
    rw [norm_mul, Complex.norm_I, hu]
    norm_num
  have hvInv : v⁻¹ ≤ 2 := by
    calc
      v⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
        (inv_le_inv₀ hvpos (by norm_num)).2 (by simpa [v] using hspeed)
      _ = 2 := by norm_num
  have hγ3 : ContDiff ℝ 3 γ := hγ.of_le (by norm_num)
  have hγ2 : ContDiff ℝ 2 γ := hγ3.of_le (by norm_num)
  have hderivC2 : ContDiff ℝ 2 (deriv γ) := hγ3.deriv'
  have hderivC1 : ContDiff ℝ 1 (deriv γ) := hderivC2.of_le (by norm_num)
  have hderivDiff : Differentiable ℝ (deriv γ) :=
    hderivC1.differentiable (by norm_num)
  have hderiv2C1 : ContDiff ℝ 1 (deriv (deriv γ)) := hderivC2.deriv'
  have hderiv2Diff : Differentiable ℝ (deriv (deriv γ)) :=
    hderiv2C1.differentiable (by norm_num)
  have hcurveDiff : Differentiable ℝ γ := hγ.differentiable (by simp)
  have htangentLip : LipschitzWith (2 : NNReal) (deriv γ) := by
    apply lipschitzWith_of_nnnorm_deriv_le hderivDiff
    intro t
    exact_mod_cast hsecond t
  have hnormdiff (t : ℝ) :
      ‖deriv γ t - deriv γ t₀‖ ≤ 2 * |t - t₀| := by
    have hdist := htangentLip.dist_le_mul t t₀
    rw [Real.dist_eq] at hdist
    simpa [dist_eq_norm, Real.norm_eq_abs] using hdist
  have hpderivSL (t : ℝ) :
      deriv p t = v⁻¹ * innerSL ℝ u (deriv γ t) := by
    change deriv (fun s : ℝ ↦ v⁻¹ *
      (innerSL ℝ u (γ s) - innerSL ℝ u (γ t₀))) t = _
    rw [deriv_const_mul_field, deriv_sub_const,
      costaBoundaryProjection_inner_deriv (hcurveDiff t) u]
  have hpderiv (t : ℝ) :
      deriv p t = v⁻¹ * inner ℝ u (deriv γ t) := by
    rw [hpderivSL, innerSL_apply_apply]
  have hpderivFun : deriv p = fun t ↦ v⁻¹ * innerSL ℝ u (deriv γ t) :=
    funext hpderivSL
  have hpcenter : deriv p t₀ = 1 := by
    rw [hpderiv t₀]
    change v⁻¹ * innerSL ℝ (v⁻¹ • deriv γ t₀) (deriv γ t₀) = 1
    rw [innerSL_apply_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    dsimp [v]
    field_simp [hvne]
  have hpError (t : ℝ) : |deriv p t - 1| ≤ 4 * |t - t₀| := by
    rw [← hpcenter, hpderiv t, hpderiv t₀, ← mul_sub, ← inner_sub_right]
    have hinner := abs_real_inner_le_norm u (deriv γ t - deriv γ t₀)
    calc
      |v⁻¹ * inner ℝ u (deriv γ t - deriv γ t₀)| =
          v⁻¹ * |inner ℝ u (deriv γ t - deriv γ t₀)| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hvpos)]
      _ ≤ v⁻¹ * (‖u‖ * ‖deriv γ t - deriv γ t₀‖) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = v⁻¹ * ‖deriv γ t - deriv γ t₀‖ := by rw [hu]; ring
      _ ≤ 2 * ‖deriv γ t - deriv γ t₀‖ :=
        mul_le_mul_of_nonneg_right hvInv (norm_nonneg _)
      _ ≤ 2 * (2 * |t - t₀|) :=
        mul_le_mul_of_nonneg_left (hnormdiff t) (by norm_num)
      _ = 4 * |t - t₀| := by ring
  have hpSecond : ∀ t : ℝ, iteratedDeriv 2 p t =
      v⁻¹ * inner ℝ u (deriv (deriv γ) t) := by
    intro t
    rw [iteratedDeriv_succ, iteratedDeriv_one, hpderivFun]
    change deriv (fun s : ℝ ↦ v⁻¹ * innerSL ℝ u (deriv γ s)) t = _
    rw [deriv_const_mul_field,
      costaBoundaryProjection_inner_deriv (hderivDiff t),
      innerSL_apply_apply]
  have hpSecondFun : iteratedDeriv 2 p =
      fun t ↦ v⁻¹ * innerSL ℝ u (deriv (deriv γ) t) := funext (by
    intro t
    rw [hpSecond, innerSL_apply_apply])
  have hqderivSL (t : ℝ) :
      deriv q t = v⁻¹ * innerSL ℝ n (deriv γ t) := by
    change deriv (fun s : ℝ ↦ v⁻¹ *
      (innerSL ℝ n (γ s) - innerSL ℝ n (γ t₀))) t = _
    rw [deriv_const_mul_field, deriv_sub_const,
      costaBoundaryProjection_inner_deriv (hcurveDiff t) n]
  have hqderiv (t : ℝ) :
      deriv q t = v⁻¹ * inner ℝ n (deriv γ t) := by
    rw [hqderivSL, innerSL_apply_apply]
  have hqderivFun : deriv q = fun t ↦ v⁻¹ * innerSL ℝ n (deriv γ t) :=
    funext hqderivSL
  have hqSecond : ∀ t : ℝ, iteratedDeriv 2 q t =
      v⁻¹ * inner ℝ n (deriv (deriv γ) t) := by
    intro t
    rw [iteratedDeriv_succ, iteratedDeriv_one, hqderivFun]
    change deriv (fun s : ℝ ↦ v⁻¹ * innerSL ℝ n (deriv γ s)) t = _
    rw [deriv_const_mul_field,
      costaBoundaryProjection_inner_deriv (hderivDiff t),
      innerSL_apply_apply]
  have hqSecondFun : iteratedDeriv 2 q =
      fun t ↦ v⁻¹ * innerSL ℝ n (deriv (deriv γ) t) := funext (by
    intro t
    rw [hqSecond, innerSL_apply_apply])
  have hpThird (t : ℝ) : iteratedDeriv 3 p t =
      v⁻¹ * inner ℝ u (iteratedDeriv 3 γ t) := by
    calc
      iteratedDeriv 3 p t = deriv (iteratedDeriv 2 p) t := by
        rw [iteratedDeriv_succ]
      _ = deriv (fun s : ℝ ↦ v⁻¹ * innerSL ℝ u
          (deriv (deriv γ) s)) t := by rw [hpSecondFun]
      _ = v⁻¹ * inner ℝ u (iteratedDeriv 3 γ t) := by
        rw [deriv_const_mul_field,
          costaBoundaryProjection_inner_deriv (hderiv2Diff t) u,
          innerSL_apply_apply]
        simp [iteratedDeriv_succ]
  have hqThird (t : ℝ) : iteratedDeriv 3 q t =
      v⁻¹ * inner ℝ n (iteratedDeriv 3 γ t) := by
    calc
      iteratedDeriv 3 q t = deriv (iteratedDeriv 2 q) t := by
        rw [iteratedDeriv_succ]
      _ = deriv (fun s : ℝ ↦ v⁻¹ * innerSL ℝ n
          (deriv (deriv γ) s)) t := by rw [hqSecondFun]
      _ = v⁻¹ * inner ℝ n (iteratedDeriv 3 γ t) := by
        rw [deriv_const_mul_field,
          costaBoundaryProjection_inner_deriv (hderiv2Diff t) n,
          innerSL_apply_apply]
        simp [iteratedDeriv_succ]
  have hpSecondBound (t : ℝ) : |iteratedDeriv 2 p t| ≤ 4 := by
    rw [hpSecond]
    have hinner := abs_real_inner_le_norm u (deriv (deriv γ) t)
    calc
      |v⁻¹ * inner ℝ u (deriv (deriv γ) t)| =
          v⁻¹ * |inner ℝ u (deriv (deriv γ) t)| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hvpos)]
      _ ≤ v⁻¹ * (‖u‖ * ‖deriv (deriv γ) t‖) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = v⁻¹ * ‖deriv (deriv γ) t‖ := by rw [hu]; ring
      _ ≤ 2 * ‖deriv (deriv γ) t‖ :=
        mul_le_mul_of_nonneg_right hvInv (norm_nonneg _)
      _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left (hsecond t) (by norm_num)
      _ = 4 := by norm_num
  have hqSecondBound (t : ℝ) : |iteratedDeriv 2 q t| ≤ 4 := by
    rw [hqSecond]
    have hinner := abs_real_inner_le_norm n (deriv (deriv γ) t)
    calc
      |v⁻¹ * inner ℝ n (deriv (deriv γ) t)| =
          v⁻¹ * |inner ℝ n (deriv (deriv γ) t)| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hvpos)]
      _ ≤ v⁻¹ * (‖n‖ * ‖deriv (deriv γ) t‖) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = v⁻¹ * ‖deriv (deriv γ) t‖ := by rw [hn]; ring
      _ ≤ 2 * ‖deriv (deriv γ) t‖ :=
        mul_le_mul_of_nonneg_right hvInv (norm_nonneg _)
      _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left (hsecond t) (by norm_num)
      _ = 4 := by norm_num
  have hpThirdBound (t : ℝ) : |iteratedDeriv 3 p t| ≤ 2 * (M : ℝ) := by
    rw [hpThird]
    have hinner := abs_real_inner_le_norm u (iteratedDeriv 3 γ t)
    calc
      |v⁻¹ * inner ℝ u (iteratedDeriv 3 γ t)| =
          v⁻¹ * |inner ℝ u (iteratedDeriv 3 γ t)| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hvpos)]
      _ ≤ v⁻¹ * (‖u‖ * ‖iteratedDeriv 3 γ t‖) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = v⁻¹ * ‖iteratedDeriv 3 γ t‖ := by rw [hu]; ring
      _ ≤ 2 * ‖iteratedDeriv 3 γ t‖ :=
        mul_le_mul_of_nonneg_right hvInv (norm_nonneg _)
      _ ≤ 2 * (M : ℝ) :=
        mul_le_mul_of_nonneg_left (hthird t) (by norm_num)
  have hqThirdBound (t : ℝ) : |iteratedDeriv 3 q t| ≤ 2 * (M : ℝ) := by
    rw [hqThird]
    have hinner := abs_real_inner_le_norm n (iteratedDeriv 3 γ t)
    calc
      |v⁻¹ * inner ℝ n (iteratedDeriv 3 γ t)| =
          v⁻¹ * |inner ℝ n (iteratedDeriv 3 γ t)| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hvpos)]
      _ ≤ v⁻¹ * (‖n‖ * ‖iteratedDeriv 3 γ t‖) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = v⁻¹ * ‖iteratedDeriv 3 γ t‖ := by rw [hn]; ring
      _ ≤ 2 * ‖iteratedDeriv 3 γ t‖ :=
        mul_le_mul_of_nonneg_right hvInv (norm_nonneg _)
      _ ≤ 2 * (M : ℝ) :=
        mul_le_mul_of_nonneg_left (hthird t) (by norm_num)
  have hgraphThirdBound : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      |iteratedDeriv 3 c.graphFunction x| ≤ 32 * (M : ℝ) + 4608 := by
    intro x hx
    have hxTarget : x ∈ c.parameterChart.target := by
      apply c.target_uniform_radius
      exact hx
    let t : ℝ := c.parameterChart.symm x
    have htSource : t ∈ c.parameterChart.source := by
      dsimp [t]
      exact c.parameterChart.map_target hxTarget
    have htdist : |t - t₀| < (1 / 8 : ℝ) := by
      have htBall : t ∈ ball t₀ (1 / 8 : ℝ) := by
        simpa [c.parameter_source] using htSource
      simpa [Real.dist_eq] using htBall
    have hpLower : (1 / 2 : ℝ) ≤ deriv p t := by
      have h := abs_le.mp (hpError t)
      nlinarith [htdist, h.1]
    have hpUpper : deriv p t ≤ (3 / 2 : ℝ) := by
      have h := abs_le.mp (hpError t)
      nlinarith [htdist, h.2]
    have hxEq : c.parameterChart t = x := by
      dsimp [t]
      exact c.parameterChart.right_inv hxTarget
    have hlocal : q =ᶠ[𝓝 t] c.graphFunction ∘ (c.parameterChart : ℝ → ℝ) := by
      filter_upwards [c.parameterChart.open_source.mem_nhds htSource] with s hs
      have heq := congrFun c.graph_formula (c.parameterChart s)
      change c.graphFunction (c.parameterChart s) =
        costaBoundaryNormalProjection γ t₀
          (c.parameterChart.symm (c.parameterChart s)) at heq
      rw [c.parameterChart.left_inv hs] at heq
      exact heq.symm
    have hgAt : ContDiffAt ℝ 3 c.graphFunction (c.parameterChart t) := by
      have h := c.graph_smooth (c.parameterChart t) (c.parameterChart.map_source htSource)
      exact (h.contDiffAt (c.parameterChart.open_target.mem_nhds
        (c.parameterChart.map_source htSource))).of_le (by norm_num)
    have heAt : ContDiffAt ℝ 3 (c.parameterChart : ℝ → ℝ) t := by
      have h := c.parameter_smooth t htSource
      exact (h.contDiffAt (c.parameterChart.open_source.mem_nhds htSource)).of_le
        (by norm_num)
    have hchain := iteratedDeriv_comp_three hgAt heAt
    have hformulaThree : iteratedDeriv 3 q t =
        iteratedDeriv 3 c.graphFunction (c.parameterChart t) *
            deriv (c.parameterChart : ℝ → ℝ) t ^ 3 +
          3 * iteratedDeriv 2 c.graphFunction (c.parameterChart t) *
            iteratedDeriv 2 (c.parameterChart : ℝ → ℝ) t *
            deriv (c.parameterChart : ℝ → ℝ) t +
          deriv c.graphFunction (c.parameterChart t) *
            iteratedDeriv 3 (c.parameterChart : ℝ → ℝ) t := by
      calc
        iteratedDeriv 3 q t =
            iteratedDeriv 3 (c.graphFunction ∘ (c.parameterChart : ℝ → ℝ)) t :=
          hlocal.iteratedDeriv_eq 3
        _ = _ := hchain
    have hederiv : deriv (c.parameterChart : ℝ → ℝ) t = deriv p t :=
      congrArg (fun f : ℝ → ℝ ↦ deriv f t) c.parameter_formula
    have heiterated2 :
        iteratedDeriv 2 (c.parameterChart : ℝ → ℝ) t = iteratedDeriv 2 p t :=
      congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv 2 f t) c.parameter_formula
    have heiterated3 :
        iteratedDeriv 3 (c.parameterChart : ℝ → ℝ) t = iteratedDeriv 3 p t :=
      congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv 3 f t) c.parameter_formula
    have hformulaGraph : iteratedDeriv 3 q t =
        iteratedDeriv 3 c.graphFunction x * (deriv p t) ^ 3 +
          3 * iteratedDeriv 2 c.graphFunction x *
            iteratedDeriv 2 p t * deriv p t +
          deriv c.graphFunction x * iteratedDeriv 3 p t := by
      simpa [hxEq, hederiv, heiterated2, heiterated3] using hformulaThree
    have hgFirst : |deriv c.graphFunction x| ≤ 1 := by
      simpa only [Real.norm_eq_abs] using
        c.graph_deriv_norm_le_one γ hγ hsecond t₀ hspeed x hx
    have hgSecond : |iteratedDeriv 2 c.graphFunction x| ≤ 32 := by
      simpa only [Real.norm_eq_abs] using
        c.graph_iteratedDeriv_two_norm_le_32 γ hγ hsecond t₀ hspeed x hx
    let A : ℝ :=
      3 * iteratedDeriv 2 c.graphFunction x * iteratedDeriv 2 p t * deriv p t
    let D : ℝ := deriv c.graphFunction x * iteratedDeriv 3 p t
    have hproductEq : iteratedDeriv 3 c.graphFunction x * (deriv p t) ^ 3 =
        iteratedDeriv 3 q t - A - D := by
      nlinarith [hformulaGraph]
    have hpAbs : |deriv p t| ≤ (3 / 2 : ℝ) := by
      exact abs_le.mpr ⟨by linarith [hpLower], hpUpper⟩
    have htermTwo : |A| ≤ 576 := by
      dsimp [A]
      calc
        |3 * iteratedDeriv 2 c.graphFunction x * iteratedDeriv 2 p t * deriv p t| =
            3 * |iteratedDeriv 2 c.graphFunction x| *
              |iteratedDeriv 2 p t| * |deriv p t| := by
          rw [abs_mul, abs_mul, abs_mul]
          norm_num
        _ ≤ 3 * 32 * 4 * (3 / 2 : ℝ) := by
          calc
            3 * |iteratedDeriv 2 c.graphFunction x| *
                |iteratedDeriv 2 p t| * |deriv p t| ≤
              3 * 32 * |iteratedDeriv 2 p t| * |deriv p t| := by
                gcongr
            _ ≤ 3 * 32 * 4 * |deriv p t| := by
              gcongr
              exact hpSecondBound t
            _ ≤ 3 * 32 * 4 * (3 / 2 : ℝ) := by
              gcongr
        _ = 576 := by norm_num
    have htermThree : |D| ≤ 2 * (M : ℝ) := by
      dsimp [D]
      rw [abs_mul]
      calc
        |deriv c.graphFunction x| * |iteratedDeriv 3 p t| ≤
            1 * (2 * (M : ℝ)) :=
          mul_le_mul hgFirst (hpThirdBound t) (abs_nonneg _) (by positivity)
        _ = 2 * (M : ℝ) := by ring
    have htriangle : |iteratedDeriv 3 q t - A - D| ≤
        |iteratedDeriv 3 q t| + |A| + |D| := by
      have hfirst : |iteratedDeriv 3 q t - A| ≤
          |iteratedDeriv 3 q t| + |A| := by
        simpa [sub_eq_add_neg, abs_neg] using
          (abs_add_le (iteratedDeriv 3 q t) (-A))
      have hsecond : |(iteratedDeriv 3 q t - A) - D| ≤
          |iteratedDeriv 3 q t - A| + |D| := by
        simpa [sub_eq_add_neg, abs_neg] using
          (abs_add_le (iteratedDeriv 3 q t - A) (-D))
      calc
        |iteratedDeriv 3 q t - A - D| =
            |(iteratedDeriv 3 q t - A) - D| := by congr 1
        _ ≤ |iteratedDeriv 3 q t - A| + |D| := hsecond
        _ ≤ |iteratedDeriv 3 q t| + |A| + |D| := by nlinarith [hfirst]
    have hpNonneg : 0 ≤ deriv p t := by linarith [hpLower]
    have hpSquare : (1 / 4 : ℝ) ≤ (deriv p t) ^ 2 := by nlinarith [hpLower]
    have hpCube : (1 / 8 : ℝ) ≤ (deriv p t) ^ 3 := by
      calc
        (1 / 8 : ℝ) = (1 / 2) * (1 / 4) := by norm_num
        _ ≤ deriv p t * (deriv p t) ^ 2 :=
          by gcongr
        _ = (deriv p t) ^ 3 := by ring
    have hproductBound :
        |iteratedDeriv 3 c.graphFunction x| * (deriv p t) ^ 3 ≤
          4 * (M : ℝ) + 576 := by
      calc
        |iteratedDeriv 3 c.graphFunction x| * (deriv p t) ^ 3 =
            |iteratedDeriv 3 c.graphFunction x * (deriv p t) ^ 3| := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hpNonneg 3)]
        _ = |iteratedDeriv 3 q t - A - D| := by rw [hproductEq]
        _ ≤ |iteratedDeriv 3 q t| + |A| + |D| := htriangle
        _ ≤ 2 * (M : ℝ) + 576 + 2 * (M : ℝ) := by
          nlinarith [hqThirdBound t, htermTwo, htermThree]
        _ = 4 * (M : ℝ) + 576 := by ring
    have hgraphThird : |iteratedDeriv 3 c.graphFunction x| ≤
        32 * (M : ℝ) + 4608 := by
      have hscaled : |iteratedDeriv 3 c.graphFunction x| * (1 / 8 : ℝ) ≤
          4 * (M : ℝ) + 576 := by
        exact (mul_le_mul_of_nonneg_left hpCube (abs_nonneg _)).trans hproductBound
      nlinarith [hscaled]
    exact hgraphThird
  let f : ℝ → ℝ := fun x ↦ iteratedDeriv 2 c.graphFunction x
  have hderivRelation (x : ℝ) : deriv f x = iteratedDeriv 3 c.graphFunction x := by
    simp [f, iteratedDeriv_succ']
  have hfSmooth : ContDiffOn ℝ 1 f c.parameterChart.target := by
    have hderiv : ContDiffOn ℝ 2 (deriv c.graphFunction) c.parameterChart.target :=
      c.graph_smooth.deriv_of_isOpen c.parameterChart.open_target (by norm_num)
    have hderiv2 : ContDiffOn ℝ 1 (deriv (deriv c.graphFunction))
        c.parameterChart.target :=
      hderiv.deriv_of_isOpen c.parameterChart.open_target (by norm_num)
    simpa [f, iteratedDeriv_succ'] using hderiv2
  have hfDiff (x : ℝ) (hx : x ∈ closedBall 0 (1 / 32 : ℝ)) :
      DifferentiableAt ℝ f x := by
    have hxTarget := c.target_uniform_radius hx
    have hcont := hfSmooth.contDiffAt
      (c.parameterChart.open_target.mem_nhds hxTarget)
    exact hcont.differentiableAt (by norm_num)
  have hfBound (x : ℝ) (hx : x ∈ closedBall 0 (1 / 32 : ℝ)) :
      ‖deriv f x‖₊ ≤ B := by
    rw [hderivRelation x]
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    simpa [B] using hgraphThirdBound x hx
  have hLip : LipschitzOnWith B f (closedBall 0 (1 / 32 : ℝ)) :=
    (convex_closedBall 0 _).lipschitzOnWith_of_nnnorm_deriv_le hfDiff hfBound
  have hHolderOne : HolderOnWith B 1 f (closedBall 0 (1 / 32 : ℝ)) :=
    hLip.holderOnWith
  have hdiam : ∀ x : ℝ, x ∈ closedBall (0 : ℝ) (1 / 32 : ℝ) →
      ∀ y : ℝ, y ∈ closedBall (0 : ℝ) (1 / 32 : ℝ) →
        edist x y ≤ ((1 : NNReal) : ENNReal) := by
    intro x hx y hy
    have hxnorm : ‖x‖ ≤ (1 / 32 : ℝ) := by simpa [dist_eq_norm] using hx
    have hynorm : ‖y‖ ≤ (1 / 32 : ℝ) := by simpa [dist_eq_norm] using hy
    calc
      edist x y ≤ edist x 0 + edist 0 y := edist_triangle _ _ _
      _ = ENNReal.ofReal ‖x‖ + ENNReal.ofReal ‖y‖ := by
        simp [edist_dist, dist_eq_norm]
      _ ≤ ENNReal.ofReal (1 / 32 : ℝ) + ENNReal.ofReal (1 / 32 : ℝ) := by
        gcongr
      _ ≤ ((1 : NNReal) : ENNReal) := by
        rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 32)
          (by norm_num : (0 : ℝ) ≤ 1 / 32)]
        norm_num
  have hHolderAlpha : HolderOnWith (B * (1 : NNReal) ^ ((1:NNReal) - α : ℝ)) α
      f (closedBall 0 (1 / 32 : ℝ)) :=
    HolderOnWith.of_le (D := 1) hdiam hHolderOne hα
  simpa [f, B] using hHolderAlpha

/-- A uniform bound on the graph Hessian makes the graph slope Lipschitz on
the fixed central interval. Downgrading exponent one gives the exact
`alpha`-Holder estimate needed by the pulled-back principal coefficients. -/
theorem CostaBoundaryProjectionFlatteningChart.graph_deriv_holderOn
    {γ : ℝ → ℂ} {t₀ : ℝ}
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (α : NNReal) (hα : α ≤ 1)
    (hsecond : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖iteratedDeriv 2 c.graphFunction x‖ ≤ 32) :
    HolderOnWith 32 α (deriv c.graphFunction)
      (closedBall 0 (1 / 32 : ℝ)) := by
  let J : Set ℝ := closedBall 0 (1 / 32 : ℝ)
  let f : ℝ → ℝ := deriv c.graphFunction
  have hfSmooth : ContDiffOn ℝ 1 f c.parameterChart.target := by
    exact c.graph_smooth.deriv_of_isOpen c.parameterChart.open_target (by norm_num)
  have hfDiff (x : ℝ) (hx : x ∈ J) : DifferentiableAt ℝ f x := by
    have hxTarget : x ∈ c.parameterChart.target := by
      exact c.target_uniform_radius (by simpa [J] using hx)
    exact (hfSmooth.contDiffAt
      (c.parameterChart.open_target.mem_nhds hxTarget)).differentiableAt (by norm_num)
  have hderivRelation (x : ℝ) : deriv f x = iteratedDeriv 2 c.graphFunction x := by
    simp [f, iteratedDeriv_succ']
  have hfBound (x : ℝ) (hx : x ∈ J) : ‖deriv f x‖₊ ≤ (32 : NNReal) := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    rw [hderivRelation x]
    simpa [Real.norm_eq_abs] using hsecond x (by simpa [J] using hx)
  have hLip : LipschitzOnWith 32 f J :=
    (convex_closedBall 0 _).lipschitzOnWith_of_nnnorm_deriv_le hfDiff hfBound
  have hHolderOne : HolderOnWith 32 1 f J := hLip.holderOnWith
  have hdiam : ∀ x : ℝ, x ∈ J → ∀ y : ℝ, y ∈ J → edist x y ≤ 1 := by
    intro x hx y hy
    have hxnorm : ‖x‖ ≤ (1 / 32 : ℝ) := by
      simpa [J, dist_eq_norm] using hx
    have hynorm : ‖y‖ ≤ (1 / 32 : ℝ) := by
      simpa [J, dist_eq_norm] using hy
    calc
      edist x y ≤ edist x 0 + edist 0 y := edist_triangle _ _ _
      _ = ENNReal.ofReal ‖x‖ + ENNReal.ofReal ‖y‖ := by
        simp [edist_dist, dist_eq_norm]
      _ ≤ ENNReal.ofReal (1 / 32 : ℝ) + ENNReal.ofReal (1 / 32 : ℝ) := by
        gcongr
      _ ≤ ((1 : NNReal) : ENNReal) := by
        rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 32)
          (by norm_num : (0 : ℝ) ≤ 1 / 32)]
        norm_num
  have hHolderAlpha : HolderOnWith
      (32 * (1 : NNReal) ^ ((1 : NNReal) - α : ℝ)) α f J :=
    HolderOnWith.of_le (D := 1) hdiam hHolderOne hα
  simpa [J, f] using hHolderAlpha

/-- Holder estimates for the candidate coefficients of the Euclidean
Laplacian after a boundary graph is flattened. The slope bound supplies the
range needed for the quadratic normal coefficient; no smooth extension or
implicit regularity assumption on the graph is used. -/
theorem costaFlattenedLaplacianCoefficients_holderOn
    (g : ℝ → ℝ) (α D H : NNReal)
    (hSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv g x‖ ≤ 1)
    (hDerivHolder : HolderOnWith D α (deriv g)
      (closedBall 0 (1 / 32 : ℝ)))
    (hSecondHolder : HolderOnWith H α
      (fun x : ℝ ↦ iteratedDeriv 2 g x) (closedBall 0 (1 / 32 : ℝ))) :
    HolderOnWith D α (costaFlattenedLaplacianA12 g)
      (closedBall 0 (1 / 32 : ℝ) ×ˢ closedBall 0 (1 / 32 : ℝ)) ∧
    HolderOnWith (2 * D) α (costaFlattenedLaplacianA22 g)
      (closedBall 0 (1 / 32 : ℝ) ×ˢ closedBall 0 (1 / 32 : ℝ)) ∧
    HolderOnWith H α (costaFlattenedLaplacianB2 g)
      (closedBall 0 (1 / 32 : ℝ) ×ˢ closedBall 0 (1 / 32 : ℝ)) := by
  let J : Set ℝ := closedBall 0 (1 / 32 : ℝ)
  let Q : Set (ℝ × ℝ) := J ×ˢ J
  have hfst : HolderWith 1 1 (Prod.fst : ℝ × ℝ → ℝ) :=
    LipschitzWith.prod_fst.holderWith
  have hderivQ : HolderOnWith D α (fun z : ℝ × ℝ ↦ deriv g z.1) Q := by
    have h := hDerivHolder.comp (hfst.holderOnWith Q)
      (by intro z hz; exact hz.1)
    simpa [J, Q, Function.comp_def] using h
  have hderivMaps : MapsTo (fun z : ℝ × ℝ ↦ deriv g z.1) Q (Icc (-1) 1) := by
    intro z hz
    have hb : |deriv g z.1| ≤ 1 := by
      simpa [Real.norm_eq_abs] using hSlope z.1 hz.1
    exact abs_le.mp hb
  have hphiLip : LipschitzOnWith 2 (fun t : ℝ ↦ 1 + t ^ 2) (Icc (-1) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    have hxabs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hyabs : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hsum : |x + y| ≤ 2 := by
      calc
        |x + y| ≤ |x| + |y| := abs_add_le _ _
        _ ≤ 2 := by linarith
    change |(1 + x ^ 2) - (1 + y ^ 2)| ≤ (2 : ℝ) * |x - y|
    calc
      |(1 + x ^ 2) - (1 + y ^ 2)| = |x - y| * |x + y| := by
        rw [show (1 + x ^ 2) - (1 + y ^ 2) = (x - y) * (x + y) by ring,
          abs_mul]
      _ ≤ |x - y| * 2 := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = (2 : ℝ) * |x - y| := by ring
  have hphi : HolderOnWith 2 1 (fun t : ℝ ↦ 1 + t ^ 2) (Icc (-1) 1) :=
    hphiLip.holderOnWith
  have hnormal := hphi.comp hderivQ hderivMaps
  have hnormal' : HolderOnWith (2 * D) α
      (fun z : ℝ × ℝ ↦ 1 + (deriv g z.1) ^ 2) Q := by
    simpa [J, Q, Function.comp_def] using hnormal
  have hmixed : HolderOnWith D α
      (fun z : ℝ × ℝ ↦ -(deriv g z.1)) Q := by
    intro z hz w hw
    simpa only [edist_neg_neg] using hderivQ z hz w hw
  have hdrift : HolderOnWith H α
      (fun z : ℝ × ℝ ↦ -(iteratedDeriv 2 g z.1)) Q := by
    intro z hz w hw
    have hfstEdist : edist z.1 w.1 ≤ edist z w := by
      simpa using hfst.edist_le z w
    simpa only [edist_neg_neg] using
      hSecondHolder.edist_le_of_le hz.1 hw.1 hfstEdist
  refine ⟨?_, ?_, ?_⟩
  · change HolderOnWith D α (fun z : ℝ × ℝ ↦ -(deriv g z.1)) Q
    exact hmixed
  · change HolderOnWith (2 * D) α
      (fun z : ℝ × ℝ ↦ 1 + (deriv g z.1) ^ 2) Q
    exact hnormal'
  · change HolderOnWith H α
      (fun z : ℝ × ℝ ↦ -(iteratedDeriv 2 g z.1)) Q
    exact hdrift

/-- The coordinate trace of the second derivative transforms under the actual
graph shear with the displayed exact coefficients. This is a pointwise
chain-rule identity on the open graph chart; the graph need only be C² at the
point in question. -/
theorem costaBoundaryProjectionFlattening_coordinate_trace_formula
    (g : ℝ → ℝ) (v : ℝ × ℝ → ℝ) (z : ℝ × ℝ)
    (hg : ContDiffAt ℝ 2 g z.1)
    (hv : ContDiffAt ℝ 2 v (costaBoundaryProjectionFlattening g z)) :
    iteratedFDeriv ℝ 2 (v ∘ costaBoundaryProjectionFlattening g) z
        (fun _ : Fin 2 ↦ (1, 0)) +
      iteratedFDeriv ℝ 2 (v ∘ costaBoundaryProjectionFlattening g) z
        (fun _ : Fin 2 ↦ (0, 1)) =
    iteratedFDeriv ℝ 2 v (costaBoundaryProjectionFlattening g z)
        (fun _ : Fin 2 ↦ (1, 0)) +
      costaFlattenedLaplacianA12 g z *
        (iteratedFDeriv ℝ 2 v (costaBoundaryProjectionFlattening g z) ![(1, 0), (0, 1)] +
          iteratedFDeriv ℝ 2 v (costaBoundaryProjectionFlattening g z) ![(0, 1), (1, 0)]) +
      costaFlattenedLaplacianA22 g z *
        iteratedFDeriv ℝ 2 v (costaBoundaryProjectionFlattening g z)
          (fun _ : Fin 2 ↦ (0, 1)) +
      costaFlattenedLaplacianB2 g z *
        fderiv ℝ v (costaBoundaryProjectionFlattening g z) (0, 1) := by
  let eX : ℝ × ℝ := (1, 0)
  let eY : ℝ × ℝ := (0, 1)
  let F : ℝ × ℝ → ℝ × ℝ := costaBoundaryProjectionFlattening g
  let U : ℝ × ℝ → ℝ := v ∘ F
  let lineX : ℝ → ℝ × ℝ := costaAffinePlaneLine z eX
  let lineY : ℝ → ℝ × ℝ := costaAffinePlaneLine z eY
  let pathX : ℝ → ℝ × ℝ := F ∘ lineX
  let pathY : ℝ → ℝ × ℝ := F ∘ lineY
  let affineX : ℝ → ℝ := fun t ↦ z.1 + t
  let heightX : ℝ → ℝ := fun t ↦ z.2 - g (z.1 + t)
  let affineY : ℝ → ℝ := fun _ ↦ z.1
  let heightY : ℝ → ℝ := fun t ↦ z.2 + t - g z.1
  have hgDiff : DifferentiableAt ℝ g z.1 := hg.differentiableAt (by norm_num)
  have hGcomp : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ g p.1) z :=
    hg.comp z contDiffAt_fst
  have hFAt : ContDiffAt ℝ 2 F z := by
    change ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (p.1, p.2 - g p.1)) z
    exact contDiffAt_fst.prodMk (contDiffAt_snd.sub hGcomp)
  have hUAt : ContDiffAt ℝ 2 U z := hv.comp z hFAt
  have hlineXAt : ContDiffAt ℝ 2 lineX 0 := by
    change ContDiffAt ℝ 2 (fun t : ℝ ↦ z + t • eX) 0
    fun_prop
  have hlineYAt : ContDiffAt ℝ 2 lineY 0 := by
    change ContDiffAt ℝ 2 (fun t : ℝ ↦ z + t • eY) 0
    fun_prop
  have hlineXZero : lineX 0 = z := by simp [lineX, costaAffinePlaneLine]
  have hlineYZero : lineY 0 = z := by simp [lineY, costaAffinePlaneLine]
  have htraceX :
      iteratedDeriv 2 (U ∘ lineX) 0 =
        iteratedFDeriv ℝ 2 U z (fun _ : Fin 2 ↦ eX) := by
    have hUlineAt : ContDiffAt ℝ 2 U (lineX 0) := by rw [hlineXZero]; exact hUAt
    have h := iteratedDeriv_vcomp_two hUlineAt hlineXAt
    rw [hlineXZero] at h
    simpa [lineX, costaAffinePlaneLine_deriv, costaAffinePlaneLine_iteratedDeriv_two] using h
  have htraceY :
      iteratedDeriv 2 (U ∘ lineY) 0 =
        iteratedFDeriv ℝ 2 U z (fun _ : Fin 2 ↦ eY) := by
    have hUlineAt : ContDiffAt ℝ 2 U (lineY 0) := by rw [hlineYZero]; exact hUAt
    have h := iteratedDeriv_vcomp_two hUlineAt hlineYAt
    rw [hlineYZero] at h
    simpa [lineY, costaAffinePlaneLine_deriv, costaAffinePlaneLine_iteratedDeriv_two] using h
  have hAffineXAt : ContDiffAt ℝ 2 affineX 0 := by fun_prop
  have hgAtX : ContDiffAt ℝ 2 g (affineX 0) := by simpa [affineX] using hg
  have hgDiffX : DifferentiableAt ℝ g (affineX 0) := hgAtX.differentiableAt (by norm_num)
  have hHeightXAt : ContDiffAt ℝ 2 heightX 0 :=
    contDiffAt_const.sub (hgAtX.comp 0 hAffineXAt)
  have hAffineYAt : ContDiffAt ℝ 2 affineY 0 := by fun_prop
  have hHeightYAt : ContDiffAt ℝ 2 heightY 0 := by fun_prop
  have hpathX : pathX = fun t ↦ (affineX t, heightX t) := by
    funext t
    simp [pathX, lineX, affineX, heightX, costaAffinePlaneLine, F, eX,
      costaBoundaryProjectionFlattening]
  have hpathY : pathY = fun t ↦ (affineY t, heightY t) := by
    funext t
    simp [pathY, lineY, affineY, heightY, costaAffinePlaneLine, F, eY,
      costaBoundaryProjectionFlattening]
  have hAffineXDeriv : deriv affineX 0 = 1 := by
    simp [affineX]
  have hAffineXSecond : iteratedDeriv 2 affineX 0 = 0 := by
    rw [iteratedDeriv_const_add (by norm_num : (0 : ℕ) < 2) z.1]
    change iteratedDeriv 2 id 0 = 0
    rw [iteratedDeriv_id]
    norm_num
  have hAffineXZero : affineX 0 = z.1 := by simp [affineX]
  have hHeightXDeriv : deriv heightX 0 = -deriv g z.1 := by
    dsimp [heightX]
    rw [deriv_const_sub]
    have h := deriv_comp (x := 0) (h₂ := g) (h := affineX) hgDiffX
      (hAffineXAt.differentiableAt (by norm_num))
    have hchain : deriv (g ∘ affineX) 0 = deriv g z.1 := by
      rw [h]
      simp [hAffineXZero, hAffineXDeriv]
    have hcomp : deriv (fun t : ℝ ↦ g (z.1 + t)) 0 = deriv (g ∘ affineX) 0 := by
      congr 1
    rw [hcomp, hchain]
  have hCompXSecond :
      iteratedDeriv 2 (g ∘ affineX) 0 = iteratedDeriv 2 g z.1 := by
    rw [iteratedDeriv_comp_two hgAtX hAffineXAt]
    simp [affineX, hAffineXDeriv, hAffineXSecond]
  have hHeightXSecond : iteratedDeriv 2 heightX 0 = -iteratedDeriv 2 g z.1 := by
    change iteratedDeriv 2 (fun t ↦ z.2 - (g ∘ affineX) t) 0 = _
    rw [iteratedDeriv_const_sub (by norm_num : (0 : ℕ) < 2) z.2]
    rw [iteratedDeriv_neg, hCompXSecond]
  have hHeightYSecond : iteratedDeriv 2 heightY 0 = 0 := by
    have hfun : heightY = fun t : ℝ ↦ (z.2 - g z.1) + t := by
      funext t
      dsimp [heightY]
      ring
    rw [hfun]
    rw [iteratedDeriv_const_add (by norm_num : (0 : ℕ) < 2) (z.2 - g z.1)]
    change iteratedDeriv 2 id 0 = 0
    rw [iteratedDeriv_id]
    norm_num
  have hHeightYDeriv : deriv heightY 0 = 1 := by
    simp [heightY]
  have hpathXAt : ContDiffAt ℝ 2 pathX 0 := by
    rw [hpathX]
    exact hAffineXAt.prodMk hHeightXAt
  have hpathYAt : ContDiffAt ℝ 2 pathY 0 := by
    rw [hpathY]
    exact hAffineYAt.prodMk hHeightYAt
  have hpathXDeriv : deriv pathX 0 = (1, -deriv g z.1) := by
    rw [hpathX]
    have h := ((hAffineXAt.differentiableAt (by norm_num)).hasDerivAt.prodMk
      (hHeightXAt.differentiableAt (by norm_num)).hasDerivAt).deriv
    simpa [hAffineXDeriv, hHeightXDeriv] using h
  have hpathXSecond : iteratedDeriv 2 pathX 0 = (0, -iteratedDeriv 2 g z.1) := by
    rw [hpathX, costaIteratedDeriv_prodMk hAffineXAt hHeightXAt]
    simp [hAffineXSecond, hHeightXSecond]
  have hpathYDeriv : deriv pathY 0 = (0, 1) := by
    rw [hpathY]
    have h := ((hAffineYAt.differentiableAt (by norm_num)).hasDerivAt.prodMk
      (hHeightYAt.differentiableAt (by norm_num)).hasDerivAt).deriv
    have hAffineYDeriv : deriv affineY 0 = 0 := by simp [affineY]
    simpa [hAffineYDeriv, hHeightYDeriv] using h
  have hAffineYSecond : iteratedDeriv 2 affineY 0 = 0 := by
    simp [affineY, iteratedDeriv_succ']
  have hpathYSecond : iteratedDeriv 2 pathY 0 = (0, 0) := by
    rw [hpathY, costaIteratedDeriv_prodMk hAffineYAt hHeightYAt]
    simp [hAffineYSecond, hHeightYSecond]
  have hpathXZero : pathX 0 = F z := by
    simp [pathX, lineX, costaAffinePlaneLine, F, eX,
      costaBoundaryProjectionFlattening]
  have hpathYZero : pathY 0 = F z := by
    simp [pathY, lineY, costaAffinePlaneLine, F, eY,
      costaBoundaryProjectionFlattening]
  have hOuterX := iteratedDeriv_vcomp_two (by simpa [hpathXZero] using hv) hpathXAt
  have hOuterY := iteratedDeriv_vcomp_two (by simpa [hpathYZero] using hv) hpathYAt
  rw [hpathXZero, hpathXDeriv, hpathXSecond] at hOuterX
  rw [hpathYZero, hpathYDeriv, hpathYSecond] at hOuterY
  have hUlineX : U ∘ lineX = v ∘ pathX := by
    funext t
    rfl
  have hUlineY : U ∘ lineY = v ∘ pathY := by
    funext t
    rfl
  have hbilinear :
      (fderiv ℝ (fderiv ℝ v) (F z) (1, -deriv g z.1))
          (1, -deriv g z.1) +
        (fderiv ℝ (fderiv ℝ v) (F z) (0, 1)) (0, 1) =
      (fderiv ℝ (fderiv ℝ v) (F z) (1, 0)) (1, 0) +
        (-deriv g z.1) *
          ((fderiv ℝ (fderiv ℝ v) (F z) (1, 0)) (0, 1) +
            (fderiv ℝ (fderiv ℝ v) (F z) (0, 1)) (1, 0)) +
        (1 + (deriv g z.1) ^ 2) *
          ((fderiv ℝ (fderiv ℝ v) (F z) (0, 1)) (0, 1)) := by
    let H : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ v) (F z)
    have hvector : ((1 : ℝ), -deriv g z.1) =
        ((1 : ℝ), (0 : ℝ)) - deriv g z.1 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hvector]
    simp only [map_sub, map_smul, sub_apply, smul_apply]
    ring
  calc
    _ = iteratedDeriv 2 (U ∘ lineX) 0 + iteratedDeriv 2 (U ∘ lineY) 0 := by
      rw [htraceX, htraceY]
    _ = iteratedDeriv 2 (v ∘ pathX) 0 + iteratedDeriv 2 (v ∘ pathY) 0 := by
      rw [hUlineX, hUlineY]
    _ = _ := by
      rw [hOuterX, hOuterY]
      simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      simp only [costaFlattenedLaplacianA12, costaFlattenedLaplacianA22,
        costaFlattenedLaplacianB2]
      have hdrift :
          fderiv ℝ v (F z) (0, -iteratedDeriv 2 g z.1) =
            -iteratedDeriv 2 g z.1 * fderiv ℝ v (F z) (0, 1) := by
        have hvect : (0, -iteratedDeriv 2 g z.1) =
            (-(iteratedDeriv 2 g z.1)) • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp [Prod.smul_mk]
        rw [hvect, map_smul, smul_eq_mul]
      rw [hdrift]
      have hzero : fderiv ℝ v (F z) (0, 0) = 0 := by exact map_zero _
      rw [hzero]
      dsimp [F]
      linear_combination hbilinear

/-- The exact pullback formula for the Euclidean coordinate trace is expressed
by `costaFlattenedLaplacianOperator`. This is the coefficient identity needed
before applying any Schauder estimate: the graph and the flattened function
remain the actual inputs, with no model-boundary substitution. -/
theorem costaBoundaryProjectionFlattening_laplacian_eq_flattenedOperator
    (g : ℝ → ℝ) (v : ℝ × ℝ → ℝ) (z : ℝ × ℝ)
    (hg : ContDiffAt ℝ 2 g z.1)
    (hv : ContDiffAt ℝ 2 v (costaBoundaryProjectionFlattening g z)) :
    iteratedFDeriv ℝ 2 (v ∘ costaBoundaryProjectionFlattening g) z
        (fun _ : Fin 2 ↦ (1, 0)) +
      iteratedFDeriv ℝ 2 (v ∘ costaBoundaryProjectionFlattening g) z
        (fun _ : Fin 2 ↦ (0, 1)) =
      costaFlattenedLaplacianOperator g v z := by
  simpa [costaFlattenedLaplacianOperator] using
    costaBoundaryProjectionFlattening_coordinate_trace_formula g v z hg hv

/-- The second Fréchet derivative of the actual shear is the graph Hessian
composed with the first-coordinate projection, placed in the normal output
coordinate. The formula is local on an open graph domain, so it does not
require a global smooth extension of the graph. -/
theorem costaBoundaryProjectionFlattening_iteratedFDeriv_two_formula
    {s : Set ℝ} (hs : IsOpen s) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ 2 g s) (z : ℝ × ℝ) (hz : z.1 ∈ s) :
    iteratedFDeriv ℝ 2 (costaBoundaryProjectionFlattening g) z =
      (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ).prod
        (-(iteratedFDeriv ℝ 2 g z.1).compContinuousLinearMap
          (fun _ => (ContinuousLinearMap.fst ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ))) := by
  let fstL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let U : Set (ℝ × ℝ) := fstL ⁻¹' s
  have hUopen : IsOpen U := hs.preimage fstL.continuous
  have hUuniq : UniqueDiffOn ℝ U := hUopen.uniqueDiffOn
  have hzU : z ∈ U := hz
  have hcompOn : ContDiffOn ℝ 2 (g ∘ fstL) U := hg.comp_continuousLinearMap fstL
  have hsndOn : ContDiffOn ℝ 2 (Prod.snd : ℝ × ℝ → ℝ) U := contDiff_snd.contDiffOn
  have hsecOn : ContDiffOn ℝ 2 (Prod.snd - g ∘ fstL) U := hsndOn.sub hcompOn
  have hcompAt : ContDiffAt ℝ 2 (g ∘ fstL) z :=
    hcompOn.contDiffAt (hUopen.mem_nhds hzU)
  have hsecAt : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => z.2 - g z.1) z := by
    have h := hsecOn.contDiffAt (hUopen.mem_nhds hzU)
    have heq : (Prod.snd - (fun z : ℝ × ℝ => g z.1)) =
        (fun z : ℝ × ℝ => z.2 - g z.1) := rfl
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => congrFun heq x)
  have hgAt : ContDiffAt ℝ 2 g z.1 := hg.contDiffAt (hs.mem_nhds hz)
  have hcompWithin := ContinuousLinearMap.iteratedFDerivWithin_comp_right
    (g := fstL) hg hs.uniqueDiffOn hUuniq hz (i := 2) le_rfl
  have hcompFull : iteratedFDerivWithin ℝ 2 (g ∘ fstL) (fstL ⁻¹' s) z =
      iteratedFDeriv ℝ 2 (g ∘ fstL) z := by
    exact iteratedFDerivWithin_eq_iteratedFDeriv
      (by simpa [U] using hUuniq) hcompAt hzU
  have hgFull := iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn hgAt hz
  have hcompWithin' : iteratedFDerivWithin ℝ 2 (g ∘ fstL) (fstL ⁻¹' s) z =
      (iteratedFDerivWithin ℝ 2 g s z.1).compContinuousLinearMap (fun _ => fstL) := by
    simpa [fstL] using hcompWithin
  rw [hgFull] at hcompWithin'
  rw [hcompFull] at hcompWithin'
  have hsec2 : iteratedFDeriv ℝ 2 (fun z : ℝ × ℝ => z.2 - g z.1) z =
      iteratedFDeriv ℝ 2 (Prod.snd : ℝ × ℝ → ℝ) z -
        iteratedFDeriv ℝ 2 (g ∘ fstL) z :=
    iteratedFDeriv_sub_apply contDiffAt_snd hcompAt
  have hds2 : iteratedFDeriv ℝ 2 (Prod.snd : ℝ × ℝ → ℝ) z = 0 := by
    have hds : fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) = fun _ =>
        (ContinuousLinearMap.snd ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ) := by
      funext x
      exact fderiv_snd
    ext m
    rw [iteratedFDeriv_two_apply, hds]
    simp
  have hfstAt : ContDiffAt ℝ 2 (Prod.fst : ℝ × ℝ → ℝ) z := contDiffAt_fst
  have hpair : (costaBoundaryProjectionFlattening g) =
      fun z => (Prod.fst z, (fun z : ℝ × ℝ => z.2 - g z.1) z) := rfl
  rw [hpair, iteratedFDeriv_prodMk hfstAt hsecAt (i := 2) le_rfl]
  have hfst2 : iteratedFDeriv ℝ 2 (Prod.fst : ℝ × ℝ → ℝ) z = 0 := by
    have hdf : fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) = fun _ =>
        (ContinuousLinearMap.fst ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ) := by
      funext x
      exact fderiv_fst
    ext m
    rw [iteratedFDeriv_two_apply, hdf]
    simp
  rw [hfst2, hsec2, hds2]
  rw [hcompWithin']
  simp [fstL]

/-- The full two-dimensional shear Hessian inherits the graph's Holder
constant on the product of the central tangent interval with the normal axis.
The estimate follows from the exact Hessian formula and the norm-one first
coordinate projection. -/
theorem costaBoundaryProjectionFlattening_iteratedFDeriv_two_holderOn
    {s : Set ℝ} (hs : IsOpen s) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ 2 g s)
    (hball : closedBall 0 (1 / 32 : ℝ) ⊆ s)
    (C α : NNReal)
    (hscalar : HolderOnWith C α (fun x : ℝ => iteratedDeriv 2 g x)
      (closedBall 0 (1 / 32 : ℝ))) :
    HolderOnWith C α
      (fun z : ℝ × ℝ => iteratedFDeriv ℝ 2 (costaBoundaryProjectionFlattening g) z)
      (closedBall 0 (1 / 32 : ℝ) ×ˢ (Set.univ : Set ℝ)) := by
  intro z hz w hw
  have hz1 : z.1 ∈ closedBall 0 (1 / 32 : ℝ) := hz.1
  have hw1 : w.1 ∈ closedBall 0 (1 / 32 : ℝ) := hw.1
  have hformulaZ := costaBoundaryProjectionFlattening_iteratedFDeriv_two_formula
    hs g hg z (hball hz1)
  have hformulaW := costaBoundaryProjectionFlattening_iteratedFDeriv_two_formula
    hs g hg w (hball hw1)
  let fstL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let HZ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × ℝ) (ℝ × ℝ) :=
    iteratedFDeriv ℝ 2 (costaBoundaryProjectionFlattening g) z
  let HW : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × ℝ) (ℝ × ℝ) :=
    iteratedFDeriv ℝ 2 (costaBoundaryProjectionFlattening g) w
  let AZ := (iteratedFDeriv ℝ 2 g z.1).compContinuousLinearMap (fun _ => fstL)
  let AW := (iteratedFDeriv ℝ 2 g w.1).compContinuousLinearMap (fun _ => fstL)
  have hAZW : AZ - AW =
      ((iteratedFDeriv ℝ 2 g z.1 - iteratedFDeriv ℝ 2 g w.1).compContinuousLinearMap
        (fun _ => fstL)) := by
    ext m
    simp [AZ, AW, sub_eq_add_neg]
  have hcompNorm : ‖AZ - AW‖ ≤
      ‖iteratedFDeriv ℝ 2 g z.1 - iteratedFDeriv ℝ 2 g w.1‖ := by
    rw [hAZW]
    calc
      _ ≤ ‖iteratedFDeriv ℝ 2 g z.1 - iteratedFDeriv ℝ 2 g w.1‖ *
          ∏ i : Fin 2, ‖fstL‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ 2 g z.1 - iteratedFDeriv ℝ 2 g w.1‖ := by
        simp [fstL]
  have hpairDiff :
      ((0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ), -AZ) -
        ((0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ), -AW) =
      ((0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ), -(AZ - AW)) := by
    ext <;> simp [sub_eq_add_neg] <;> abel
  have hprodDiff : (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ).prod
      (-AZ) - (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ).prod (-AW) =
      (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ).prod (-(AZ - AW)) :=
    congrArg (fun p : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ ×
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ => p.1.prod p.2) hpairDiff
  have hnormMap : dist HZ HW ≤
      dist (iteratedDeriv 2 g z.1) (iteratedDeriv 2 g w.1) := by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖iteratedFDeriv ℝ 2 (costaBoundaryProjectionFlattening g) z -
      iteratedFDeriv ℝ 2 (costaBoundaryProjectionFlattening g) w‖ ≤ _
    rw [hformulaZ, hformulaW, hprodDiff, ContinuousMultilinearMap.opNorm_prod]
    simp only [norm_zero, max_eq_right (norm_nonneg _), norm_neg]
    calc
      ‖AZ - AW‖ ≤
          ‖iteratedFDeriv ℝ 2 g z.1 - iteratedFDeriv ℝ 2 g w.1‖ := hcompNorm
      _ = ‖iteratedDeriv 2 g z.1 - iteratedDeriv 2 g w.1‖ := by
        have hzEq : iteratedFDeriv ℝ 2 g z.1 =
            (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 2) ℝ)
              (iteratedDeriv 2 g z.1) := by
          rw [iteratedFDeriv_eq_equiv_comp, Function.comp_apply]
        have hwEq : iteratedFDeriv ℝ 2 g w.1 =
            (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 2) ℝ)
              (iteratedDeriv 2 g w.1) := by
          rw [iteratedFDeriv_eq_equiv_comp, Function.comp_apply]
        rw [hzEq, hwEq, ← map_sub,
          (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 2) ℝ).norm_map]
  calc
    edist HZ HW = ENNReal.ofReal (dist HZ HW) := edist_dist _ _
    _ ≤ ENNReal.ofReal (dist (iteratedDeriv 2 g z.1) (iteratedDeriv 2 g w.1)) :=
      ENNReal.ofReal_le_ofReal hnormMap
    _ = edist (iteratedDeriv 2 g z.1) (iteratedDeriv 2 g w.1) :=
      (edist_dist _ _).symm
    _ ≤ (C : ENNReal) * edist z.1 w.1 ^ (α : ℝ) := by
      exact hscalar.edist_le hz1 hw1
    _ ≤ (C : ENNReal) * edist z w ^ (α : ℝ) := by
      gcongr
      rw [Prod.edist_eq]
      exact le_max_left _ _

/-- The shear Hessian norm is bounded by the graph Hessian norm. -/
theorem costaBoundaryProjectionFlattening_iteratedFDeriv_two_norm_le
    {s : Set ℝ} (hs : IsOpen s) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ 2 g s) (z : ℝ × ℝ) (hz : z.1 ∈ s) :
    ‖iteratedFDeriv ℝ 2 (costaBoundaryProjectionFlattening g) z‖ ≤
      ‖iteratedFDeriv ℝ 2 g z.1‖ := by
  have hformula := costaBoundaryProjectionFlattening_iteratedFDeriv_two_formula hs g hg z hz
  let fstL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let A := (iteratedFDeriv ℝ 2 g z.1).compContinuousLinearMap (fun _ => fstL)
  rw [hformula, ContinuousMultilinearMap.opNorm_prod]
  simp only [norm_zero, max_eq_right (norm_nonneg _), norm_neg]
  calc
    ‖A‖ ≤ ‖iteratedFDeriv ℝ 2 g z.1‖ * ∏ i : Fin 2, ‖fstL‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ 2 g z.1‖ := by simp [fstL]

/-- The first derivative of the shear has the explicit triangular matrix
`(v₁, v₂ - g'(x) v₁)`. -/
theorem costaBoundaryProjectionFlattening_fderiv_formula
    (g : ℝ → ℝ) (z : ℝ × ℝ) (hg : DifferentiableAt ℝ g z.1) :
    fderiv ℝ (costaBoundaryProjectionFlattening g) z =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ) -
          (fderiv ℝ g z.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
  have hcomp : DifferentiableAt ℝ (fun w : ℝ × ℝ => g w.1) z :=
    hg.comp z differentiableAt_fst
  have hcompFormula :
    fderiv ℝ (fun w : ℝ × ℝ => g w.1) z =
        (fderiv ℝ g z.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    change fderiv ℝ (g ∘ Prod.fst) z = _
    simpa only [fderiv_fst] using fderiv_comp z hg differentiableAt_fst
  have hsndSub : DifferentiableAt ℝ
      (fun w : ℝ × ℝ => w.2 - g w.1) z := differentiableAt_snd.sub hcomp
  have hsecondFormula :
      fderiv ℝ (fun w : ℝ × ℝ => w.2 - g w.1) z =
        (ContinuousLinearMap.snd ℝ ℝ ℝ) -
          (fderiv ℝ g z.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    change fderiv ℝ (Prod.snd - (fun w : ℝ × ℝ => g w.1)) z = _
    rw [fderiv_sub differentiableAt_snd hcomp, fderiv_snd, hcompFormula]
  change fderiv ℝ (fun w : ℝ × ℝ => (w.1, w.2 - g w.1)) z = _
  rw [DifferentiableAt.fderiv_prodMk differentiableAt_fst hsndSub,
    fderiv_fst, hsecondFormula]

/-- The flattening differential sends either orientation and every scaling of
the graph conormal `(-g', 1)` to the corresponding scaling of
`(-g', 1 + (g')²)`. -/
theorem costaBoundaryProjectionFlattening_graphConormal_image
    (g : ℝ → ℝ) (z : ℝ × ℝ) (hg : DifferentiableAt ℝ g z.1) (c : ℝ) :
    fderiv ℝ (costaBoundaryProjectionFlattening g) z
        (c • (-deriv g z.1, 1)) =
      c • (-deriv g z.1, 1 + (deriv g z.1) ^ 2) := by
  rw [costaBoundaryProjectionFlattening_fderiv_formula g z hg]
  ext <;> simp [ContinuousLinearMap.comp_apply] <;> ring

/-- In Euclidean coordinate squares, the transformed graph conormal makes
angle at most `arccos (2 / sqrt 5)` with the flattened normal direction. The
estimate is invariant under orientation and nonzero normalization, so it also
applies to either unit conormal. -/
theorem costaFlattenedGraphConormal_uniform_obliqueness (a c : ℝ) :
    (4 / 5 : ℝ) * ((c • (-a, 1 + a ^ 2)).1 ^ 2 +
        (c • (-a, 1 + a ^ 2)).2 ^ 2) ≤
      (c • (-a, 1 + a ^ 2)).2 ^ 2 := by
  simp [Prod.smul_mk, smul_eq_mul]
  nlinarith [sq_nonneg (c * (1 - a ^ 2))]

/-- The previous angle bound applies to the differential of the actual shear
whenever the graph function is differentiable at the source point. -/
theorem costaBoundaryProjectionFlattening_graphConormal_uniform_obliqueness
    (g : ℝ → ℝ) (z : ℝ × ℝ) (hg : DifferentiableAt ℝ g z.1) (c : ℝ) :
    let β := fderiv ℝ (costaBoundaryProjectionFlattening g) z
      (c • (-deriv g z.1, 1))
    (4 / 5 : ℝ) * (β.1 ^ 2 + β.2 ^ 2) ≤ β.2 ^ 2 := by
  change (4 / 5 : ℝ) *
      ((fderiv ℝ (costaBoundaryProjectionFlattening g) z
        (c • (-deriv g z.1, 1))).1 ^ 2 +
        (fderiv ℝ (costaBoundaryProjectionFlattening g) z
          (c • (-deriv g z.1, 1))).2 ^ 2) ≤
      (fderiv ℝ (costaBoundaryProjectionFlattening g) z
        (c • (-deriv g z.1, 1))).2 ^ 2
  rw [costaBoundaryProjectionFlattening_graphConormal_image g z hg c]
  exact costaFlattenedGraphConormal_uniform_obliqueness (deriv g z.1) c


/-- At every point in the smaller central strip, the actual shear map is
pointwise `C^{2,alpha}`. The proof uses the graph's actual Holder Hessian and
the smooth linear projections; it does not require a globally smooth
extension of the chart graph. The conclusion is pointwise and carries no
uniform Holder constant for the two-dimensional Hessian. -/
theorem CostaBoundaryProjectionFlatteningChart.flattening_pointwise_holder
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (M : NNReal) (hthird : ∀ t : ℝ, ‖iteratedDeriv 3 γ t‖ ≤ (M : ℝ))
    (t₀ : ℝ) (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (α : NNReal) (hα : α ≤ 1) (z : ℝ × ℝ)
    (hz : z.1 ∈ closedBall 0 (1 / 64 : ℝ)) :
    ContDiffPointwiseHolderAt 2
      ⟨(α : ℝ), ⟨NNReal.coe_nonneg α, by exact_mod_cast hα⟩⟩
      (costaBoundaryProjectionFlattening c.graphFunction) z := by
  let αI : I := ⟨(α : ℝ), ⟨NNReal.coe_nonneg α, by exact_mod_cast hα⟩⟩
  have hzNorm : ‖z.1‖ ≤ (1 / 64 : ℝ) := by
    simpa [mem_closedBall, dist_eq_norm] using hz
  have hcentralNhd : closedBall 0 (1 / 32 : ℝ) ∈ 𝓝 z.1 := by
    apply Filter.mem_of_superset
      (Metric.ball_mem_nhds z.1 (by norm_num : (0 : ℝ) < 1 / 64))
    intro x hx
    have hxNorm : ‖x - z.1‖ < (1 / 64 : ℝ) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hxBound : ‖x‖ ≤ (1 / 32 : ℝ) := by
      calc
        ‖x‖ = ‖(x - z.1) + z.1‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - z.1‖ + ‖z.1‖ := norm_add_le _ _
        _ ≤ (1 / 64 : ℝ) + (1 / 64 : ℝ) :=
          add_le_add (le_of_lt hxNorm) hzNorm
        _ = 1 / 32 := by norm_num
    simpa [mem_closedBall, dist_eq_norm] using hxBound
  have hgraphOn : ContDiffOn ℝ 2 c.graphFunction (closedBall 0 (1 / 32 : ℝ)) :=
    (c.graph_smooth.of_le (by norm_num)).mono c.target_uniform_radius
  have hgraphHolder := c.graph_second_deriv_holderOn γ hγ hsecond M hthird
    t₀ hspeed α hα
  have hgraphHolderF : HolderOnWith (32 * M + 4608) ⟨αI, αI.2.1⟩
      (iteratedFDeriv ℝ 2 c.graphFunction) (closedBall 0 (1 / 32 : ℝ)) := by
    intro x hx y hy
    simp only [iteratedFDeriv_eq_equiv_comp, Function.comp_apply]
    rw [(ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 2) ℝ).edist_map]
    exact hgraphHolder x hx y hy
  have hgraph : ContDiffPointwiseHolderAt 2 αI c.graphFunction z.1 :=
    ContDiffPointwiseHolderAt.of_contDiffOn_holderOnWith hgraphOn
      hcentralNhd hgraphHolderF
  have hfirst : ContDiffPointwiseHolderAt 2 αI
      (Prod.fst : ℝ × ℝ → ℝ) z := ContDiffPointwiseHolderAt.fst
  have hgraphComp : ContDiffPointwiseHolderAt 2 αI
      (fun x : ℝ × ℝ ↦ c.graphFunction x.1) z := by
    exact hgraph.comp z hfirst (by norm_num)
  have hpair : ContDiffPointwiseHolderAt 2 αI
      (fun x : ℝ × ℝ ↦ (x.2, c.graphFunction x.1)) z :=
    ContDiffPointwiseHolderAt.snd.prodMk hgraphComp
  let subtract : ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ) - (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hsubtract : ContDiffPointwiseHolderAt 2 αI subtract
      (z.2, c.graphFunction z.1) :=
    subtract.contDiffPointwiseHolderAt
  have hnormal : ContDiffPointwiseHolderAt 2 αI
      (fun x : ℝ × ℝ ↦ x.2 - c.graphFunction x.1) z := by
    simpa [subtract, Function.comp_def] using hsubtract.comp z hpair (by norm_num)
  have hresult : ContDiffPointwiseHolderAt 2 αI
      (fun x : ℝ × ℝ ↦ (x.1, x.2 - c.graphFunction x.1)) z :=
    hfirst.prodMk hnormal
  change ContDiffPointwiseHolderAt 2 αI
    (fun x : ℝ × ℝ ↦ (x.1, x.2 - c.graphFunction x.1)) z
  exact hresult

/-- Every C-infinity plane curve with speed at least `1/2` and second derivative
at most `2` has a smooth tangent-normal shear chart of fixed width. Its
parameter chart is the normalized actual tangent projection; the graph is the
normal coordinate of the actual curve composed with the actual inverse chart. -/
theorem costa_uniform_tangent_projection_flattening_chart
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (t₀ : ℝ) (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖) :
    Nonempty (CostaBoundaryProjectionFlatteningChart γ t₀) := by
  obtain ⟨e, hsource, hformula, hcenter, htarget, heSmooth, heInvSmooth⟩ :=
    costa_uniform_tangent_projection_chart γ hγ hsecond t₀ hspeed
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n : ℂ := Complex.I * u
  let q : ℝ → ℝ := fun t ↦ innerSL ℝ n (γ t)
  have hvpos : 0 < v := by dsimp [v]; linarith
  have hvne : v ≠ 0 := ne_of_gt hvpos
  have hu : ‖u‖ = 1 := by
    change ‖(v⁻¹ : ℝ) • deriv γ t₀‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos)]
    dsimp [v]
    field_simp [hvne]
  have hn : ‖n‖ = 1 := by
    dsimp [n]
    rw [norm_mul, Complex.norm_I, hu]
    norm_num
  have horth : inner ℝ u n = 0 := by
    change inner ℝ u (Complex.I * u) = 0
    rw [real_inner_comm]
    exact costaBoundary_inner_I_mul_self_zero u
  have hq : ContDiff ℝ ∞ q := by
    dsimp [q]
    exact (innerSL ℝ n).contDiff.comp hγ
  have hnormal : ContDiff ℝ ∞ (costaBoundaryNormalProjection γ t₀) := by
    change ContDiff ℝ ∞ (fun t : ℝ ↦ v⁻¹ *
      (innerSL ℝ n (γ t) - innerSL ℝ n (γ t₀)))
    simpa only [q] using contDiff_const.mul (hq.sub contDiff_const)
  let g : ℝ → ℝ := costaBoundaryNormalProjection γ t₀ ∘ e.symm
  have hgSmooth : ContDiffOn ℝ ∞ g e.target := by
    dsimp [g]
    exact hnormal.comp_contDiffOn heInvSmooth
  have hformula' : (e : ℝ → ℝ) = costaBoundaryTangentProjection γ t₀ := by
    simpa only [costaBoundaryTangentProjection, innerSL_apply_apply] using hformula
  have hunit : ‖(‖deriv γ t₀‖)⁻¹ • deriv γ t₀‖ = 1 := by
    simpa [u, v] using hu
  have hnormalUnit :
      ‖Complex.I * ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀)‖ = 1 := by
    simpa [n, u, v] using hn
  have horth' :
      inner ℝ ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀)
        (Complex.I * ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀)) = 0 := by
    simpa [n, u, v] using horth
  let U : Set (ℝ × ℝ) := e.target ×ˢ univ
  have hUopen : IsOpen U := e.open_target.prod isOpen_univ
  have hnormalComp : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ g z.1) U := by
    change ContDiffOn ℝ ∞ (g ∘ Prod.fst) U
    exact hgSmooth.comp contDiffOn_fst (by
      intro z hz
      exact (Set.mem_prod.mp hz).1)
  have hsecondMinus : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ z.2 - g z.1) U :=
    contDiffOn_snd.sub hnormalComp
  have hflattenSmooth :
      ContDiffOn ℝ ∞ (costaBoundaryProjectionFlattening g) U := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ (z.1, z.2 - g z.1)) U
    exact contDiffOn_fst.prodMk hsecondMinus
  have hsecondPlus : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ z.2 + g z.1) U := by
    simpa only [Function.comp_def] using contDiffOn_snd.add hnormalComp
  have hunflattenSmooth :
      ContDiffOn ℝ ∞ (costaBoundaryProjectionUnflattening g) U := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ (z.1, z.2 + g z.1)) U
    exact contDiffOn_fst.prodMk hsecondPlus
  have hflattenMaps : MapsTo (costaBoundaryProjectionFlattening g) U U := by
    intro z hz
    rcases Set.mem_prod.mp hz with ⟨hz₁, _⟩
    exact Set.mem_prod.mpr ⟨by simpa [costaBoundaryProjectionFlattening] using hz₁,
      Set.mem_univ _⟩
  have hunflattenMaps : MapsTo (costaBoundaryProjectionUnflattening g) U U := by
    intro z hz
    rcases Set.mem_prod.mp hz with ⟨hz₁, _⟩
    exact Set.mem_prod.mpr ⟨by simpa [costaBoundaryProjectionUnflattening] using hz₁,
      Set.mem_univ _⟩
  have hleft : ∀ z ∈ U,
      costaBoundaryProjectionUnflattening g (costaBoundaryProjectionFlattening g z) = z := by
    intro z _
    rcases z with ⟨x, y⟩
    ext <;> simp [costaBoundaryProjectionFlattening,
      costaBoundaryProjectionUnflattening]
  have hright : ∀ z ∈ U,
      costaBoundaryProjectionFlattening g (costaBoundaryProjectionUnflattening g z) = z := by
    intro z _
    rcases z with ⟨x, y⟩
    ext <;> simp [costaBoundaryProjectionFlattening,
      costaBoundaryProjectionUnflattening]
  have hgraphAt (t : ℝ) (ht : t ∈ e.source) :
      g (e t) = costaBoundaryNormalProjection γ t₀ t := by
    dsimp [g]
    rw [e.left_inv ht]
  have hboundary : ∀ t, t ∈ e.source →
      costaBoundaryProjectionFlattening g
        (e t, costaBoundaryNormalProjection γ t₀ t) = (e t, 0) := by
    intro t ht
    simp only [costaBoundaryProjectionFlattening]
    rw [hgraphAt t ht]
    simp
  exact ⟨⟨e, g, hsource, hformula', hcenter, htarget, heSmooth,
    heInvSmooth, hunit, hnormalUnit, horth', rfl, hgSmooth,
    hflattenSmooth, hunflattenSmooth, hflattenMaps, hunflattenMaps,
    hleft, hright, hboundary, hUopen⟩⟩

/-- The preceding local shears apply uniformly to every point of the genuine
Costa article-coordinate hole boundary. The radius, level equation, speed and
curvature bounds all come from the same actual radial-root parametrization. -/
theorem saddleRescaledSphereLevel_global_article_boundary_uniform_flattening_charts :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
          (∀ t : ℝ,
            saddleRescaledBoundaryArticleCoordinate ε radius y
              (t + 2 * Real.pi) = saddleRescaledBoundaryArticleCoordinate ε radius y t) ∧
          (∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                saddleGraphHeight (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
              (1 / 2 : ℝ) ≤
                ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ∧
              ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2) ∧
          ∀ t₀ : ℝ,
            Nonempty (CostaBoundaryProjectionFlatteningChart
              (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀) := by
  obtain ⟨ε₀, hε₀, huniform⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_uniform_C2_chart_bounds
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  obtain ⟨radius, hradius, hperiod, hcurve, hcurvePeriod, hspec⟩ :=
    huniform ε hε hεsmall y hy
  refine ⟨radius, hradius, hperiod, hcurve, hcurvePeriod, hspec, ?_⟩
  intro t₀
  have hspeed : (1 / 2 : ℝ) ≤
      ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀‖ :=
    (hspec t₀).2.2.2.1
  have hsecond : ∀ t : ℝ,
      ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2 :=
    fun t ↦ (hspec t).2.2.2.2
  exact costa_uniform_tangent_projection_flattening_chart
    (saddleRescaledBoundaryArticleCoordinate ε radius y) hcurve
    hsecond t₀ hspeed


/-- The actual article-coordinate Costa boundary has uniform local
`C^{2,alpha}` control after tangent-normal flattening, for every exponent
`0 ≤ alpha ≤ 1`. The uniform third-derivative bound comes from the actual
radial root; the graph estimate is proved by differentiating the projection
identity and does not assume a Holder bound for the flattened graph. -/
theorem saddleRescaledSphereLevel_global_article_boundary_uniform_flattening_second_deriv_holder
    (α : NNReal) (hα : α ≤ 1) :
    ∃ C : NNReal, 0 < C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
          (∀ t : ℝ,
            saddleRescaledBoundaryArticleCoordinate ε radius y
              (t + 2 * Real.pi) = saddleRescaledBoundaryArticleCoordinate ε radius y t) ∧
          (∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                saddleGraphHeight (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
              (1 / 2 : ℝ) ≤
                ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ∧
              ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2 ∧
              ‖iteratedDeriv 3 (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤ (C : ℝ)) ∧
          HolderWith (2 * C) α
            (fun t : ℝ => iteratedDeriv 2
              (saddleRescaledBoundaryArticleCoordinate ε radius y) t) ∧
          ∀ t₀ : ℝ,
            ∃ c : CostaBoundaryProjectionFlatteningChart
                (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀,
              HolderOnWith (32 * C + 4608) α
                (fun x : ℝ => iteratedDeriv 2 c.graphFunction x)
                (closedBall 0 (1 / 32 : ℝ)) := by
  obtain ⟨C, hC, ε₀, hε₀, huniform⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_second_derivative_holder α hα
  refine ⟨C, hC, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  obtain ⟨radius, hradius, hperiod, hcurve, hcurvePeriod, hspec, hglobalHolder⟩ :=
    huniform ε hε hεsmall y hy
  refine ⟨radius, hradius, hperiod, hcurve, hcurvePeriod, hspec, hglobalHolder, ?_⟩
  intro t₀
  have hspeed : (1 / 2 : ℝ) ≤
      ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀‖ :=
    (hspec t₀).2.2.2.1
  have hsecond : ∀ t : ℝ,
      ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2 :=
    fun t ↦ (hspec t).2.2.2.2.1
  have hthird : ∀ t : ℝ,
      ‖iteratedDeriv 3 (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤ (C : ℝ) :=
    fun t ↦ (hspec t).2.2.2.2.2
  obtain ⟨c⟩ := costa_uniform_tangent_projection_flattening_chart
    (saddleRescaledBoundaryArticleCoordinate ε radius y) hcurve hsecond t₀ hspeed
  exact ⟨c, c.graph_second_deriv_holderOn
    (saddleRescaledBoundaryArticleCoordinate ε radius y) hcurve hsecond C hthird
    t₀ hspeed α hα⟩

/-- On the genuine Costa article boundary, each actual tangent-normal shear
map has a uniform Holder bound for its Hessian, with constant `32*C + 4608`,
and Hessian norm at most `32` on the fixed central tangent interval times the
full normal axis. It is also pointwise `C^{2,alpha}` on a smaller central
strip. The radius, boundary equation, speed, curvature, and third-derivative
bounds are all those of the same actual radial-root parameter. -/
theorem saddleRescaledSphereLevel_global_article_boundary_uniform_flattening_hessian_holder
    (α : NNReal) (hα : α ≤ 1) :
    ∃ C : NNReal, 0 < C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
          (∀ t : ℝ,
            saddleRescaledBoundaryArticleCoordinate ε radius y
              (t + 2 * Real.pi) = saddleRescaledBoundaryArticleCoordinate ε radius y t) ∧
          (∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                saddleGraphHeight (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
              (1 / 2 : ℝ) ≤
                ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ∧
              ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2 ∧
              ‖iteratedDeriv 3 (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤ (C : ℝ)) ∧
          ∀ t₀ : ℝ,
            ∃ c : CostaBoundaryProjectionFlatteningChart
                (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀,
              HolderOnWith (32 * C + 4608) α
                (fun x : ℝ => iteratedDeriv 2 c.graphFunction x)
                (closedBall 0 (1 / 32 : ℝ)) ∧
              HolderOnWith (32 * C + 4608) α
                (fun z : ℝ × ℝ => iteratedFDeriv ℝ 2
                  (costaBoundaryProjectionFlattening c.graphFunction) z)
                (closedBall 0 (1 / 32 : ℝ) ×ˢ (Set.univ : Set ℝ)) ∧
              (∀ z : ℝ × ℝ, z.1 ∈ closedBall 0 (1 / 32 : ℝ) →
                ‖iteratedFDeriv ℝ 2
                  (costaBoundaryProjectionFlattening c.graphFunction) z‖ ≤ 32) ∧
              ∀ z : ℝ × ℝ, z.1 ∈ closedBall 0 (1 / 64 : ℝ) →
                ContDiffPointwiseHolderAt 2
                  ⟨(α : ℝ), ⟨NNReal.coe_nonneg α, by exact_mod_cast hα⟩⟩
                  (costaBoundaryProjectionFlattening c.graphFunction) z := by
  obtain ⟨C, hC, ε₀, hε₀, huniform⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_uniform_flattening_second_deriv_holder
      α hα
  refine ⟨C, hC, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  obtain ⟨radius, hradius, hperiod, hcurve, hcurvePeriod, hspec, hcurveHolder, hcharts⟩ :=
    huniform ε hε hεsmall y hy
  refine ⟨radius, hradius, hperiod, hcurve, hcurvePeriod, hspec, ?_⟩
  intro t₀
  obtain ⟨c, hgraphHolder⟩ := hcharts t₀
  have hspeed : (1 / 2 : ℝ) ≤ ‖deriv
      (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀‖ :=
    (hspec t₀).2.2.2.1
  have hsecond : ∀ t : ℝ, ‖deriv
      (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2 :=
    fun t ↦ (hspec t).2.2.2.2.1
  have hthird : ∀ t : ℝ, ‖iteratedDeriv 3
      (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤ (C : ℝ) :=
    fun t ↦ (hspec t).2.2.2.2.2
  have hmapHolder := costaBoundaryProjectionFlattening_iteratedFDeriv_two_holderOn
    (s := c.parameterChart.target) c.parameterChart.open_target c.graphFunction
    (c.graph_smooth.of_le (by norm_num)) c.target_uniform_radius
    (32 * C + 4608) α hgraphHolder
  have hmapHessianNorm : ∀ z : ℝ × ℝ, z.1 ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖iteratedFDeriv ℝ 2
        (costaBoundaryProjectionFlattening c.graphFunction) z‖ ≤ 32 := by
    intro z hz
    have hgraphNorm := c.graph_iteratedDeriv_two_norm_le_32
      (saddleRescaledBoundaryArticleCoordinate ε radius y) hcurve hsecond
      t₀ hspeed z.1 hz
    calc
      ‖iteratedFDeriv ℝ 2 (costaBoundaryProjectionFlattening c.graphFunction) z‖ ≤
          ‖iteratedFDeriv ℝ 2 c.graphFunction z.1‖ :=
        costaBoundaryProjectionFlattening_iteratedFDeriv_two_norm_le
          c.parameterChart.open_target c.graphFunction
          (c.graph_smooth.of_le (by norm_num)) z (c.target_uniform_radius hz)
      _ = ‖iteratedDeriv 2 c.graphFunction z.1‖ :=
        norm_iteratedFDeriv_eq_norm_iteratedDeriv
      _ ≤ 32 := hgraphNorm
  refine ⟨c, hgraphHolder, hmapHolder, hmapHessianNorm, ?_⟩
  intro z hz
  exact c.flattening_pointwise_holder
    (saddleRescaledBoundaryArticleCoordinate ε radius y) hcurve hsecond C hthird
    t₀ hspeed α hα z hz


/-- The exact coefficients of the pulled-back Euclidean Laplacian have uniform
Holder bounds on the same fixed square for every actual rescaled Costa
boundary chart. The bounds are `32` for the mixed coefficient, `64` for the
normal principal coefficient, and `32*C+4608` for the drift. The principal
symbol also has ellipticity constants `1/3` and `3`. The article's radial-root
equation, parameter regularity, speed, curvature, and third-derivative bounds
remain attached to the chart family. -/
theorem saddleRescaledSphereLevel_global_article_boundary_flattened_laplacian_coefficients_holder
    (α : NNReal) (hα : α ≤ 1) :
    ∃ C : NNReal, 0 < C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
          (∀ t : ℝ,
            saddleRescaledBoundaryArticleCoordinate ε radius y
              (t + 2 * Real.pi) = saddleRescaledBoundaryArticleCoordinate ε radius y t) ∧
          (∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                saddleGraphHeight (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
              (1 / 2 : ℝ) ≤
                ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ∧
              ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2 ∧
              ‖iteratedDeriv 3 (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤ (C : ℝ)) ∧
          ∀ t₀ : ℝ,
            ∃ c : CostaBoundaryProjectionFlatteningChart
                (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀,
              HolderOnWith 32 α (costaFlattenedLaplacianA12 c.graphFunction)
                (closedBall 0 (1 / 32 : ℝ) ×ˢ closedBall 0 (1 / 32 : ℝ)) ∧
              HolderOnWith 64 α (costaFlattenedLaplacianA22 c.graphFunction)
                (closedBall 0 (1 / 32 : ℝ) ×ˢ closedBall 0 (1 / 32 : ℝ)) ∧
              HolderOnWith (32 * C + 4608) α
                (costaFlattenedLaplacianB2 c.graphFunction)
                (closedBall 0 (1 / 32 : ℝ) ×ˢ closedBall 0 (1 / 32 : ℝ)) ∧
              (∀ z ∈ closedBall 0 (1 / 32 : ℝ) ×ˢ closedBall 0 (1 / 32 : ℝ),
                ∀ ξ : ℝ × ℝ,
                  (1 / 3 : ℝ) * (ξ.1 ^ 2 + ξ.2 ^ 2) ≤
                      costaFlattenedLaplacianPrincipalForm c.graphFunction z ξ ∧
                    costaFlattenedLaplacianPrincipalForm c.graphFunction z ξ ≤
                      3 * (ξ.1 ^ 2 + ξ.2 ^ 2)) ∧
              ∀ z ∈ closedBall 0 (1 / 32 : ℝ) ×ˢ closedBall 0 (1 / 32 : ℝ),
                ∀ q : ℝ,
                  let β := fderiv ℝ (costaBoundaryProjectionFlattening c.graphFunction) z
                    (q • (-deriv c.graphFunction z.1, 1))
                  (4 / 5 : ℝ) * (β.1 ^ 2 + β.2 ^ 2) ≤ β.2 ^ 2 := by
  obtain ⟨C, hC, ε₀, hε₀, huniform⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_uniform_flattening_hessian_holder
      α hα
  refine ⟨C, hC, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  obtain ⟨radius, hradius, hperiod, hcurve, hcurvePeriod, hspec, hcharts⟩ :=
    huniform ε hε hεsmall y hy
  refine ⟨radius, hradius, hperiod, hcurve, hcurvePeriod, hspec, ?_⟩
  intro t₀
  obtain ⟨c, hgraphHolder, _hmapHolder, _hmapHessianNorm, _hpointwise⟩ :=
    hcharts t₀
  have hspeed : (1 / 2 : ℝ) ≤ ‖deriv
      (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀‖ :=
    (hspec t₀).2.2.2.1
  have hsecond : ∀ t : ℝ, ‖deriv
      (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2 :=
    fun t ↦ (hspec t).2.2.2.2.1
  have hgraphSecondBound : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖iteratedDeriv 2 c.graphFunction x‖ ≤ 32 :=
    fun x hx ↦ c.graph_iteratedDeriv_two_norm_le_32
      (saddleRescaledBoundaryArticleCoordinate ε radius y) hcurve hsecond
      t₀ hspeed x hx
  have hgraphSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv c.graphFunction x‖ ≤ 1 := by
    intro x hx
    exact c.graph_deriv_norm_le_one
      (saddleRescaledBoundaryArticleCoordinate ε radius y) hcurve hsecond
      t₀ hspeed x hx
  have hgraphDerivHolder := c.graph_deriv_holderOn α hα hgraphSecondBound
  obtain ⟨hA12, hA22, hB2⟩ := costaFlattenedLaplacianCoefficients_holderOn
    c.graphFunction α 32 (32 * C + 4608) hgraphSlope hgraphDerivHolder hgraphHolder
  have hA22' : HolderOnWith 64 α (costaFlattenedLaplacianA22 c.graphFunction)
      (closedBall 0 (1 / 32 : ℝ) ×ˢ closedBall 0 (1 / 32 : ℝ)) := by
    norm_num at hA22
    exact hA22
  have helliptic : ∀ z ∈ closedBall 0 (1 / 32 : ℝ) ×ˢ closedBall 0 (1 / 32 : ℝ),
      ∀ ξ : ℝ × ℝ,
        (1 / 3 : ℝ) * (ξ.1 ^ 2 + ξ.2 ^ 2) ≤
            costaFlattenedLaplacianPrincipalForm c.graphFunction z ξ ∧
          costaFlattenedLaplacianPrincipalForm c.graphFunction z ξ ≤
            3 * (ξ.1 ^ 2 + ξ.2 ^ 2) := by
    intro z hz ξ
    exact costaFlattenedLaplacianPrincipalForm_uniform_elliptic
      c.graphFunction z ξ (hgraphSlope z.1 hz.1)
  have hoblique : ∀ z ∈ closedBall 0 (1 / 32 : ℝ) ×ˢ closedBall 0 (1 / 32 : ℝ),
      ∀ q : ℝ,
        let β := fderiv ℝ (costaBoundaryProjectionFlattening c.graphFunction) z
          (q • (-deriv c.graphFunction z.1, 1))
        (4 / 5 : ℝ) * (β.1 ^ 2 + β.2 ^ 2) ≤ β.2 ^ 2 := by
    intro z hz q
    have hzTarget := c.target_uniform_radius hz.1
    have hgraphAt : ContDiffAt ℝ ∞ c.graphFunction z.1 :=
      c.graph_smooth.contDiffAt (c.parameterChart.open_target.mem_nhds hzTarget)
    have hgraphDiff : DifferentiableAt ℝ c.graphFunction z.1 :=
      hgraphAt.differentiableAt (by simp)
    exact costaBoundaryProjectionFlattening_graphConormal_uniform_obliqueness
      c.graphFunction z hgraphDiff q
  exact ⟨c, hA12, hA22', hB2, helliptic, hoblique⟩

end SteklovLean.Costa


