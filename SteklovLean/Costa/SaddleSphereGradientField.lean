module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import SteklovLean.Costa.OpenGraphNormal
public import SteklovLean.Costa.SaddleRescaledGraphBoundary

@[expose] public section

/-! The article's spherical-gradient vector field on the actual Costa saddle
graph.  These are the genuine graph position and graph unit normal constructed
from the Weierstrass immersion, not a model surface. -/
noncomputable section
namespace SteklovLean.Costa

open Filter
open scoped Topology
open scoped RealInnerProductSpace

/-- The actual Euclidean position of the Costa saddle graph in horizontal
projection coordinates. -/
def saddleGraphEuclideanPosition (q : ℂ) : GraphAmbient :=
  graphAmbientEquiv (q, saddleGraphHeight q)

/-- The upward vertical unit vector in the actual ambient Euclidean space. -/
def saddleGraphVerticalUnit : GraphAmbient := graphAmbientEquiv (0, 1)

/-- The article's vector field `e₃ - (x₃/|x|²)x`, evaluated on the genuine
Costa saddle graph. At the saddle the totalized coefficient is zero, so the
defined value is `e₃`. -/
def saddleGraphSphereGradientField (q : ℂ) : GraphAmbient :=
  saddleGraphVerticalUnit -
    (saddleGraphHeight q / ‖saddleGraphEuclideanPosition q‖ ^ 2) •
      saddleGraphEuclideanPosition q

/-- The normal speed of the article's local field on the actual saddle graph. -/
def saddleGraphSphereTheta (q : ℂ) : ℝ :=
  inner ℝ (graphUnitNormal (fderiv ℝ saddleGraphHeight q))
    (saddleGraphSphereGradientField q)

/-- The boundary displacement prescribed in the article, represented on the
actual saddle graph for a scalar normal datum `u`. -/
def saddleGraphBoundaryVelocity (q : ℂ) (u : ℝ) : GraphAmbient :=
  (u / saddleGraphSphereTheta q) • saddleGraphSphereGradientField q

/-- The vertical component of the graph unit normal is the reciprocal slope
normalizer. -/
lemma inner_saddleGraphUnitNormal_vertical (q : ℂ) :
    inner ℝ (graphUnitNormal (fderiv ℝ saddleGraphHeight q))
      saddleGraphVerticalUnit =
        (Real.sqrt (graphNormalSquare (fderiv ℝ saddleGraphHeight q)))⁻¹ := by
  rw [graphUnitNormal, real_inner_smul_left, graphRawNormal,
    saddleGraphVerticalUnit, inner_graphAmbientEquiv]
  simp

/-- On a graph, the unit normal differs from the vertical unit vector by at
most twice the operator norm of the actual graph derivative. -/
lemma graphUnitNormal_sub_vertical_norm_le (d : ℂ →L[ℝ] ℝ) :
    ‖graphUnitNormal d - graphAmbientEquiv (0, 1)‖ ≤ 2 * ‖d‖ := by
  let s : ℝ := (d 1) ^ 2 + (d Complex.I) ^ 2
  let r : ℝ := Real.sqrt (graphNormalSquare d)
  have h1 : |d 1| ≤ ‖d‖ := by
    calc
      |d 1| = ‖d 1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖d‖ * ‖(1 : ℂ)‖ := d.le_opNorm _
      _ = ‖d‖ := by simp
  have hI : |d Complex.I| ≤ ‖d‖ := by
    calc
      |d Complex.I| = ‖d Complex.I‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖d‖ * ‖Complex.I‖ := d.le_opNorm _
      _ = ‖d‖ := by simp
  have h1sq : (d 1) ^ 2 ≤ ‖d‖ ^ 2 := by
    have hh := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg d)).2 h1
    simpa [sq_abs] using hh
  have hIsq : (d Complex.I) ^ 2 ≤ ‖d‖ ^ 2 := by
    have hh := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg d)).2 hI
    simpa [sq_abs] using hh
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hsBound : s ≤ 2 * ‖d‖ ^ 2 := by
    dsimp [s]
    nlinarith [h1sq, hIsq]
  have hQ : graphNormalSquare d = 1 + s := by
    simp only [graphNormalSquare]
    dsimp [s]
    ring
  have hrPos : 0 < r := by
    dsimp [r]
    exact Real.sqrt_pos.mpr (graphNormalSquare_pos d)
  have hrSq : r ^ 2 = 1 + s := by
    dsimp [r]
    rw [Real.sq_sqrt (graphNormalSquare_pos d).le, hQ]
  have hrLo : 1 ≤ r := by
    have hh := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ graphNormalSquare d by
      rw [hQ]
      linarith)
    simpa [r, Real.sqrt_one] using hh
  have hrHi : r ≤ 1 + s := by
    apply (Real.sqrt_le_iff).2
    constructor
    · linarith [hs]
    · rw [← hrSq, hQ]
      nlinarith [hs]
  have hratio : 1 - r⁻¹ ≤ s := by
    have hlin : r - 1 ≤ s := by linarith
    have hmul : r - 1 ≤ s * r := by
      calc
        r - 1 ≤ s := hlin
        _ ≤ s * r := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hrLo hs
    have heq : 1 - r⁻¹ = (r - 1) / r := by
      field_simp [ne_of_gt hrPos]
    rw [heq]
    exact (div_le_iff₀ hrPos).2 hmul
  have hNE : inner ℝ (graphUnitNormal d) (graphAmbientEquiv (0, 1)) = r⁻¹ := by
    rw [graphUnitNormal, real_inner_smul_left, graphRawNormal,
      inner_graphAmbientEquiv]
    simp [r]
  have hNN : inner ℝ (graphUnitNormal d) (graphUnitNormal d) = 1 :=
    graphUnitNormal_inner_self d
  have hEE : inner ℝ (graphAmbientEquiv (0, 1))
      (graphAmbientEquiv (0, 1)) = 1 := by
    rw [inner_graphAmbientEquiv]
    norm_num
  have hEN : inner ℝ (graphAmbientEquiv (0, 1))
      (graphUnitNormal d) = r⁻¹ := by
    rw [real_inner_comm]
    exact hNE
  have hnormSq : ‖graphUnitNormal d - graphAmbientEquiv (0, 1)‖ ^ 2 =
      2 - 2 * r⁻¹ := by
    calc
      ‖graphUnitNormal d - graphAmbientEquiv (0, 1)‖ ^ 2 =
          inner ℝ (graphUnitNormal d - graphAmbientEquiv (0, 1))
            (graphUnitNormal d - graphAmbientEquiv (0, 1)) :=
        (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ (graphUnitNormal d) (graphUnitNormal d) -
          inner ℝ (graphUnitNormal d) (graphAmbientEquiv (0, 1)) -
          inner ℝ (graphAmbientEquiv (0, 1)) (graphUnitNormal d) +
          inner ℝ (graphAmbientEquiv (0, 1)) (graphAmbientEquiv (0, 1)) := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right]
        ring
      _ = 2 - 2 * r⁻¹ := by rw [hNN, hNE, hEN, hEE]; ring
  have hsqBound : ‖graphUnitNormal d - graphAmbientEquiv (0, 1)‖ ^ 2 ≤
      (2 * ‖d‖) ^ 2 := by
    rw [hnormSq]
    calc
      2 - 2 * r⁻¹ ≤ 2 * s := by nlinarith [hratio]
      _ ≤ 4 * ‖d‖ ^ 2 := by nlinarith [hsBound]
      _ = (2 * ‖d‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (by norm_num) (norm_nonneg _))).1 hsqBound

/-- The actual graph normal becomes vertical at the Costa saddle. -/
lemma saddleGraphSphereTheta_vertical_tendsto_one :
    Tendsto
      (fun q : ℂ ↦ inner ℝ (graphUnitNormal (fderiv ℝ saddleGraphHeight q))
        saddleGraphVerticalUnit) (𝓝 0) (𝓝 1) := by
  have hC1 : ContDiffAt ℝ 1 (fderiv ℝ saddleGraphHeight) 0 :=
    (contDiffAt_saddleGraphHeight 2).fderiv_right (by norm_num)
  have hgrad : Tendsto (fun q : ℂ ↦ fderiv ℝ saddleGraphHeight q)
      (𝓝 0) (𝓝 0) := by
    simpa only [fderiv_saddleGraphHeight_zero] using hC1.continuousAt.tendsto
  have hQcont : ContinuousAt (fun d : ℂ →L[ℝ] ℝ ↦ graphNormalSquare d) 0 := by
    unfold graphNormalSquare
    fun_prop
  have hQ : Tendsto
      (fun q : ℂ ↦ graphNormalSquare (fderiv ℝ saddleGraphHeight q))
      (𝓝 0) (𝓝 1) := by
    have ht := hQcont.tendsto.comp hgrad
    simpa [Function.comp_def, graphNormalSquare, fderiv_saddleGraphHeight_zero] using ht
  have hInvSqrt : ContinuousAt (fun s : ℝ ↦ (Real.sqrt s)⁻¹) 1 := by
    have hs : ContinuousAt Real.sqrt 1 := Real.continuous_sqrt.continuousAt
    exact hs.inv₀ (by norm_num)
  have hU : Tendsto
      (fun q : ℂ ↦ (Real.sqrt (graphNormalSquare (fderiv ℝ saddleGraphHeight q)))⁻¹)
      (𝓝 0) (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one, inv_one] using
      hInvSqrt.tendsto.comp hQ
  simpa only [inner_saddleGraphUnitNormal_vertical] using hU

lemma inner_saddleGraphVerticalUnit_position (q : ℂ) :
    inner ℝ saddleGraphVerticalUnit (saddleGraphEuclideanPosition q) =
      saddleGraphHeight q := by
  rw [saddleGraphVerticalUnit, saddleGraphEuclideanPosition,
    inner_graphAmbientEquiv]
  simp

lemma inner_saddleGraphPosition_self (q : ℂ) :
    inner ℝ (saddleGraphEuclideanPosition q) (saddleGraphEuclideanPosition q) =
      ‖saddleGraphEuclideanPosition q‖ ^ 2 :=
  real_inner_self_eq_norm_sq _

/-- The ambient norm of the actual graph position is the Euclidean graph
radius, with no model-surface replacement. -/
lemma saddleGraphEuclideanPosition_norm_sq (q : ℂ) :
    ‖saddleGraphEuclideanPosition q‖ ^ 2 = ‖q‖ ^ 2 + saddleGraphHeight q ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, saddleGraphEuclideanPosition,
    inner_graphAmbientEquiv]
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- At every positive sphere level of the actual saddle graph, the article's
field is tangent to that exact Euclidean sphere.  Thus the generating vector
field preserves the physical sphere to first order at every actual boundary
point. -/
theorem saddleGraphSphereGradientField_tangent_to_actual_sphere
    (q : ℂ) (ε : ℝ) (hε : 0 < ε)
    (hlevel : ‖saddleGraphEuclideanPosition q‖ = ε) :
    inner ℝ (saddleGraphSphereGradientField q)
      (saddleGraphEuclideanPosition q) = 0 := by
  have hεsq : ε ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hε)
  rw [saddleGraphSphereGradientField, inner_sub_left, real_inner_smul_left,
    inner_saddleGraphVerticalUnit_position, inner_saddleGraphPosition_self,
    hlevel]
  field_simp [hεsq]
  ring

/-- The exact graph-sphere equation itself supplies the physical-radius
hypothesis needed for tangency of the Costa field. -/
theorem saddleGraphSphereGradientField_tangent_of_graphSphere
    (q : ℂ) (ε : ℝ) (hε : 0 < ε)
    (hboundary : ‖q‖ ^ 2 + saddleGraphHeight q ^ 2 = ε ^ 2) :
    inner ℝ (saddleGraphSphereGradientField q)
      (saddleGraphEuclideanPosition q) = 0 := by
  have hlevel : ‖saddleGraphEuclideanPosition q‖ = ε := by
    apply (sq_eq_sq₀ (norm_nonneg _) hε.le).mp
    rw [saddleGraphEuclideanPosition_norm_sq]
    exact hboundary
  exact saddleGraphSphereGradientField_tangent_to_actual_sphere q ε hε hlevel

/-- The article's normalized spherical field has exactly the prescribed
normal component wherever its actual normal speed is nonzero. -/
theorem saddleGraphBoundaryVelocity_normal_component
    (q : ℂ) (u : ℝ) (hθ : saddleGraphSphereTheta q ≠ 0) :
    inner ℝ (graphUnitNormal (fderiv ℝ saddleGraphHeight q))
      (saddleGraphBoundaryVelocity q u) = u := by
  rw [saddleGraphBoundaryVelocity, real_inner_smul_right, saddleGraphSphereTheta]
  have hθ' : inner ℝ (graphUnitNormal (fderiv ℝ saddleGraphHeight q))
      (saddleGraphSphereGradientField q) ≠ 0 := by
    simpa [saddleGraphSphereTheta] using hθ
  field_simp [hθ']

/-- Scaling the spherical-gradient field by the article's normalizing factor
retains tangency to the exact physical sphere. -/
theorem saddleGraphBoundaryVelocity_tangent_to_actual_sphere
    (q : ℂ) (u ε : ℝ) (hε : 0 < ε)
    (hlevel : ‖saddleGraphEuclideanPosition q‖ = ε) :
    inner ℝ (saddleGraphBoundaryVelocity q u)
      (saddleGraphEuclideanPosition q) = 0 := by
  rw [saddleGraphBoundaryVelocity, real_inner_smul_left,
    saddleGraphSphereGradientField_tangent_to_actual_sphere q ε hε hlevel]
  simp

/-- The actual saddle height and its first derivative have uniform quadratic
and linear bounds on sufficiently small graph-sphere levels. -/
theorem saddleGraphSphere_height_gradient_bounds :
    ∃ Ch > 0, ∃ Cg > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ q : ℂ, ‖q‖ ^ 2 + saddleGraphHeight q ^ 2 = ε ^ 2 →
        |saddleGraphHeight q| ≤ Ch * ε ^ 2 ∧
        ‖fderiv ℝ saddleGraphHeight q‖ ≤ Cg * ε := by
  obtain ⟨Ch, hCh, hChWith⟩ := saddleGraphHeight_quadratic_remainder.exists_pos
  rw [Asymptotics.IsBigOWith_def] at hChWith
  obtain ⟨δh, hδh, hheight⟩ := Metric.eventually_nhds_iff_ball.mp hChWith
  obtain ⟨Cg, hCg, hCgWith⟩ := saddleGraphHeight_derivative_linear_remainder.exists_pos
  rw [Asymptotics.IsBigOWith_def] at hCgWith
  obtain ⟨δg, hδg, hgradient⟩ := Metric.eventually_nhds_iff_ball.mp hCgWith
  let ε₀ : ℝ := min δh δg
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; exact lt_min hδh hδg
  refine ⟨Ch, hCh, Cg, hCg, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall q hboundary
  have hεh : ε < δh := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεg : ε < δg := lt_of_lt_of_le hεsmall (min_le_right _ _)
  have hqnorm : ‖q‖ ≤ ε := by
    apply (sq_le_sq₀ (norm_nonneg _) hε.le).1
    nlinarith [sq_nonneg (saddleGraphHeight q)]
  have hqnormsq : ‖q‖ ^ 2 ≤ ε ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hε.le).2 hqnorm
  have hqballh : q ∈ Metric.ball (0 : ℂ) δh := by
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    exact lt_of_le_of_lt hqnorm hεh
  have hqballg : q ∈ Metric.ball (0 : ℂ) δg := by
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    exact lt_of_le_of_lt hqnorm hεg
  have hh := hheight q hqballh
  have hg := hgradient q hqballg
  have hh' : |saddleGraphHeight q| ≤ Ch * ‖q‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, Real.rpow_two,
      Real.norm_of_nonneg (sq_nonneg ‖q‖)] using hh
  have hg' : ‖fderiv ℝ saddleGraphHeight q‖ ≤ Cg * ‖q‖ := by
    simpa using hg
  exact ⟨hh'.trans (mul_le_mul_of_nonneg_left hqnormsq hCh.le),
    hg'.trans (mul_le_mul_of_nonneg_left hqnorm hCg.le)⟩

/-- On a sphere of radius `epsilon`, the graph field has exactly the article's
formula with its denominator evaluated at that physical radius. -/
theorem saddleGraphSphereGradientField_on_actual_sphere
    (q : ℂ) (ε : ℝ)
    (hlevel : ‖saddleGraphEuclideanPosition q‖ = ε) :
    saddleGraphSphereGradientField q = saddleGraphVerticalUnit -
      (saddleGraphHeight q / ε ^ 2) • saddleGraphEuclideanPosition q := by
  unfold saddleGraphSphereGradientField
  rw [hlevel]

/-- Exact normal-speed decomposition on the actual sphere. -/
theorem saddleGraphSphereTheta_on_actual_sphere
    (q : ℂ) (ε : ℝ)
    (hlevel : ‖saddleGraphEuclideanPosition q‖ = ε) :
    saddleGraphSphereTheta q =
      inner ℝ (graphUnitNormal (fderiv ℝ saddleGraphHeight q)) saddleGraphVerticalUnit -
        (saddleGraphHeight q / ε ^ 2) *
          inner ℝ (graphUnitNormal (fderiv ℝ saddleGraphHeight q))
            (saddleGraphEuclideanPosition q) := by
  rw [saddleGraphSphereTheta,
    saddleGraphSphereGradientField_on_actual_sphere q ε hlevel,
    inner_sub_right, real_inner_smul_right]

/-- The normal speed of the article's field stays strictly positive on every
sufficiently small actual graph-sphere boundary. The first term tends to one
at the saddle; the correction is bounded using the quadratic height estimate
and the unit length of the graph normal. -/
theorem saddleGraphSphereTheta_half_on_small_boundary :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ q : ℂ, q ∈ saddleHorizontalChart.target →
        ‖q‖ ^ 2 + saddleGraphHeight q ^ 2 = ε ^ 2 →
        (1 / 2 : ℝ) < saddleGraphSphereTheta q := by
  obtain ⟨C, hCpos, hCwith⟩ := saddleGraphHeight_quadratic_remainder.exists_pos
  rw [Asymptotics.IsBigOWith_def] at hCwith
  obtain ⟨δh, hδh, hheight⟩ := Metric.eventually_nhds_iff_ball.mp hCwith
  have hverticalEventual : ∀ᶠ q : ℂ in 𝓝 0,
      (3 / 4 : ℝ) < inner ℝ
        (graphUnitNormal (fderiv ℝ saddleGraphHeight q)) saddleGraphVerticalUnit :=
    saddleGraphSphereTheta_vertical_tendsto_one.eventually
      (Ioi_mem_nhds (by norm_num))
  obtain ⟨δv, hδv, hverticalNear⟩ :=
    Metric.eventually_nhds_iff_ball.mp hverticalEventual
  let ε₀ : ℝ := min (δh / 2) (min (δv / 2) (min 1 (1 / (4 * C))))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    positivity
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall q _hqtarget hboundary
  have hεh : ε < δh := by
    have h := lt_of_lt_of_le hεsmall (min_le_left _ _)
    linarith
  have hεv : ε < δv := by
    have h := lt_of_lt_of_le hεsmall
      (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith
  have hεone : ε < 1 := by
    have h := lt_of_lt_of_le hεsmall
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    exact h
  have hεC : ε < 1 / (4 * C) := by
    have h := lt_of_lt_of_le hεsmall
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    exact h
  have hqnorm : ‖q‖ ≤ ε := by
    apply (sq_le_sq₀ (norm_nonneg _) hε.le).1
    nlinarith [sq_nonneg (saddleGraphHeight q)]
  have hqnormsq : ‖q‖ ^ 2 ≤ ε ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hε.le).2 hqnorm
  have hqballh : q ∈ Metric.ball (0 : ℂ) δh := by
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    exact lt_of_le_of_lt hqnorm hεh
  have hqballv : q ∈ Metric.ball (0 : ℂ) δv := by
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    exact lt_of_le_of_lt hqnorm hεv
  have hheightq := hheight q hqballh
  have hheightBound : |saddleGraphHeight q| ≤ C * ε ^ 2 := by
    have hlocal : |saddleGraphHeight q| ≤ C * ‖q‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, Real.rpow_two,
        Real.norm_of_nonneg (sq_nonneg ‖q‖)] using hheightq
    exact hlocal.trans (mul_le_mul_of_nonneg_left hqnormsq hCpos.le)
  have hvertical := hverticalNear q hqballv
  have hlevel : ‖saddleGraphEuclideanPosition q‖ = ε := by
    apply (sq_eq_sq₀ (norm_nonneg _) hε.le).mp
    rw [saddleGraphEuclideanPosition_norm_sq]
    exact hboundary
  let N : GraphAmbient := graphUnitNormal (fderiv ℝ saddleGraphHeight q)
  have hNnorm : ‖N‖ = 1 := by
    have hnormInner : inner ℝ N N = 1 := by
      simpa [N] using graphUnitNormal_inner_self (fderiv ℝ saddleGraphHeight q)
    have hnormsq : ‖N‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hnormInner
    nlinarith [norm_nonneg N]
  have hinner : |inner ℝ N (saddleGraphEuclideanPosition q)| ≤ ε := by
    calc
      |inner ℝ N (saddleGraphEuclideanPosition q)| ≤
          ‖N‖ * ‖saddleGraphEuclideanPosition q‖ := abs_real_inner_le_norm _ _
      _ = ε := by rw [hNnorm, hlevel]; ring
  have hcoeff : |saddleGraphHeight q / ε ^ 2| ≤ C := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hε)]
    exact (div_le_iff₀ (sq_pos_of_pos hε)).2 (by nlinarith [hheightBound])
  have hcorrection :
      |(saddleGraphHeight q / ε ^ 2) *
          inner ℝ N (saddleGraphEuclideanPosition q)| ≤ C * ε := by
    rw [abs_mul]
    calc
      |saddleGraphHeight q / ε ^ 2| *
          |inner ℝ N (saddleGraphEuclideanPosition q)| ≤
          C * |inner ℝ N (saddleGraphEuclideanPosition q)| :=
            mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
      _ ≤ C * ε := mul_le_mul_of_nonneg_left hinner hCpos.le
  have hCe : C * ε < 1 / 4 := by
    have hmul := mul_lt_mul_of_pos_left hεC hCpos
    have hcancel : C * (1 / (4 * C)) = 1 / 4 := by
      field_simp
    nlinarith
  have hcorrectionSmall :
      (saddleGraphHeight q / ε ^ 2) *
          inner ℝ N (saddleGraphEuclideanPosition q) < 1 / 4 :=
    (le_abs_self _).trans_lt (hcorrection.trans_lt hCe)
  rw [saddleGraphSphereTheta_on_actual_sphere q ε hlevel]
  linarith

/-- A weaker historical bound retained for downstream estimates. -/
theorem saddleGraphSphereTheta_positive_on_small_boundary :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ q : ℂ, q ∈ saddleHorizontalChart.target →
        ‖q‖ ^ 2 + saddleGraphHeight q ^ 2 = ε ^ 2 →
        (1 / 4 : ℝ) < saddleGraphSphereTheta q := by
  obtain ⟨ε₀, hε₀, hhalf⟩ := saddleGraphSphereTheta_half_on_small_boundary
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hsmall q htarget hboundary
  exact lt_trans (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (hhalf ε hε hsmall q htarget hboundary)

/-- The article's lower bound `Theta ≥ 1/2` holds throughout a sufficiently
small neighborhood of the actual saddle graph, including its center. -/
theorem saddleGraphSphereTheta_half_on_small_position :
    ∃ ε₀ > 0, ∀ q : ℂ, q ∈ saddleHorizontalChart.target →
      ‖saddleGraphEuclideanPosition q‖ < ε₀ →
        (1 / 2 : ℝ) < saddleGraphSphereTheta q := by
  obtain ⟨ε₀, hε₀, hhalf⟩ := saddleGraphSphereTheta_half_on_small_boundary
  refine ⟨ε₀, hε₀, ?_⟩
  intro q htarget hposition
  by_cases hq : q = 0
  · subst q
    have hW : saddleGraphSphereGradientField 0 = saddleGraphVerticalUnit := by
      simp [saddleGraphSphereGradientField, saddleGraphHeight_zero,
        saddleGraphEuclideanPosition, saddleGraphVerticalUnit]
    have htheta : saddleGraphSphereTheta 0 = 1 := by
      unfold saddleGraphSphereTheta
      rw [hW, inner_saddleGraphUnitNormal_vertical]
      simp [fderiv_saddleGraphHeight_zero, graphNormalSquare]
    rw [htheta]
    norm_num
  · have hposition_ne : saddleGraphEuclideanPosition q ≠ 0 := by
      intro hz
      have hnormSq := saddleGraphEuclideanPosition_norm_sq q
      rw [hz] at hnormSq
      have hqnormpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
      simp at hnormSq
      nlinarith [sq_pos_of_pos hqnormpos, sq_nonneg (saddleGraphHeight q)]
    let ε : ℝ := ‖saddleGraphEuclideanPosition q‖
    have hε : 0 < ε := by
      dsimp [ε]
      exact norm_pos_iff.mpr hposition_ne
    have hεsmall : ε < ε₀ := by simpa [ε] using hposition
    have hboundary : ‖q‖ ^ 2 + saddleGraphHeight q ^ 2 = ε ^ 2 := by
      simpa [ε] using (saddleGraphEuclideanPosition_norm_sq q).symm
    exact hhalf ε hε hεsmall q htarget hboundary


/-- The tangential part of the article's normalized boundary velocity is
uniformly `O(epsilon * |u|)` on the actual saddle-graph sphere. -/
theorem saddleGraphBoundaryVelocity_tangential_part_bound :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ q : ℂ, q ∈ saddleHorizontalChart.target →
        ‖q‖ ^ 2 + saddleGraphHeight q ^ 2 = ε ^ 2 →
        ∀ u : ℝ,
          ‖saddleGraphBoundaryVelocity q u -
              u • graphUnitNormal (fderiv ℝ saddleGraphHeight q)‖ ≤
            C * ε * |u| := by
  obtain ⟨Ch, hCh, Cg, hCg, εgeom, hεgeom, hbounds⟩ :=
    saddleGraphSphere_height_gradient_bounds
  obtain ⟨εtheta, hεtheta, hpositive⟩ :=
    saddleGraphSphereTheta_positive_on_small_boundary
  let ε₀ : ℝ := min εgeom εtheta
  let C : ℝ := 8 * (Ch + 2 * Cg)
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; exact lt_min hεgeom hεtheta
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall q hqtarget hboundary u
  have hεgeom' : ε < εgeom := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεtheta' : ε < εtheta := lt_of_lt_of_le hεsmall (min_le_right _ _)
  obtain ⟨hheight, hgradient⟩ := hbounds ε hε hεgeom' q hboundary
  have htheta : (1 / 4 : ℝ) < saddleGraphSphereTheta q :=
    hpositive ε hε hεtheta' q hqtarget hboundary
  have hthetaPos : 0 < saddleGraphSphereTheta q := by linarith
  have hlevel : ‖saddleGraphEuclideanPosition q‖ = ε := by
    apply (sq_eq_sq₀ (norm_nonneg _) hε.le).mp
    rw [saddleGraphEuclideanPosition_norm_sq]
    exact hboundary
  let N : GraphAmbient := graphUnitNormal (fderiv ℝ saddleGraphHeight q)
  let W : GraphAmbient := saddleGraphSphereGradientField q
  have hNnorm : ‖N‖ = 1 := by
    have hNinner : inner ℝ N N = 1 := by
      simpa [N] using graphUnitNormal_inner_self (fderiv ℝ saddleGraphHeight q)
    have hNsq : ‖N‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hNinner
    nlinarith [norm_nonneg N]
  have hWidentity : W - saddleGraphVerticalUnit =
      -((saddleGraphHeight q / ε ^ 2) • saddleGraphEuclideanPosition q) := by
    change saddleGraphSphereGradientField q - saddleGraphVerticalUnit = _
    rw [saddleGraphSphereGradientField_on_actual_sphere q ε hlevel]
    module
  have hWnorm : ‖W - saddleGraphVerticalUnit‖ =
      |saddleGraphHeight q / ε ^ 2| * ε := by
    rw [hWidentity, norm_neg, norm_smul, Real.norm_eq_abs, hlevel]
  have hheightCoeff : |saddleGraphHeight q / ε ^ 2| ≤ Ch := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hε)]
    exact (div_le_iff₀ (sq_pos_of_pos hε)).2 (by nlinarith [hheight])
  have hWdev : ‖W - saddleGraphVerticalUnit‖ ≤ Ch * ε := by
    rw [hWnorm]
    exact mul_le_mul_of_nonneg_right hheightCoeff hε.le
  have hNdev : ‖N - saddleGraphVerticalUnit‖ ≤ 2 * Cg * ε := by
    calc
      ‖N - saddleGraphVerticalUnit‖ ≤
          2 * ‖fderiv ℝ saddleGraphHeight q‖ := by
            simpa [N, saddleGraphVerticalUnit] using graphUnitNormal_sub_vertical_norm_le
              (fderiv ℝ saddleGraphHeight q)
      _ ≤ 2 * (Cg * ε) :=
        mul_le_mul_of_nonneg_left hgradient (by norm_num)
      _ = 2 * Cg * ε := by ring
  have hWN : ‖W - N‖ ≤ (Ch + 2 * Cg) * ε := by
    calc
      ‖W - N‖ = ‖(W - saddleGraphVerticalUnit) +
          (saddleGraphVerticalUnit - N)‖ := by congr 1; module
      _ ≤ ‖W - saddleGraphVerticalUnit‖ +
          ‖saddleGraphVerticalUnit - N‖ := norm_add_le _ _
      _ ≤ Ch * ε + 2 * Cg * ε := by
        apply add_le_add hWdev
        simpa [norm_sub_rev] using hNdev
      _ = (Ch + 2 * Cg) * ε := by ring
  have hNN : inner ℝ N N = 1 := by
    simpa [N] using graphUnitNormal_inner_self (fderiv ℝ saddleGraphHeight q)
  have hthetaDef : saddleGraphSphereTheta q = inner ℝ N W := rfl
  have hdecomp : W - saddleGraphSphereTheta q • N =
      (W - N) + (1 - saddleGraphSphereTheta q) • N := by
    rw [hthetaDef]
    module
  have hscalar : |1 - saddleGraphSphereTheta q| ≤ ‖W - N‖ := by
    have hinner := abs_real_inner_le_norm N (N - W)
    rw [inner_sub_right, hNN] at hinner
    have hinner' : |1 - saddleGraphSphereTheta q| ≤ ‖N‖ * ‖N - W‖ := by
      simpa only [← hthetaDef] using hinner
    calc
      |1 - saddleGraphSphereTheta q| ≤ ‖N‖ * ‖N - W‖ := hinner'
      _ = ‖W - N‖ := by rw [hNnorm, norm_sub_rev]; simp
  have hprojected :
      ‖W - saddleGraphSphereTheta q • N‖ ≤ 2 * ‖W - N‖ := by
    rw [hdecomp]
    calc
      ‖(W - N) + (1 - saddleGraphSphereTheta q) • N‖ ≤
          ‖W - N‖ + ‖(1 - saddleGraphSphereTheta q) • N‖ := norm_add_le _ _
      _ = ‖W - N‖ + |1 - saddleGraphSphereTheta q| * ‖N‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖W - N‖ + ‖W - N‖ := by
        rw [hNnorm]
        simp only [mul_one]
        exact add_le_add_right hscalar _
      _ = 2 * ‖W - N‖ := by ring
  have hWtheta :
      ‖W - saddleGraphSphereTheta q • N‖ ≤
        2 * (Ch + 2 * Cg) * ε := by
    calc
      ‖W - saddleGraphSphereTheta q • N‖ ≤ 2 * ‖W - N‖ := hprojected
      _ ≤ 2 * ((Ch + 2 * Cg) * ε) :=
        mul_le_mul_of_nonneg_left hWN (by norm_num)
      _ = 2 * (Ch + 2 * Cg) * ε := by ring
  have hratio : |u / saddleGraphSphereTheta q| ≤ 4 * |u| := by
    rw [abs_div, abs_of_pos hthetaPos]
    apply (div_le_iff₀ hthetaPos).2
    have hfour : 1 ≤ 4 * saddleGraphSphereTheta q := by linarith
    calc
      |u| = 1 * |u| := by ring
      _ ≤ (4 * saddleGraphSphereTheta q) * |u| :=
        mul_le_mul_of_nonneg_right hfour (abs_nonneg u)
      _ = 4 * |u| * saddleGraphSphereTheta q := by ring
  have hscale :
      (u / saddleGraphSphereTheta q) * saddleGraphSphereTheta q = u := by
    field_simp [ne_of_gt hthetaPos]
  have hfactor : saddleGraphBoundaryVelocity q u - u • N =
      (u / saddleGraphSphereTheta q) •
        (W - saddleGraphSphereTheta q • N) := by
    rw [saddleGraphBoundaryVelocity]
    calc
      (u / saddleGraphSphereTheta q) • W - u • N =
          (u / saddleGraphSphereTheta q) • W -
            ((u / saddleGraphSphereTheta q) * saddleGraphSphereTheta q) • N := by
              rw [hscale]
      _ = (u / saddleGraphSphereTheta q) •
          (W - saddleGraphSphereTheta q • N) := by
            rw [smul_sub, smul_smul]
  calc
    ‖saddleGraphBoundaryVelocity q u - u • N‖ =
        |u / saddleGraphSphereTheta q| *
          ‖W - saddleGraphSphereTheta q • N‖ := by
            rw [hfactor, norm_smul, Real.norm_eq_abs]
    _ ≤ (4 * |u|) * (2 * (Ch + 2 * Cg) * ε) :=
      mul_le_mul hratio hWtheta (norm_nonneg _) (by positivity)
    _ = C * ε * |u| := by dsimp [C]; ring

end SteklovLean.Costa


