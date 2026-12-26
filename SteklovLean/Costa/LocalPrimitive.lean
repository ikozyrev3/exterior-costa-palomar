module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.HasPrimitives
public import SteklovLean.Costa.SaddleDifferentialExtension

@[expose] public section

/-!
# A normalized local primitive of the actual Costa differential

This constructs a holomorphic primitive on an actual disk about ω.
It does not assert global vanishing periods or descent to the torus.
-/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric
open scoped Topology

lemma exists_saddle_primitive :
    ∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → (Fin 3 → ℂ), F omega = 0 ∧
      ∀ z ∈ ball omega r, HasDerivAt F (saddleDifferential z) z := by
  have ha : AnalyticAt ℂ saddleDifferential omega :=
    AnalyticAt.pi analyticAt_saddleDifferential
  obtain ⟨r, hr, han⟩ := eventually_nhds_iff_ball.mp ha.eventually_analyticAt
  have hd : DifferentiableOn ℂ saddleDifferential (ball omega r) :=
    fun z hz ↦ (han z hz).differentiableAt.differentiableWithinAt
  obtain ⟨F, hF₀, hF⟩ := hd.isExactOn_ball.with_val_at omega 0
  exact ⟨r, hr, F, hF₀, hF⟩

/-- Choose one primitive supplied by the disk existence theorem. -/
def saddlePrimitiveRadius : ℝ := exists_saddle_primitive.choose

lemma saddlePrimitiveRadius_pos : 0 < saddlePrimitiveRadius :=
  exists_saddle_primitive.choose_spec.1

def saddlePrimitive : ℂ → (Fin 3 → ℂ) :=
  exists_saddle_primitive.choose_spec.2.choose

lemma saddlePrimitive_omega : saddlePrimitive omega = 0 :=
  exists_saddle_primitive.choose_spec.2.choose_spec.1

lemma hasDerivAt_saddlePrimitive {z : ℂ} (hz : z ∈ ball omega saddlePrimitiveRadius) :
    HasDerivAt saddlePrimitive (saddleDifferential z) z :=
  exists_saddle_primitive.choose_spec.2.choose_spec.2 z hz

lemma hasDerivAt_saddlePrimitive_coord (j : Fin 3) {z : ℂ}
    (hz : z ∈ ball omega saddlePrimitiveRadius) :
    HasDerivAt (fun z ↦ saddlePrimitive z j) (saddleDifferential z j) z :=
  hasDerivAt_pi.mp (hasDerivAt_saddlePrimitive hz) j

lemma analyticAt_saddlePrimitive_coord (j : Fin 3) :
    AnalyticAt ℂ (fun z ↦ saddlePrimitive z j) omega := by
  have hd : DifferentiableOn ℂ (fun z ↦ saddlePrimitive z j)
      (ball omega saddlePrimitiveRadius) := fun z hz ↦
    (hasDerivAt_saddlePrimitive_coord j hz).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd isOpen_ball omega (mem_ball_self saddlePrimitiveRadius_pos)

lemma deriv_saddlePrimitive_coord (j : Fin 3) :
    deriv (fun z ↦ saddlePrimitive z j) =ᶠ[𝓝 omega]
      (fun z ↦ saddleDifferential z j) := by
  filter_upwards [ball_mem_nhds omega saddlePrimitiveRadius_pos] with z hz
  exact (hasDerivAt_saddlePrimitive_coord j hz).deriv

lemma second_deriv_saddlePrimitive_coord (j : Fin 3) :
    deriv (deriv (fun z ↦ saddlePrimitive z j)) omega = ![0, 0, costaA / 2] j := by
  rw [(deriv_saddlePrimitive_coord j).deriv_eq]
  exact (hasDerivAt_saddleDifferential j).deriv

/-- The local real parametrization, obtained by taking the primitive's real part. -/
def saddleParametrization (z : ℂ) : Fin 3 → ℝ := fun j ↦ (saddlePrimitive z j).re

lemma saddleParametrization_omega : saddleParametrization omega = 0 := by
  ext j
  simp [saddleParametrization, saddlePrimitive_omega]

/-- Quadratic Taylor estimate for a scalar complex analytic function. -/
lemma analytic_quadratic_taylor {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) :
    (fun w ↦ f (x + w) -
      (f x + deriv f x * w + deriv (deriv f) x / 2 * w ^ 2))
      =O[𝓝 0] (fun w : ℂ ↦ ‖w‖ ^ 3) := by
  have h := hf.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 3
  have hsum (w : ℂ) :
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ iteratedDeriv n f x / n.factorial)).partialSum 3 w =
        f x + deriv f x * w + deriv (deriv f) x / 2 * w ^ 2 := by
    simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
      iteratedDeriv_succ', iteratedDeriv_zero, smul_eq_mul]
    ring
  simpa only [hsum] using h

lemma saddlePrimitive_quadratic_taylor (j : Fin 3) :
    (fun w ↦ saddlePrimitive (omega + w) j -
      (saddleDifferential omega j * w + (![0, 0, costaA / 2] j) / 2 * w ^ 2))
      =O[𝓝 0] (fun w : ℂ ↦ ‖w‖ ^ 3) := by
  have h := analytic_quadratic_taylor (analyticAt_saddlePrimitive_coord j)
  have hfirst := (hasDerivAt_saddlePrimitive_coord j
    (mem_ball_self saddlePrimitiveRadius_pos)).deriv
  simpa only [hfirst, second_deriv_saddlePrimitive_coord, saddlePrimitive_omega,
    Pi.zero_apply, zero_add] using h

lemma costaA_im : costaA.im = 0 := by
  have h := congrArg Complex.im costaA_conj
  simp at h
  linarith

/-- Quadratic model in the source's saddle coordinate w=z−ω. -/
def saddleQuadraticModel (w : ℂ) : Fin 3 → ℝ :=
  ![Real.pi * w.re, Real.pi * w.im, (costaA.re / 4) * (w ^ 2).re]

lemma saddleParametrization_quadratic_taylor_coord (j : Fin 3) :
    (fun w ↦ saddleParametrization (omega + w) j - saddleQuadraticModel w j)
      =O[𝓝 0] (fun w : ℂ ↦ ‖w‖ ^ 3) := by
  have h := saddlePrimitive_quadratic_taylor j
  have hr := (Complex.reCLM.isBigO_comp _ (𝓝 (0 : ℂ))).trans h
  have he (w : ℂ) :
      (saddleDifferential omega j * w + (![0, 0, costaA / 2] j) / 2 * w ^ 2).re =
        saddleQuadraticModel w j := by
    rw [saddleDifferential_omega]
    have ha : costaA = (costaA.re : ℂ) := by
      apply Complex.ext <;> simp [costaA_im]
    unfold saddleQuadraticModel
    rw [ha]
    fin_cases j <;> simp [Complex.mul_re, Complex.mul_im]
    all_goals ring_nf
    all_goals simp
  simpa only [Complex.reCLM_apply, map_sub, he, saddleParametrization] using hr

lemma saddleParametrization_quadratic_taylor :
    (fun w ↦ saddleParametrization (omega + w) - saddleQuadraticModel w)
      =O[𝓝 0] (fun w : ℂ ↦ ‖w‖ ^ 3) := by
  exact Asymptotics.isBigO_pi.mpr saddleParametrization_quadratic_taylor_coord

end SteklovLean.Costa
