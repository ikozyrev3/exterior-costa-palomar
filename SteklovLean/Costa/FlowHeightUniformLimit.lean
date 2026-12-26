module

public import SteklovLean.Costa.FlowHeightChartLimit

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1200000

theorem costaUniformNormLimit_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (v : E) (S : Set E) (hS : IsOpen S)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝[≠] (0:ℝ)))
    (hu : ∀ n x, x ∈ S → ContDiffAt ℝ 2 u x ∧ ContDiffAt ℝ 2 u (x+t n • v))
    (G : E → (E →L[ℝ] E →L[ℝ] ℝ))
    (hG : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
      ‖fderiv ℝ (fderiv ℝ ((t n)⁻¹ • ((fun y => u (y+t n • v)) - u))) x - G x‖ < ε) :
    ∀ x ∈ S, HasFDerivAt (fun y => fderiv ℝ (fderiv ℝ u) y v) (G x) x := by
  apply costaGradient_directional_derivative_of_uniform_limit u v S hS t ht hu G
  let : SeminormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toSeminormedAddCommGroup
  let : PseudoMetricSpace (E →L[ℝ] E →L[ℝ] ℝ) := SeminormedAddCommGroup.toPseudoMetricSpace
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hG ε hε] with n hn x hx
  have hh := hn x hx
  have hd (a b : E →L[ℝ] E →L[ℝ] ℝ) : dist a b = ‖a-b‖ := by exact dist_eq_norm a b
  rw [hd]
  rw [norm_sub_rev]
  exact hh


end SteklovLean.Costa
