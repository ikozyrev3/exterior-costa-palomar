module

public import SteklovLean.Costa.SaddleGraphSupportBoundaryDerivative

@[expose] public section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace SteklovLean.Costa

/-! A quantitative local normal-graph estimate for the actual rescaled
graph-sphere boundary. The radial value and its first two tangential jets are
controlled at every actual crossing, with constants independent of the
crossing and of the sufficiently small scale. -/

set_option maxHeartbeats 3000000 in
/-- At every actual graph-sphere crossing, the local smooth radial root is
within `O(epsilon^2)` of the unit circle, its tangential first derivative is
`O(epsilon^2)`, and its second tangential jet differs from the circle's radial
acceleration by `O(epsilon^2)`. The local level equation and the actual chart
and sphere hypotheses are retained. This is a uniform pointwise C² jet
estimate; it does not assert that the local roots have already been glued to a
global boundary parametrization. -/
theorem saddleRescaledSphereBoundary_local_C2_normal_graph_estimate :
    ∃ Kr > 0, ∃ Kψ > 0, ∃ Cψ > 0, ∃ Cangle > 0, ∃ ε₀ > 0,
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∀ y : ℂ, ‖y‖ = 1 → ∀ r : ℝ, r ∈ Ioo (1 / 2) (3 / 2) →
          ε • (r • y) ∈ saddleHorizontalChart.target →
          ‖ε • (r • y)‖ ^ 2 +
              saddleGraphHeight (ε • (r • y)) ^ 2 = ε ^ 2 →
          ∃ ψ : ℂ → ℝ, ψ y = r ∧ ContDiffAt ℝ ∞ ψ y ∧
            (∀ᶠ v in 𝓝 y, saddleRescaledSphereLevel ε (ψ v • v) = 1) ∧
            |ψ y - 1| ≤ Kr * ε ^ 2 ∧
            (∀ v : ℂ, |fderiv ℝ ψ y v| ≤ 3 * (3 + Kψ) * ‖v‖) ∧
            (∀ w : ℂ, ⟪y, w⟫_ℝ = 0 →
              |fderiv ℝ ψ y w| ≤ 4 * Kψ * ε ^ 2 * ‖w‖) ∧
            (∀ w : ℂ, ⟪y, w⟫_ℝ = 0 →
              |fderiv ℝ (fun z : ℂ ↦ fderiv ℝ ψ z w) y w| ≤ Cψ * ‖w‖ ^ 2 ∧
                (‖w‖ = 1 →
                  |fderiv ℝ (fun z : ℂ ↦ fderiv ℝ ψ z w) y w +
                      fderiv ℝ ψ y (-y)| ≤ Cangle * ε ^ 2)) := by
  obtain ⟨Kψ, hKψ, Cψ, hCψ, Cangle, hCangle, εderiv, hεderiv, hDerivative⟩ :=
    saddleRescaledSphereLevel_radial_parameter_second_derivative_bound
  obtain ⟨Kb, hKb, εvalue, hεvalue, hValue⟩ :=
    saddleGraphSphereBoundary_rescaled_radius_bound
  let Kr : ℝ := Kb ^ 2
  have hKr : 0 < Kr := sq_pos_of_pos hKb
  let ε₀ := min εderiv εvalue
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; exact lt_min hεderiv hεvalue
  refine ⟨Kr, hKr, Kψ, hKψ, Cψ, hCψ, Cangle, hCangle,
    ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy r hr htarget hsphere
  have hεderiv' : ε < εderiv := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεvalue' : ε < εvalue := lt_of_lt_of_le hεsmall (min_le_right _ _)
  obtain ⟨ψ, hψroot, hψsmooth, hψlevel, hψgeneral, hψfirst, hψsecond⟩ :=
    hDerivative ε hε hεderiv' y hy r hr htarget hsphere
  let q : ℂ := ε • (r • y)
  have hrnorm : ‖r • y‖ = r := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hr.1), hy]
    ring
  have hqnorm : ‖q‖ = ε * r := by
    change ‖ε • (r • y)‖ = ε * r
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε,
      norm_smul, Real.norm_eq_abs,
      abs_of_pos (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hr.1), hy]
    ring
  have hscaledNorm : |ε|⁻¹ * ‖q‖ = r := by
    rw [abs_of_pos hε, hqnorm]
    field_simp [ne_of_gt hε]
  have hrootRadius := hValue ε q htarget hε hεvalue' hsphere
  have hrootSq : |r ^ 2 - 1| ≤ Kr * ε ^ 2 := by
    simpa [hscaledNorm, Kr] using hrootRadius
  have hrplus : 1 ≤ r + 1 := by linarith [hr.1]
  have hradialProduct : |r ^ 2 - 1| = |r - 1| * (r + 1) := by
    rw [show r ^ 2 - 1 = (r - 1) * (r + 1) by ring,
      abs_mul, abs_of_nonneg (by linarith : 0 ≤ r + 1)]
  have hrootValue : |r - 1| ≤ Kr * ε ^ 2 := by
    calc
      |r - 1| ≤ |r - 1| * (r + 1) := by
        nlinarith [abs_nonneg (r - 1)]
      _ = |r ^ 2 - 1| := hradialProduct.symm
      _ ≤ Kr * ε ^ 2 := hrootSq
  refine ⟨ψ, hψroot, hψsmooth, hψlevel, ?_, hψgeneral, hψfirst, hψsecond⟩
  simpa [hψroot] using hrootValue

end SteklovLean.Costa
