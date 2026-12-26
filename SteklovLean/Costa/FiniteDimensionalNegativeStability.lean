module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Uniform persistence of a finite-dimensional negative space

The index argument in the Costa article transfers a finite-dimensional
negative space by proving uniform convergence of the second variation on its
unit sphere. Compactness of that sphere gives a strict negative margin, and
any perturbation smaller than that margin remains negative. This file proves
that functional-analytic step without assuming any Costa-specific negative
space or any conclusion about the perturbed surface.
-/

noncomputable section

namespace SteklovLean.Costa

variable {E : Type*} [NormedAddCommGroup E]

/-- Strict negativity of a continuous form on the unit sphere of a
finite-dimensional real normed space has a uniform negative gap. -/
theorem costa_exists_uniform_negative_gap_of_unit_sphere_negativity
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (q : E → ℝ) (hq : Continuous q)
    (hunit : (Metric.sphere (0 : E) 1).Nonempty)
    (hneg : ∀ x ∈ Metric.sphere (0 : E) 1, q x < 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Metric.sphere (0 : E) 1, q x ≤ -δ := by
  have hcompact : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere _ _
  obtain ⟨x, hx, hmax⟩ := hcompact.exists_isMaxOn hunit hq.continuousOn
  have hxneg : q x < 0 := hneg x hx
  refine ⟨-q x, neg_pos.mpr hxneg, ?_⟩
  intro y hy
  have hmax' : q y ≤ q x := (isMaxOn_iff.mp hmax) y hy
  linarith


/-- If a form is homogeneous of degree two, negativity on the unit sphere is
equivalent to negativity on every nonzero vector. -/
theorem costa_negative_of_unit_sphere_negative_of_quadratic_homogeneity
    [NormedSpace ℝ E]
    (q : E → ℝ)
    (hhom : ∀ a : ℝ, ∀ x : E, q (a • x) = a ^ 2 * q x)
    (hneg : ∀ x ∈ Metric.sphere (0 : E) 1, q x < 0) :
    ∀ x : E, x ≠ 0 → q x < 0 := by
  intro x hx
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y : E := (‖x‖⁻¹ : ℝ) • x
  have hynorm : ‖y‖ = 1 := by
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxnorm)]
    exact inv_mul_cancel₀ (ne_of_gt hxnorm)
  have hy : y ∈ Metric.sphere (0 : E) 1 := by
    simpa using hynorm
  have hxscale : x = ‖x‖ • y := by
    dsimp [y]
    calc
      x = (1 : ℝ) • x := by simp
      _ = (‖x‖ * ‖x‖⁻¹) • x := by
        rw [mul_inv_cancel₀ (ne_of_gt hxnorm)]
      _ = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul]
  rw [hxscale, hhom]
  have hyneg := hneg y hy
  have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hxnorm
  nlinarith [mul_pos hsq (neg_pos.mpr hyneg)]


end SteklovLean.Costa


