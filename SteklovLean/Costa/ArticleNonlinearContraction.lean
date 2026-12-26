module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-! The abstract Banach fixed-point step used in the proof of the Costa
existence theorem. All operator and remainder estimates are premises;
the geometric estimates are proved in other files. -/
noncomputable section
namespace SteklovLean.Costa

open Metric

/-- The radius used in the article's fixed-point argument satisfies the ball
and contraction inequalities for all sufficiently small positive scales. The
three explicit bounds are chosen separately for the source ball, its image,
and the contraction factor. -/
theorem exists_articleNonlinearContraction_parameters
    (C c₀ : ℝ) (hC : 0 < C) (hc₀ : 0 < c₀) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      let radius := 2 * C ^ 2 * ε
      radius ≤ c₀ ∧
        C ^ 2 * (ε + ε * radius + radius ^ 2) ≤ radius ∧
        C ^ 2 * (ε + 2 * radius) ≤ 1 / 2 := by
  let ε₀ := min (c₀ / (2 * C ^ 2))
    (min (1 / (2 * C ^ 2 + 4 * C ^ 4))
      (1 / (2 * (C ^ 2 + 4 * C ^ 4))))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    positivity
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hsmall
  have hsmall₁ : ε < c₀ / (2 * C ^ 2) :=
    lt_of_lt_of_le hsmall (min_le_left _ _)
  have hsmall₂ : ε < 1 / (2 * C ^ 2 + 4 * C ^ 4) :=
    lt_of_lt_of_le hsmall ((min_le_right _ _).trans (min_le_left _ _))
  have hsmall₃ : ε < 1 / (2 * (C ^ 2 + 4 * C ^ 4)) :=
    lt_of_lt_of_le hsmall ((min_le_right _ _).trans (min_le_right _ _))
  let radius := 2 * C ^ 2 * ε
  have hradius : radius ≤ c₀ := by
    dsimp [radius]
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * C ^ 2)).mp hsmall₁
    nlinarith
  have hball : C ^ 2 * (ε + ε * radius + radius ^ 2) ≤ radius := by
    dsimp [radius]
    have hcoef : (2 * C ^ 2 + 4 * C ^ 4) * ε < 1 := by
      simpa [mul_comm] using
        (lt_div_iff₀ (by positivity : 0 < 2 * C ^ 2 + 4 * C ^ 4)).mp hsmall₂
    have hmul := mul_le_mul_of_nonneg_right (le_of_lt hcoef)
      (mul_nonneg (sq_nonneg C) hε.le)
    nlinarith
  have hcontract : C ^ 2 * (ε + 2 * radius) ≤ 1 / 2 := by
    dsimp [radius]
    have hcoef : (2 * (C ^ 2 + 4 * C ^ 4)) * ε < 1 := by
      simpa [mul_comm] using
        (lt_div_iff₀ (by positivity : 0 < 2 * (C ^ 2 + 4 * C ^ 4))).mp hsmall₃
    nlinarith
  exact ⟨hradius, hball, hcontract⟩


end SteklovLean.Costa
