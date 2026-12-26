module

public import SteklovLean.Costa.IndexLocalMeasure

@[expose] public section

/-! Exact measure identities from arbitrarily accurate local bounds. -/
noncomputable section
namespace SteklovLean.Costa
open Set MeasureTheory
open scoped ENNReal

/-- Arbitrarily accurate multiplicative upper bounds on neighborhoods
imply an exact global inequality. -/
theorem indexMeasure_le_of_local_approx {A : Type*} [TopologicalSpace A]
    [SecondCountableTopology A] [MeasurableSpace A] [OpensMeasurableSpace A]
    (μ ν : Measure A)
    (h : ∀ (c : ℝ≥0∞), c < 1 → ∀ x : A, ∃ U : Set A, IsOpen U ∧ x ∈ U ∧
      (c • μ).restrict U ≤ ν.restrict U) : μ ≤ ν := by
  apply Measure.le_iff'.mpr
  intro s
  apply ENNReal.le_of_forall_lt_one_mul_le
  intro c hc
  have hh : c • μ ≤ ν := indexMeasure_le_of_local _ _ (h c hc)
  have := Measure.le_iff'.mp hh s
  simpa only [Measure.smul_apply, smul_eq_mul] using this


end SteklovLean.Costa
