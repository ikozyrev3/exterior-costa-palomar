module

public import SteklovLean.Costa.CostaPotentialIntegrability

@[expose] public section

/-! # Negative spaces of the second variation

Finite-dimensional spaces of smooth compactly supported functions on the regular Costa carrier on which the
second-variation form is negative, for the induced-area measure. -/

noncomputable section

namespace SteklovLean.Costa

open MeasureTheory Manifold
open scoped ContDiff

/-- An `n`-dimensional space of smooth compactly supported functions on the punctured Costa
surface on which the second-variation form is negative. For `n = 1` it is proved in
`InputFree.OneNegativeDirection`. For `n = 5` it is a consequence of results of Nayatani and Fischer--Colbrie; that case is not
used and not proved here. -/
def costaCompactNegativeSpace (n : ℕ) : Prop :=
  ∃ W : Submodule ℝ (costaRegularTorusOpen → ℝ),
    Module.finrank ℝ W = n ∧
    (∀ u ∈ W, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ u) ∧
    (∀ u ∈ W, HasCompactSupport u) ∧
    (∀ u ∈ W, u ≠ 0 → costaSecondVariationForm u < 0)


end SteklovLean.Costa


