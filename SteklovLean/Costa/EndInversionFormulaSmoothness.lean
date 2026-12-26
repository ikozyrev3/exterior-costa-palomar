module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import SteklovLean.Costa.EndInversionMinimalJet

@[expose] public section

/-! Regularity and principal spectrum of the explicit inversion-end formula.
The scalar data are independent inputs, so smoothness includes the compactified
point `y = 0` and does not assume an already-extended geometric operator. -/

noncomputable section
namespace SteklovLean.Costa
namespace EndInversionFormula

open EndInversionMinimalJet

/-- Coordinate order: `a, y₁, y₂, h₁, h₂, h₁₁, h₁₂, h₂₂`. -/
def denominator (z : Fin 8 → ℝ) : ℝ :=
  1 + s (z 1) (z 2) * B (z 0) (z 1) (z 2) (z 3) (z 4)


theorem denominator_pos (z : Fin 8 → ℝ) : 0 < denominator z := by
  have h := sourceGradientNorm_eq (z 0) (z 1) (z 2) (z 3) (z 4)
  dsimp [denominator, grad₁, grad₂] at h ⊢
  nlinarith [sq_nonneg (grad₁ (z 0) (z 1) (z 2) (z 3) (z 4)),
    sq_nonneg (grad₂ (z 0) (z 1) (z 2) (z 3) (z 4))]


end EndInversionFormula
end SteklovLean.Costa
