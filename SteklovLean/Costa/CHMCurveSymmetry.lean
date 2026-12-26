module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic

@[expose] public section

/-! The algebraic symmetries of the CHM covering curve. -/
noncomputable section
namespace SteklovLean.Costa

/-- The affine equation of the CHM curve; normalization is needed at the
singular affine point for higher genus. -/
def chmCurve (m : ℕ) (p : ℂ × ℂ) : Prop := p.2 ^ m = p.1 ^ (m - 1) * (p.1 ^ 2 - 1)


end SteklovLean.Costa


