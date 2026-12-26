module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic

@[expose] public section

/-! Coordinate identities for the CHM Killing fields. -/
noncomputable section
namespace SteklovLean.Costa

/-- Euclidean pairing in horizontal complex and vertical real coordinates. -/
def chmPair (n a : ℂ × ℝ) : ℝ :=
  n.1.re * a.1.re + n.1.im * a.1.im + n.2 * a.2


end SteklovLean.Costa


