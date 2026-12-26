module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic

@[expose] public section

/-! The oriented normal in the reciprocal Gauss coordinate. -/
noncomputable section
namespace SteklovLean.Costa
open Complex
open scoped ComplexConjugate

/-- The Gauss normal in horizontal complex and vertical real coordinates.
The argument is the reciprocal of the Weierstrass Gauss map. -/
def chmNormal (q : ℂ) : ℂ × ℝ :=
  (((2 / (1 + q.normSq) : ℝ) : ℂ) * conj q, (1-q.normSq)/(1+q.normSq))

theorem chmNormal_den_pos (q : ℂ) : 0 < 1 + q.normSq := by
  have := Complex.normSq_nonneg q
  linarith


end SteklovLean.Costa


