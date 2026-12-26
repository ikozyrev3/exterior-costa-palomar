module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

@[expose] public section

/-! The finite-dimensional polynomial calculation behind clause (iii) of
`lem:ends`. This file records the actual second-jet transport under planar
inversion; it does not assume the minimal-graph equation. -/

namespace SteklovLean.Costa
namespace EndInversionMinimalJet

def s (x y : ℝ) : ℝ := x ^ 2 + y ^ 2

def p00 (x y : ℝ) : ℝ := y ^ 2 - x ^ 2
def p01 (x y : ℝ) : ℝ := -(2 * x * y)
def p11 (x y : ℝ) : ℝ := x ^ 2 - y ^ 2

/-- The source-coordinate gradient `a y + P ∇h`, in scalar coordinates. -/
def grad₁ (a x y hx hy : ℝ) : ℝ :=
  a * x + p00 x y * hx + p01 x y * hy

def grad₂ (a x y hx hy : ℝ) : ℝ :=
  a * y + p01 x y * hx + p11 x y * hy


def c (x y hx hy : ℝ) : ℝ := x * hx + y * hy
def d (hx hy : ℝ) : ℝ := hx ^ 2 + hy ^ 2
def B (a x y hx hy : ℝ) : ℝ :=
  a ^ 2 - 2 * a * c x y hx hy + s x y * d hx hy


/-- The denominator for the graph operator transforms by the first-jet
identity `|∇f|² = sB`. -/
theorem sourceGradientNorm_eq (a x y hx hy : ℝ) :
    1 + grad₁ a x y hx hy ^ 2 + grad₂ a x y hx hy ^ 2 =
      1 + s x y * B a x y hx hy := by
  dsimp [grad₁, grad₂, p00, p01, p11, s, c, d, B]
  ring

end EndInversionMinimalJet
end SteklovLean.Costa
