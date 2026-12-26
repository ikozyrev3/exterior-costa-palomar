module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import SteklovLean.Costa.CHMCurveSymmetry

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Topology Set Metric
open scoped OnePoint ComplexConjugate
set_option maxHeartbeats 1200000

/-- The underlying affine point set. In particular it includes the singular
point at zero. Its local parameter there is t, not the affine projection. -/
abbrev CHMAffine (m : ℕ) := {p : ℂ × ℂ // chmCurve m p}


/-- Topological carrier of the compact curve, with one added point at infinity. -/
abbrev CHMCompact (m : ℕ) := OnePoint (CHMAffine m)

def chmPolynomialValue (m : ℕ) (z : ℂ) := z^(m-1)*(z^2-1)

variable {m : ℕ}


end SteklovLean.Costa
