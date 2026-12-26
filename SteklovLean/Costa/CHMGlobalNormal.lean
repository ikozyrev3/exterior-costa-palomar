module

public import Mathlib.Analysis.Complex.OpenMapping
public import SteklovLean.Costa.CHMCompactCurve
public import SteklovLean.Costa.CHMNormal
public import SteklovLean.Costa.Statement.CHMData

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Topology
open scoped ComplexConjugate
variable {k m : ℕ}

def chmGlobalNormal (k : ℕ) (p : CHMAffine (k+1)) : ℂ × ℝ :=
  chmNormal (p.val.2 / (chmPeriodConstant k:ℂ))


end SteklovLean.Costa
