module

public import Mathlib.Tactic

@[expose] public section

/-! Linear algebra for the differential of planar inversion used in the
inversion-coordinate end formulas of `lem:ends`. -/

namespace SteklovLean.Costa

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The differential of `x ↦ x / ‖x‖²` at a point whose inverse coordinate is
`y`. -/
def endInversionTangent (y u : E) : E :=
  ‖y‖ ^ 2 • u - (2 * inner ℝ y u) • y


theorem endInversionTangent_selfAdjoint (y u v : E) :
    inner ℝ (endInversionTangent y u) v =
      inner ℝ u (endInversionTangent y v) := by
  simp [endInversionTangent, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, real_inner_comm]
  ring


end SteklovLean.Costa
