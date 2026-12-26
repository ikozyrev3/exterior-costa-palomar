module

public import SteklovLean.Costa.WeierstrassData

@[expose] public section

/-!
# Algebraic nullity of the Costa Weierstrass differential

The complex bilinear square is zero. This algebraic statement alone proves
neither existence of a primitive nor immersion at removable singularities.
-/
noncomputable section
namespace SteklovLean.Costa

/-- The actual three coefficient functions satisfy the Weierstrass nullity
identity, including their totalized values. -/
lemma differentialCoefficients_null (z : ℂ) :
    ∑ j : Fin 3, differentialCoefficients z j ^ 2 = 0 := by
  simp only [Fin.sum_univ_three, differentialCoefficients, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  by_cases h : wpPrime z = 0
  · simp [h]
    ring_nf
    simp [Complex.I_sq]
  · field_simp [h]
    ring_nf
    simp [Complex.I_sq]
    field_simp [h]
    ring

/-- Away from a zero of ℘, at least one displayed coefficient is nonzero.
This does not address the removable saddle, where ℘ itself vanishes. -/
lemma differentialCoefficients_ne_zero (z : ℂ) (hz : wp z ≠ 0) :
    differentialCoefficients z ≠ 0 := by
  intro h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp [differentialCoefficients] at h₀ h₁
  have hsum : wp z + costaA ^ 2 * wp z / wpPrime z ^ 2 = 0 := h₁
  apply hz
  linear_combination (h₀ + hsum) / 2

end SteklovLean.Costa
