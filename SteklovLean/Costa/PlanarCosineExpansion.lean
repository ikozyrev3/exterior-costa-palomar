module

public import Mathlib.Analysis.PSeries
public import SteklovLean.Costa.SaddleAngularProfile

@[expose] public section

/-! # The actual positive cosine expansion on small punctured circles -/
noncomputable section
namespace SteklovLean.Costa
open Filter Complex AddCircle
open scoped Topology ComplexConjugate

lemma planeCirclePoint_angle (r φ : ℝ) :
    planeCirclePoint r ((φ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) =
      (r : ℂ) * Complex.exp ((φ : ℂ) * I) := by
  rw [planeCirclePoint, fourier_coe_apply]
  congr 1
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

def planarCosineCoefficient (f : ℂ → ℝ) (r : ℝ) (n : ℕ) : ℝ :=
  2 * (fourierCoeff (fun x ↦ (f (planeCirclePoint r x) : ℂ)) (n : ℤ)).re


end SteklovLean.Costa
