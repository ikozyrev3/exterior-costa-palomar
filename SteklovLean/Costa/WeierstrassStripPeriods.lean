module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.LinearAlgebra.CrossProduct
public import SteklovLean.Costa.WeierstrassData

@[expose] public section

/-! # Actual horizontal Weierstrass periods inside a pole-free strip

Cauchy-Goursat and actual lattice periodicity identify the integrals at
all heights between zero and one. Their numerical value is not assumed.
-/
noncomputable section
namespace SteklovLean.Costa
open Complex Set MeasureTheory
open scoped Interval ComplexConjugate

lemma not_mem_squareLattice_of_im_between {z : ℂ} (h₀ : 0 < z.im) (h₁ : z.im < 1) :
    z ∉ squareLattice := by
  intro hz
  obtain ⟨m, n, he⟩ := PeriodPair.mem_lattice.mp hz
  have hi := congrArg Complex.im he
  simp [squarePeriods] at hi
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hn₁ : (n : ℝ) < 1 := by linarith
  have hni₀ : (0 : ℤ) < n := by exact_mod_cast hn₀
  have hni₁ : n < (1 : ℤ) := by exact_mod_cast hn₁
  omega

def wpHorizontalPeriod (y : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, wp ((x : ℂ) + (y : ℂ) * I)


end SteklovLean.Costa
