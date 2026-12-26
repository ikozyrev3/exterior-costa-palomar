module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.LinearAlgebra.CrossProduct
public import SteklovLean.Costa.CHMCurveSymmetry
public import SteklovLean.Costa.HalfPeriodPositivity
public import SteklovLean.Costa.Statement.CHMData

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open scoped ComplexConjugate

def chmGenusOnePoint (z : ℂ) : ℂ × ℂ :=
  (wp z / e₁, wpPrime z / (2 * e₁ * (Real.sqrt e₁.re : ℂ)))

theorem chmGenusOnePoint_curve {z : ℂ} (hz : z ∉ squareLattice) :
    chmCurve 2 (chmGenusOnePoint z) := by
  have hs : (Real.sqrt e₁.re : ℂ) ^ 2 = e₁ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt e₁_re_pos.le, ← e₁_eq_ofReal]
  simp only [chmCurve,chmGenusOnePoint,div_pow,mul_pow,hs,wpPrime_sq_article z hz,
    show 2 - 1 = (1 : ℕ) by decide,pow_one]
  field_simp [e₁_ne_zero]
  ring

theorem chmGenusOnePoint_periodic (l : squareLattice) (z : ℂ) :
    chmGenusOnePoint (z + l) = chmGenusOnePoint z := by
  rw [chmGenusOnePoint,wp_periodic,wpPrime_periodic]; rfl


theorem chmGenusOnePoint_gauss (z : ℂ)
    (hc : chmPeriodConstant 1 = Real.sqrt (2 * Real.pi / e₁.re)) :
    (chmPeriodConstant 1 : ℂ) / (chmGenusOnePoint z).2 = costaA / wpPrime z := by
  have hs : (Real.sqrt e₁.re : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr e₁_re_pos).ne'
  rw [hc,Real.sqrt_div (by positivity),Complex.ofReal_div,chmGenusOnePoint,costaA]
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,div_div_eq_mul_div]
  congr 1
  field_simp


end SteklovLean.Costa
