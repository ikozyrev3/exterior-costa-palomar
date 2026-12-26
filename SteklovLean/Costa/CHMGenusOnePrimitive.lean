module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import SteklovLean.Costa.CHMGenusOnePullback

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Complex MeasureTheory
open scoped Interval


theorem chmGenusOnePoint_fibers {z w : ℂ} (hz : z ∉ squareLattice) (hw : w ∉ squareLattice) :
    chmGenusOnePoint z = chmGenusOnePoint w ↔ w - z ∈ squareLattice := by
  constructor
  · intro he
    have hs : (Real.sqrt e₁.re : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr e₁_re_pos).ne'
    have hn := mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) e₁_ne_zero) hs
    exact weierstrass_initial_data_period squarePeriods hz hw
      ((div_left_inj' e₁_ne_zero).mp (congrArg Prod.fst he))
      ((div_left_inj' hn).mp (congrArg Prod.snd he))
  · intro h
    simpa using (chmGenusOnePoint_periodic ⟨w-z,h⟩ z).symm


end SteklovLean.Costa
