module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.LinearAlgebra.CrossProduct
public import SteklovLean.Costa.WeierstrassData

@[expose] public section

/-! # A genuine holomorphic regularization for the square period contour

The weighted function z*wp(z/2)/4 has principal part 1/z. The omitted-term
Mathlib series supplies the actual holomorphic remainder across zero.
-/
noncomputable section
namespace SteklovLean.Costa
open Complex Set
open scoped Interval

def unitComplexSquare : Set ℂ :=
  {z | -1 ≤ z.re ∧ z.re ≤ 1 ∧ -1 ≤ z.im ∧ z.im ≤ 1}

def weightedSquareWeierstrass (z : ℂ) : ℂ := z / 4 * wp (z / 2)
def weightedSquareRegularPart (z : ℂ) : ℂ := z / 4 * squarePeriods.weierstrassPExcept 0 (z / 2)

def unitSquareBoundaryIntegral (f : ℂ → ℂ) : ℂ :=
  (∫ t : ℝ in (-1 : ℝ)..1, f ((t : ℂ) - I)) -
    (∫ t : ℝ in (-1 : ℝ)..1, f ((t : ℂ) + I)) +
    I * (∫ t : ℝ in (-1 : ℝ)..1, f (1 + (t : ℂ) * I)) -
    I * (∫ t : ℝ in (-1 : ℝ)..1, f (-1 + (t : ℂ) * I))

lemma half_square_lattice_imp_zero {z : ℂ} (hz : z ∈ unitComplexSquare)
    (hl : z / 2 ∈ squareLattice) : z = 0 := by
  obtain ⟨m, n, he⟩ := PeriodPair.mem_lattice.mp hl
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [squarePeriods] at hr hi
  have hm₀ : (-1 : ℤ) ≤ 2 * m := by exact_mod_cast (show (-1 : ℝ) ≤ 2 * (m : ℝ) by linarith [hz.1])
  have hm₁ : 2 * m ≤ (1 : ℤ) := by exact_mod_cast (show 2 * (m : ℝ) ≤ (1 : ℝ) by linarith [hz.2.1])
  have hn₀ : (-1 : ℤ) ≤ 2 * n := by exact_mod_cast (show (-1 : ℝ) ≤ 2 * (n : ℝ) by linarith [hz.2.2.1])
  have hn₁ : 2 * n ≤ (1 : ℤ) := by exact_mod_cast (show 2 * (n : ℝ) ≤ (1 : ℝ) by linarith [hz.2.2.2])
  have hm : m = 0 := by omega
  have hn : n = 0 := by omega
  apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im]
  · simp only [hm, Int.cast_zero] at hr
    linarith
  · simp only [hn, Int.cast_zero] at hi
    linarith

lemma analyticAt_weightedSquareRegularPart {z : ℂ} (hz : z ∈ unitComplexSquare) :
    AnalyticAt ℂ weightedSquareRegularPart z := by
  have hm : z / 2 ∈ ((squareLattice : Set ℂ) \ {0})ᶜ := by
    intro h
    have he := half_square_lattice_imp_zero hz h.1
    exact h.2 (by simp [he])
  have ha := squarePeriods.analyticOnNhd_weierstrassPExcept 0 (z / 2) hm
  have hc : AnalyticAt ℂ (fun w : ℂ ↦ squarePeriods.weierstrassPExcept 0 (w / 2)) z :=
    ha.comp (f := fun w : ℂ ↦ w / 2) (x := z) (by fun_prop)
  unfold weightedSquareRegularPart
  fun_prop

lemma weightedSquareWeierstrass_decomposition {z : ℂ} (hz : z ≠ 0) :
    weightedSquareWeierstrass z = 1 / z + weightedSquareRegularPart z := by
  have hp := squarePeriods.weierstrassPExcept_add ⟨0, squareLattice.zero_mem⟩ (z / 2)
  change squarePeriods.weierstrassPExcept 0 (z / 2) +
    (1 / (z / 2 - 0) ^ 2 - 1 / (0 : ℂ) ^ 2) = wp (z / 2) at hp
  simp only [sub_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), div_zero] at hp
  unfold weightedSquareWeierstrass weightedSquareRegularPart
  rw [← hp]
  field_simp [hz]
  ring

lemma weightedSquareRegularPart_boundary_zero :
    unitSquareBoundaryIntegral weightedSquareRegularPart = 0 := by
  have hd : DifferentiableOn ℂ weightedSquareRegularPart
      ([[(-1 - I : ℂ).re, (1 + I : ℂ).re]] ×ℂ [[(-1 - I : ℂ).im, (1 + I : ℂ).im]]) := by
    intro z hz
    have hs : z ∈ unitComplexSquare := by
      have hr := hz.1
      have hi := hz.2
      simp at hr hi
      exact ⟨hr.1, hr.2, hi.1, hi.2⟩
    exact (analyticAt_weightedSquareRegularPart hs).differentiableAt.differentiableWithinAt
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn weightedSquareRegularPart
    (-1 - I) (1 + I) hd
  simpa [unitSquareBoundaryIntegral, sub_eq_add_neg, smul_eq_mul] using h

end SteklovLean.Costa
