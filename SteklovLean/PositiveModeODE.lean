module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import SteklovLean.Indicial

@[expose] public section

/-! Classification on the genuine open positive half-line, anchored strictly inside it.
No regularity at zero or equation at negative times is required. -/

open Set MeasureTheory
noncomputable section
namespace SteklovLean.PositiveModeODE

/-- Integrating factors on the connected positive half-line. -/
theorem two_mul_eq_comb {c : ℝ} {u : ℝ → ℝ}
    (hd1 : ∀ t, 0 < t → HasDerivAt u (deriv u t) t)
    (hd2 : ∀ t, 0 < t → HasDerivAt (deriv u) (c ^ 2 * u t) t)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    2 * c * u t =
      (deriv u a + c * u a) * Real.exp (-c * a) * Real.exp (c * t) -
      (deriv u a - c * u a) * Real.exp (c * a) * Real.exp (-c * t) := by
  have hv : ∀ s, 0 < s → HasDerivAt (fun r ↦ (deriv u r + c * u r) * Real.exp (-c * r)) 0 s := by
    intro s hs
    have h3 := Indicial.hasDerivAt_exp_mul (-c) s
    have h4 := ((hd2 s hs).add ((hd1 s hs).const_mul c)).mul h3
    have hzero : (c ^ 2 * u s + c * deriv u s) * Real.exp (-c * s)
        + (deriv u + fun y ↦ c * u y) s * (-c * Real.exp (-c * s)) = 0 := by
      simp only [Pi.add_apply]
      ring
    rwa [hzero] at h4
  have hw : ∀ s, 0 < s → HasDerivAt (fun r ↦ (deriv u r - c * u r) * Real.exp (c * r)) 0 s := by
    intro s hs
    have h3 := Indicial.hasDerivAt_exp_mul c s
    have h4 := ((hd2 s hs).sub ((hd1 s hs).const_mul c)).mul h3
    have hzero : (c ^ 2 * u s - c * deriv u s) * Real.exp (c * s)
        + (deriv u - fun y ↦ c * u y) s * (c * Real.exp (c * s)) = 0 := by
      simp only [Pi.sub_apply]
      ring
    rwa [hzero] at h4
  have hvconst : (deriv u t + c * u t) * Real.exp (-c * t)
      = (deriv u a + c * u a) * Real.exp (-c * a) :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun s hs ↦ (hv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hv s hs).deriv) ht ha
  have hwconst : (deriv u t - c * u t) * Real.exp (c * t)
      = (deriv u a - c * u a) * Real.exp (c * a) :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun s hs ↦ (hw s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hw s hs).deriv) ht ha
  have hexp : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
    rw [← Real.exp_add]
    simp
  have e1 : deriv u t + c * u t = (deriv u a + c * u a) * Real.exp (-c * a) * Real.exp (c * t) := by
    have h := congrArg (fun x : ℝ ↦ x * Real.exp (c * t)) hvconst
    rw [mul_assoc, hexp, mul_one] at h
    linarith
  have e2 : deriv u t - c * u t = (deriv u a - c * u a) * Real.exp (c * a) * Real.exp (-c * t) := by
    have h := congrArg (fun x : ℝ ↦ x * Real.exp (-c * t)) hwconst
    rw [mul_assoc, mul_comm (Real.exp (c * t)), hexp, mul_one] at h
    linarith
  linarith


/-- Every nonzero real root gives an actual exponential representation on the tail. -/
theorem exists_comb {c : ℝ} (hc : c ≠ 0) {u : ℝ → ℝ}
    (hd1 : ∀ t, 0 < t → HasDerivAt u (deriv u t) t)
    (hd2 : ∀ t, 0 < t → HasDerivAt (deriv u) (c ^ 2 * u t) t) :
    ∃ A B : ℝ, ∀ t, 0 < t →
      u t = A * Real.exp (c * t) + B * Real.exp (-c * t) := by
  refine ⟨(deriv u 1 + c * u 1) * Real.exp (-c * 1) / (2 * c),
    -((deriv u 1 - c * u 1) * Real.exp (c * 1)) / (2 * c), ?_⟩
  intro t ht
  have h := two_mul_eq_comb hd1 hd2 (a := 1) (by norm_num) ht
  have hne : (2 : ℝ) * c ≠ 0 := mul_ne_zero (by norm_num) hc
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne]
  linear_combination h


end SteklovLean.PositiveModeODE


