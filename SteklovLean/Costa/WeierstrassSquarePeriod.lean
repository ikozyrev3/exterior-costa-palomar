module

public import SteklovLean.Costa.WeierstrassSquareContour
public import SteklovLean.Costa.WeierstrassStripPeriods
public import SteklovLean.Costa.WeierstrassSymmetry

@[expose] public section

/-! Compute the actual symmetric horizontal period using the square contour. -/
noncomputable section
namespace SteklovLean.Costa
open Complex MeasureTheory Set
open scoped Interval

lemma wp_square_side_identities (t : ℝ) :
    wp (((t : ℂ) + I) / 2) = wp (((t : ℂ) - I) / 2) ∧
    wp ((1 + (t : ℂ) * I) / 2) = -wp (((t : ℂ) - I) / 2) ∧
    wp ((-1 + (t : ℂ) * I) / 2) = -wp (((t : ℂ) - I) / 2) := by
  have ht := wp_periodic ⟨I, squarePeriods.ω₂_mem_lattice⟩ (((t : ℂ) - I) / 2)
  have hr := wp_I_mul (((t : ℂ) - I) / 2)
  have hl := wp_periodic ⟨1, squarePeriods.ω₁_mem_lattice⟩ ((-1 + (t : ℂ) * I) / 2)
  have et : ((t : ℂ) - I) / 2 + I = ((t : ℂ) + I) / 2 := by ring
  have er : I * (((t : ℂ) - I) / 2) = (1 + (t : ℂ) * I) / 2 := by
    ring_nf; simp [I_sq]; ring
  have el : (-1 + (t : ℂ) * I) / 2 + 1 = (1 + (t : ℂ) * I) / 2 := by ring
  change wp ((((t : ℂ) - I) / 2) + I) = _ at ht
  change wp (((-1 + (t : ℂ) * I) / 2) + 1) = _ at hl
  rw [et] at ht
  rw [er] at hr
  rw [el] at hl
  exact ⟨ht, hr, hl.symm.trans hr⟩

lemma continuous_wp_lower_square_side :
    Continuous (fun t : ℝ ↦ wp (((t : ℂ) - I) / 2)) := by
  have hc : Continuous (fun t : ℝ ↦ wp (((t : ℂ) + I) / 2)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hn : ((t : ℂ) + I) / 2 ∉ squareLattice := by
      apply not_mem_squareLattice_of_im_between <;> norm_num [Complex.div_im]
    exact (squarePeriods.analyticOnNhd_weierstrassP _ hn).continuousAt.comp
      (f := fun t : ℝ ↦ ((t : ℂ) + I) / 2) (x := t) (by fun_prop)
  have he : (fun t : ℝ ↦ wp (((t : ℂ) - I) / 2)) =
      (fun t : ℝ ↦ wp (((t : ℂ) + I) / 2)) := by
    funext t
    exact (wp_square_side_identities t).1.symm
  rw [he]
  exact hc

lemma weightedSquare_boundary_eq_lower_integral :
    unitSquareBoundaryIntegral weightedSquareWeierstrass =
      -I * (∫ t : ℝ in (-1 : ℝ)..1, wp (((t : ℂ) - I) / 2)) := by
  let b : ℝ → ℂ := fun t ↦ wp (((t : ℂ) - I) / 2)
  have hc : Continuous b := continuous_wp_lower_square_side
  have hb : IntervalIntegrable (fun t : ℝ ↦ weightedSquareWeierstrass ((t : ℂ) - I)) volume (-1) 1 :=
    (show Continuous (fun t : ℝ ↦ ((t : ℂ) - I) / 4 * b t) by fun_prop).intervalIntegrable _ _
  have ht : IntervalIntegrable (fun t : ℝ ↦ weightedSquareWeierstrass ((t : ℂ) + I)) volume (-1) 1 := by
    have he : (fun t : ℝ ↦ weightedSquareWeierstrass ((t : ℂ) + I)) =
        fun t : ℝ ↦ ((t : ℂ) + I) / 4 * b t := by
      funext t; exact congrArg (((t : ℂ) + I) / 4 * ·) (wp_square_side_identities t).1
    rw [he]
    exact (show Continuous (fun t : ℝ ↦ ((t : ℂ) + I) / 4 * b t) by fun_prop).intervalIntegrable _ _
  have hr : IntervalIntegrable (fun t : ℝ ↦ weightedSquareWeierstrass (1 + (t : ℂ) * I)) volume (-1) 1 := by
    have he : (fun t : ℝ ↦ weightedSquareWeierstrass (1 + (t : ℂ) * I)) =
        fun t : ℝ ↦ (1 + (t : ℂ) * I) / 4 * -b t := by
      funext t; exact congrArg ((1 + (t : ℂ) * I) / 4 * ·) (wp_square_side_identities t).2.1
    rw [he]
    exact (show Continuous (fun t : ℝ ↦ (1 + (t : ℂ) * I) / 4 * -b t) by fun_prop).intervalIntegrable _ _
  have hl : IntervalIntegrable (fun t : ℝ ↦ weightedSquareWeierstrass (-1 + (t : ℂ) * I)) volume (-1) 1 := by
    have he : (fun t : ℝ ↦ weightedSquareWeierstrass (-1 + (t : ℂ) * I)) =
        fun t : ℝ ↦ (-1 + (t : ℂ) * I) / 4 * -b t := by
      funext t; exact congrArg ((-1 + (t : ℂ) * I) / 4 * ·) (wp_square_side_identities t).2.2
    rw [he]
    exact (show Continuous (fun t : ℝ ↦ (-1 + (t : ℂ) * I) / 4 * -b t) by fun_prop).intervalIntegrable _ _
  unfold unitSquareBoundaryIntegral
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hb ht,
    ← intervalIntegral.integral_add (hb.sub ht) (hr.const_mul I),
    ← intervalIntegral.integral_sub ((hb.sub ht).add (hr.const_mul I)) (hl.const_mul I),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [weightedSquareWeierstrass, (wp_square_side_identities t).1,
    (wp_square_side_identities t).2.1, (wp_square_side_identities t).2.2]
  ring

lemma integral_wp_lower_square_side :
    (∫ t : ℝ in (-1 : ℝ)..1, wp (((t : ℂ) - I) / 2)) = -2 * Real.pi := by
  have h := weightedSquareWeierstrass_boundary_integral
  rw [weightedSquare_boundary_eq_lower_integral] at h
  have hh := congrArg (fun z : ℂ ↦ I * z) h
  simp only [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul] at hh
  rw [hh]
  ring_nf
  simp

lemma wpHorizontalPeriod_half : wpHorizontalPeriod (1 / 2) = -Real.pi := by
  let f : ℝ → ℂ := fun x ↦ wp ((x : ℂ) + (1 / 2 : ℂ) * I)
  have hp : Function.Periodic f 1 := by
    intro x
    have h := wp_periodic ⟨1, squarePeriods.ω₁_mem_lattice⟩
      ((x : ℂ) + (1 / 2 : ℂ) * I)
    convert! h using 1
    simp only [f, Complex.ofReal_add, Complex.ofReal_one]
    congr 1
    ring
  have hshift := hp.intervalIntegral_add_eq (-1 / 2) 0
  have hs : (∫ x : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x) = wpHorizontalPeriod (1 / 2) := by
    convert! hshift using 1 <;> norm_num [wpHorizontalPeriod, f]
  have hscale := intervalIntegral.integral_comp_div (a := (-1 : ℝ)) (b := (1 : ℝ))
    f (by norm_num : (2 : ℝ) ≠ 0)
  have he : (fun t : ℝ ↦ wp (((t : ℂ) - I) / 2)) = fun t : ℝ ↦ f (t / 2) := by
    funext t
    rw [← (wp_square_side_identities t).1]
    dsimp only [f]
    congr 1
    push_cast
    ring
  have h := integral_wp_lower_square_side
  rw [he, hscale, hs] at h
  change (2 : ℂ) * wpHorizontalPeriod (1 / 2) = -2 * Real.pi at h
  linear_combination h / 2


end SteklovLean.Costa
