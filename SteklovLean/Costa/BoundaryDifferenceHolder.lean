module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.BoundaryTangentialDifference

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped Topology

/-- A tangential difference quotient inherits a uniform Hölder estimate from
the actual derivative, provided the whole translated strip stays in its
domain. The bound is independent of the nonzero step. -/
theorem costaGTBoundaryDifference_holder_of_derivative
    (f : ℝ → ℝ) (S J : Set ℝ) (L α h : ℝ) (hh : h ≠ 0)
    (hstrip : ∀ x ∈ S, ∀ t ∈ closedBall (0:ℝ) |h|, x+t ∈ J)
    (hf : ∀ z ∈ J, DifferentiableAt ℝ f z)
    (hholder : ∀ x ∈ J, ∀ y ∈ J,
      dist (deriv f x) (deriv f y) ≤ L * dist x y ^ α) :
    ∀ x ∈ S, ∀ y ∈ S,
      dist (costaGTBoundaryDifference h f x) (costaGTBoundaryDifference h f y) ≤
        L * dist x y ^ α := by
  intro x hx y hy
  let G : ℝ → ℝ := fun t => f (x+t) - f (y+t)
  have hdiff (t : ℝ) (ht : t ∈ closedBall (0:ℝ) |h|) : DifferentiableAt ℝ G t := by
    dsimp [G]
    exact ((hf (x+t) (hstrip x hx t ht)).comp t (differentiableAt_const x |>.add differentiableAt_id)).sub
      ((hf (y+t) (hstrip y hy t ht)).comp t (differentiableAt_const y |>.add differentiableAt_id))
  have hbound (t : ℝ) (ht : t ∈ closedBall (0:ℝ) |h|) :
      ‖deriv G t‖ ≤ L * dist x y ^ α := by
    have h1 := (hf (x+t) (hstrip x hx t ht)).hasDerivAt.comp t
      ((hasDerivAt_const t x).add (hasDerivAt_id t))
    have h2 := (hf (y+t) (hstrip y hy t ht)).hasDerivAt.comp t
      ((hasDerivAt_const t y).add (hasDerivAt_id t))
    have hG : deriv G t = deriv f (x+t) - deriv f (y+t) := by
      have hd := h1.sub h2
      convert hd.deriv using 1 <;> simp [G,Function.comp_def]
      congr 1
    rw [hG, ← dist_eq_norm]
    simpa only [dist_add_right] using hholder (x+t) (hstrip x hx t ht) (y+t) (hstrip y hy t ht)
  have hv := (convex_closedBall (0:ℝ) |h|).norm_image_sub_le_of_norm_deriv_le hdiff hbound
    (mem_closedBall_self (abs_nonneg h)) (show h ∈ closedBall (0:ℝ) |h| by simp)
  have hid : (f (x+h)-f x) - (f (y+h)-f y) = G h - G 0 := by simp only [G,add_zero]; ring
  have hhabs : |h| ≠ 0 := abs_ne_zero.mpr hh
  rw [dist_eq_norm]
  change ‖h⁻¹ * (f (x+h)-f x) - h⁻¹ * (f (y+h)-f y)‖ ≤ _
  rw [← mul_sub,hid,norm_mul,Real.norm_eq_abs,abs_inv,← Real.norm_eq_abs]
  calc
    |h|⁻¹ * ‖G h - G 0‖ ≤ |h|⁻¹ * ((L * dist x y ^ α) * |h|) :=
      mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hv) (inv_nonneg.mpr (abs_nonneg h))
    _ = L * dist x y ^ α := by field_simp

/-- The quotient of the supplied boundary-data derivative has a uniform
Hölder bound on the fixed inner segment when that derivative has a Hölder
first derivative on the outer segment. -/
theorem costaGTBoundaryDerivative_difference_holder
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (L α h : ℝ) (hh : h ≠ 0) (hsmall : |h| ≤ 1/128)
    (hf : ∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ P.boundaryDerivative z)
    (hholder : ∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
      dist (deriv P.boundaryDerivative x) (deriv P.boundaryDerivative y) ≤ L * dist x y ^ α) :
    ∀ x ∈ Icc (-(1/64:ℝ)) (1/64), ∀ y ∈ Icc (-(1/64:ℝ)) (1/64),
      dist (costaGTBoundaryDifference h P.boundaryDerivative x)
        (costaGTBoundaryDifference h P.boundaryDerivative y) ≤ L * dist x y ^ α := by
  apply costaGTBoundaryDifference_holder_of_derivative P.boundaryDerivative
    (Icc (-(1/64:ℝ)) (1/64)) (Ioo (-(1/32:ℝ)) (1/32)) L α h hh ?_ hf hholder
  intro x hx t ht
  have ht' : |t| ≤ |h| := by simpa [mem_closedBall,Real.dist_eq] using ht
  have ht'' := abs_le.mp (ht'.trans hsmall)
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

end SteklovLean.Costa
