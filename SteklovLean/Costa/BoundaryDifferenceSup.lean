module

public import SteklovLean.Costa.BoundaryDifferenceHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric

/-- A tangential difference quotient is bounded uniformly by a bound for the
actual derivative on the entire translated segment. -/
theorem costaGTBoundaryDifference_norm_le_of_derivative
    (f : ℝ → ℝ) (S J : Set ℝ) (M h : ℝ) (hh : h ≠ 0)
    (hstrip : ∀ x ∈ S, ∀ t ∈ closedBall (0:ℝ) |h|, x+t ∈ J)
    (hf : ∀ z ∈ J, DifferentiableAt ℝ f z)
    (hbound : ∀ z ∈ J, ‖deriv f z‖ ≤ M) :
    ∀ x ∈ S, ‖costaGTBoundaryDifference h f x‖ ≤ M := by
  intro x hx
  let G : ℝ → ℝ := fun t => f (x+t)
  have hd (t : ℝ) (ht : t ∈ closedBall (0:ℝ) |h|) : DifferentiableAt ℝ G t :=
    (hf (x+t) (hstrip x hx t ht)).comp t ((differentiableAt_const x).add differentiableAt_id)
  have hb (t : ℝ) (ht : t ∈ closedBall (0:ℝ) |h|) : ‖deriv G t‖ ≤ M := by
    have hhder := (hf (x+t) (hstrip x hx t ht)).hasDerivAt.comp t
      ((hasDerivAt_const t x).add (hasDerivAt_id t))
    have he : deriv G t = deriv f (x+t) := by
      convert hhder.deriv using 1 <;> simp [G,Function.comp_def]
    rw [he]
    exact hbound _ (hstrip x hx t ht)
  have hv := (convex_closedBall (0:ℝ) |h|).norm_image_sub_le_of_norm_deriv_le hd hb
    (mem_closedBall_self (abs_nonneg h)) (show h ∈ closedBall (0:ℝ) |h| by simp)
  have hhabs : |h| ≠ 0 := abs_ne_zero.mpr hh
  change ‖h⁻¹ * (f (x+h)-f x)‖ ≤ M
  rw [norm_mul,Real.norm_eq_abs,abs_inv]
  have hdiff : f (x+h)-f x = G h - G 0 := by simp [G]
  rw [hdiff]
  calc
    |h|⁻¹ * ‖G h - G 0‖ ≤ |h|⁻¹ * (M * |h|) :=
      mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hv) (inv_nonneg.mpr (abs_nonneg h))
    _ = M := by field_simp

/-- The boundary-data derivative quotient has a step-independent supremum
bound on the fixed inner segment. -/
theorem costaGTBoundaryDerivative_difference_norm_le
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (M h : ℝ) (hh : h ≠ 0) (hsmall : |h| ≤ 1/128)
    (hf : ∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ P.boundaryDerivative z)
    (hbound : ∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv P.boundaryDerivative z‖ ≤ M) :
    ∀ x ∈ Icc (-(1/64:ℝ)) (1/64), ‖costaGTBoundaryDifference h P.boundaryDerivative x‖ ≤ M := by
  apply costaGTBoundaryDifference_norm_le_of_derivative P.boundaryDerivative
    (Icc (-(1/64:ℝ)) (1/64)) (Ioo (-(1/32:ℝ)) (1/32)) M h hh ?_ hf hbound
  intro x hx t ht
  have ht' : |t| ≤ |h| := by simpa [mem_closedBall,Real.dist_eq] using ht
  have ht'' := abs_le.mp (ht'.trans hsmall)
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

/-- Uniform supremum and Hölder estimates for a boundary coefficient and its
first derivative. These are the two quotient factors appearing in the
new oblique boundary forcing. -/
theorem costaGTBoundaryCoefficient_differences_uniform
    (b : ℝ → ℝ) (M₁ M₂ L₁ L₂ α h : ℝ) (hh : h ≠ 0) (hsmall : |h| ≤ 1/128)
    (hb : ∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ b z)
    (hb' : ∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ (deriv b) z)
    (hm₁ : ∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv b z‖ ≤ M₁)
    (hm₂ : ∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv (deriv b) z‖ ≤ M₂)
    (hl₁ : ∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
      dist (deriv b x) (deriv b y) ≤ L₁ * dist x y ^ α)
    (hl₂ : ∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
      dist (deriv (deriv b) x) (deriv (deriv b) y) ≤ L₂ * dist x y ^ α) :
    (∀ x ∈ Icc (-(1/64:ℝ)) (1/64), ‖costaGTBoundaryDifference h b x‖ ≤ M₁) ∧
    (∀ x ∈ Icc (-(1/64:ℝ)) (1/64), ‖costaGTBoundaryDifference h (deriv b) x‖ ≤ M₂) ∧
    (∀ x ∈ Icc (-(1/64:ℝ)) (1/64), ∀ y ∈ Icc (-(1/64:ℝ)) (1/64),
      dist (costaGTBoundaryDifference h b x) (costaGTBoundaryDifference h b y) ≤ L₁ * dist x y ^ α) ∧
    ∀ x ∈ Icc (-(1/64:ℝ)) (1/64), ∀ y ∈ Icc (-(1/64:ℝ)) (1/64),
      dist (costaGTBoundaryDifference h (deriv b) x) (costaGTBoundaryDifference h (deriv b) y) ≤ L₂ * dist x y ^ α := by
  let S := Icc (-(1/64:ℝ)) (1/64)
  let J := Ioo (-(1/32:ℝ)) (1/32)
  have hstrip : ∀ x ∈ S, ∀ t ∈ closedBall (0:ℝ) |h|, x+t ∈ J := by
    intro x hx t ht
    have ht' : |t| ≤ |h| := by simpa [mem_closedBall,Real.dist_eq] using ht
    have ht'' := abs_le.mp (ht'.trans hsmall)
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  exact ⟨costaGTBoundaryDifference_norm_le_of_derivative b S J M₁ h hh hstrip hb hm₁,
    costaGTBoundaryDifference_norm_le_of_derivative (deriv b) S J M₂ h hh hstrip hb' hm₂,
    costaGTBoundaryDifference_holder_of_derivative b S J L₁ α h hh hstrip hb hl₁,
    costaGTBoundaryDifference_holder_of_derivative (deriv b) S J L₂ α h hh hstrip hb' hl₂⟩

end SteklovLean.Costa
