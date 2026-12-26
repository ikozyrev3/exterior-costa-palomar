module

public import SteklovLean.Costa.CircleDerivativeCoefficients
public import SteklovLean.Costa.PlanarCosineExpansion

@[expose] public section

/-! # Growth bounds for the article's planar cosine coefficients -/
noncomputable section
namespace SteklovLean.Costa
open AddCircle

/-- A pointwise linear bound on a circle gives the corresponding bound on
every actual cosine Fourier coefficient. -/
lemma abs_planarCosineCoefficient_le {f : ℂ → ℝ} {r C : ℝ} {n : ℕ}
    (hcont : Continuous (fun x : AddCircle (1 : ℝ) ↦ f (planeCirclePoint r x)))
    (hbound : ∀ x, |f (planeCirclePoint r x)| ≤ C * r) :
    |planarCosineCoefficient f r n| ≤ 2 * C * r := by
  let g : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun x ↦ (f (planeCirclePoint r x) : ℂ), Complex.continuous_ofReal.comp hcont⟩
  have hgpoint : ∀ x, ‖g x‖ ≤ C * r := by
    intro x
    simpa [g, Complex.norm_real] using hbound x
  have hgnorm : ‖g‖ ≤ C * r := g.norm_le_of_nonempty.mpr hgpoint
  have hcoeff := norm_circle_fourierCoeff_le g (n : ℤ)
  unfold planarCosineCoefficient
  calc
    |2 * (fourierCoeff (fun x ↦ (f (planeCirclePoint r x) : ℂ)) (n : ℤ)).re|
        ≤ 2 * ‖fourierCoeff g (n : ℤ)‖ := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ ≤ 2 * ‖g‖ := mul_le_mul_of_nonneg_left hcoeff (by norm_num)
    _ ≤ 2 * (C * r) := mul_le_mul_of_nonneg_left hgnorm (by norm_num)
    _ = 2 * C * r := by ring


/-- The article's planar linear-growth bound gives the coefficient bound
`|u_n(r)| ≤ 2 C r` used in both exterior limiting arguments. -/
lemma abs_planarCosineCoefficient_le_of_linear_growth {f : ℂ → ℝ} {r C : ℝ} {n : ℕ}
    (hr : 0 ≤ r)
    (hcont : Continuous (fun x : AddCircle (1 : ℝ) ↦ f (planeCirclePoint r x)))
    (hbound : ∀ z, |f z| ≤ C * ‖z‖) :
    |planarCosineCoefficient f r n| ≤ 2 * C * r := by
  apply abs_planarCosineCoefficient_le hcont
  intro x
  calc
    |f (planeCirclePoint r x)| ≤ C * ‖planeCirclePoint r x‖ := hbound _
    _ = C * r := by rw [norm_planeCirclePoint, abs_of_nonneg hr]

end SteklovLean.Costa
