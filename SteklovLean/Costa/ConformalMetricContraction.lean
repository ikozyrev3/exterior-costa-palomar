module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import SteklovLean.Costa.IntrinsicCompleteness

@[expose] public section

/-! Exact bilinear contraction for the actual Costa pullback metric. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold Bundle
open scoped Manifold Bundle RealInnerProductSpace BigOperators

lemma conformal_two_dimensional_trace {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (b : OrthonormalBasis (Fin 2) ℝ V) (c : V ≃ₗ[ℝ] (Fin 2 → ℝ))
    (a : ℝ) (ha : 0 < a)
    (hm : ∀ v w, inner ℝ v w = a * (c v 0 * c w 0 + c v 1 * c w 1))
    (B : V →L[ℝ] V →L[ℝ] W) :
    ∑ i : Fin 2, B (b i) (b i) = a⁻¹ •
      (B (c.symm ![1, 0]) (c.symm ![1, 0]) + B (c.symm ![0, 1]) (c.symm ![0, 1])) := by
  let e0 := c.symm ![1, 0]
  let e1 := c.symm ![0, 1]
  have hvec (v : V) : v = c v 0 • e0 + c v 1 • e1 := by
    apply c.injective
    ext i
    fin_cases i <;> simp [e0, e1]
  obtain ⟨hsq, hx⟩ := SteklovLean.ConformalTwoDimensionalTrace.coordinate_sums b c a ha hm
  have h0 := hm (b 0) (b 0)
  have h1 := hm (b 1) (b 1)
  rw [b.inner_eq_one] at h0 h1
  have hs : (c (b 0) 0) ^ 2 + (c (b 1) 0) ^ 2 = a⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff ha.ne').mpr
    nlinarith [h0, h1, congrArg (fun x : ℝ ↦ a * x) hsq]
  have hsum : B (b 0) (b 0) + B (b 1) (b 1) =
      ((c (b 0) 0) ^ 2 + (c (b 1) 0) ^ 2) • B e0 e0 +
      (c (b 0) 0 * c (b 0) 1 + c (b 1) 0 * c (b 1) 1) • (B e0 e1 + B e1 e0) +
      ((c (b 0) 1) ^ 2 + (c (b 1) 1) ^ 2) • B e1 e1 := by
    conv_lhs => rw [hvec (b 0), hvec (b 1)]
    simp only [map_add, map_smul, add_apply, smul_apply]
    module
  rw [Fin.sum_univ_two, hsum, ← hsq, hs, hx, zero_smul, add_zero, ← smul_add]

def costaConformalMetricFactor (q : costaRegularTorusOpen) : ℝ :=
  dotProduct (saddleRealDifferential (Quotient.out (q : CostaParameterTorus)) 1)
    (saddleRealDifferential (Quotient.out (q : CostaParameterTorus)) 1)

lemma costaConformalMetricFactor_pos (q : costaRegularTorusOpen) :
    0 < costaConformalMetricFactor q :=
  costaRealDifferential_length_pos (costa_chart_center_regular q)

set_option backward.isDefEq.respectTransparency false in
lemma costa_pullback_bilinear_trace (q : costaRegularTorusOpen) :
    letI := costaIntrinsicRiemannianBundle
    ∀ (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) q))
      (B : TangentSpace 𝓘(ℝ, ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) q →L[ℝ] ℝ),
      ∑ i : Fin 2, B (b i) (b i) = (costaConformalMetricFactor q)⁻¹ *
        (B (1 : ℂ) (1 : ℂ) + B I I) := by
  let := costaIntrinsicRiemannianBundle
  intro b B
  let c : TangentSpace 𝓘(ℝ, ℂ) q ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![Complex.re v, Complex.im v]
      invFun := fun v ↦ (v 0 : ℂ) + I * (v 1 : ℂ)
      left_inv := by intro v; apply Complex.ext <;> simp
      right_inv := by intro v; ext i; fin_cases i <;> simp
      map_add' := by intro v w; ext i; fin_cases i <;> rfl
      map_smul' := by
        intro a v
        ext i
        fin_cases i
        · change Complex.re (a • (show ℂ from v)) = a * Complex.re v
          simp only [Complex.smul_re, smul_eq_mul]
        · change Complex.im (a • (show ℂ from v)) = a * Complex.im v
          simp only [Complex.smul_im, smul_eq_mul] }
  have hm (v w : TangentSpace 𝓘(ℝ, ℂ) q) :
      inner ℝ v w = costaConformalMetricFactor q * (c v 0 * c w 0 + c v 1 * c w 1) :=
    pullbackInner_costaTorus q v w
  have h := conformal_two_dimensional_trace b c _ (costaConformalMetricFactor_pos q) hm B
  simpa [c, smul_eq_mul] using h


end SteklovLean.Costa
