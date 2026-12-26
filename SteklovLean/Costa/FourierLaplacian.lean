module

public import SteklovLean.Costa.CompactJacobiOperator
public import SteklovLean.Costa.InnerLaplacianProduct
public import SteklovLean.Costa.SquareTorusHaarFourier

@[expose] public section

/-! Actual complex-plane Laplacian of the Costa Fourier characters. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold Laplacian InnerProductSpace MeasureTheory
open scoped ContDiff Topology

lemma fderiv_exp_realLinear (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    fderiv ℝ (fun w ↦ Complex.exp (L w)) z = Complex.exp (L z) • L :=
  L.hasFDerivAt.cexp.fderiv

lemma second_direction_exp_realLinear (L : ℂ →L[ℝ] ℂ) (v z : ℂ) :
    fderiv ℝ (fun w ↦ fderiv ℝ (fun a ↦ Complex.exp (L a)) w v) z v =
      (L v) ^ 2 * Complex.exp (L z) := by
  simp only [fderiv_exp_realLinear, smul_apply, smul_eq_mul]
  have h := (L.hasFDerivAt (x := z)).cexp.mul_const (L v)
  have hv := congrArg (fun D : ℂ →L[ℝ] ℂ ↦ D v) h.fderiv
  simpa [ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul, pow_two, mul_comm, mul_left_comm, mul_assoc] using! hv

lemma laplacian_exp_realLinear (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    laplacian (fun w ↦ Complex.exp (L w)) z =
      ((L 1) ^ 2 + (L I) ^ 2) * Complex.exp (L z) := by
  have hc : ContDiff ℝ 2 (fun w ↦ Complex.exp (L w)) := L.contDiff.cexp
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [← c2_second_direction_readout hc.contDiffAt 1,
    ← c2_second_direction_readout hc.contDiffAt I,
    second_direction_exp_realLinear, second_direction_exp_realLinear]
  ring

def costaFourierPhase (n : Fin 2 → ℤ) : ℂ →L[ℝ] ℂ :=
  (2 * Real.pi * I) • (Complex.ofRealCLM.comp
    ((n 0 : ℝ) • Complex.reCLM + (n 1 : ℝ) • Complex.imCLM))

lemma costaComplexFourierCharacter_cover_exp (n : Fin 2 → ℤ) :
    (costaComplexFourierCharacter n ∘ costaTorusProjection) =
      fun z ↦ Complex.exp (costaFourierPhase n z) := by
  funext z
  rw [Function.comp_apply, costaComplexFourierCharacter_lift, ← Complex.exp_add]
  congr 1
  simp [costaFourierPhase]
  ring

lemma contDiff_costaComplexFourierCharacter_cover (n : Fin 2 → ℤ) :
    ContDiff ℝ ∞ (costaComplexFourierCharacter n ∘ costaTorusProjection) := by
  rw [costaComplexFourierCharacter_cover_exp]
  exact (costaFourierPhase n).contDiff.cexp

def costaFourierLaplacianEigenvalue (n : Fin 2 → ℤ) : ℝ :=
  (2 * Real.pi) ^ 2 * ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2)

lemma costaFourierLaplacianEigenvalue_nonneg (n : Fin 2 → ℤ) :
    0 ≤ costaFourierLaplacianEigenvalue n := by
  unfold costaFourierLaplacianEigenvalue
  positivity

lemma laplacian_costaComplexFourierCharacter_cover (n : Fin 2 → ℤ) (z : ℂ) :
    laplacian (costaComplexFourierCharacter n ∘ costaTorusProjection) z =
      -(costaFourierLaplacianEigenvalue n : ℂ) *
        costaComplexFourierCharacter n (costaTorusProjection z) := by
  rw [costaComplexFourierCharacter_cover_exp, laplacian_exp_realLinear]
  have he := congrFun (costaComplexFourierCharacter_cover_exp n) z
  rw [Function.comp_apply] at he
  rw [he]
  congr 1
  simp [costaFourierPhase, costaFourierLaplacianEigenvalue,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
  ring_nf
  simp [I_sq]
  ring

lemma contMDiff_costaComplexFourierCharacter (n : Fin 2 → ℤ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (costaComplexFourierCharacter n) := by
  intro q
  apply contMDiffAt_iff.mpr
  refine ⟨(costaComplexFourierCharacter n).continuous.continuousAt, ?_⟩
  have h := (contDiff_costaComplexFourierCharacter_cover n).contDiffAt
    (x := Quotient.out q)
  apply ContDiffAt.contDiffWithinAt
  convert! h using 1
  · funext w
    change costaComplexFourierCharacter n ((costaTorusChart q).symm w) = _
    rw [costaTorusChart_symm]
    rfl
  · exact costaTorusChart_apply q

def costaCompactFourierCosine (n : Fin 2 → ℤ) : costaCompactC2ScalarDomain :=
  ⟨fun q ↦ (costaComplexFourierCharacter n q).re,
    (Complex.reCLM.contMDiff.comp (contMDiff_costaComplexFourierCharacter n)).of_le
      (by norm_num)⟩

def costaCompactFourierSine (n : Fin 2 → ℤ) : costaCompactC2ScalarDomain :=
  ⟨fun q ↦ (costaComplexFourierCharacter n q).im,
    (Complex.imCLM.contMDiff.comp (contMDiff_costaComplexFourierCharacter n)).of_le
      (by norm_num)⟩

lemma costaCompactScalarLaplacian_fourierCosine (n : Fin 2 → ℤ) (q : CostaParameterTorus) :
    costaCompactScalarLaplacian (costaCompactFourierCosine n) q =
      -costaFourierLaplacianEigenvalue n * (costaCompactFourierCosine n).val q := by
  change laplacian (Complex.reCLM ∘
    (costaComplexFourierCharacter n ∘ costaTorusProjection)) (Quotient.out q) = _
  rw [((contDiff_costaComplexFourierCharacter_cover n).of_le
    (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt.laplacian_CLM_comp_left,
    Function.comp_apply, laplacian_costaComplexFourierCharacter_cover]
  simp [costaCompactFourierCosine, costaTorusProjection, Quotient.out_eq]

lemma costaCompactScalarLaplacian_fourierSine (n : Fin 2 → ℤ) (q : CostaParameterTorus) :
    costaCompactScalarLaplacian (costaCompactFourierSine n) q =
      -costaFourierLaplacianEigenvalue n * (costaCompactFourierSine n).val q := by
  change laplacian (Complex.imCLM ∘
    (costaComplexFourierCharacter n ∘ costaTorusProjection)) (Quotient.out q) = _
  rw [((contDiff_costaComplexFourierCharacter_cover n).of_le
    (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt.laplacian_CLM_comp_left,
    Function.comp_apply, laplacian_costaComplexFourierCharacter_cover]
  simp [costaCompactFourierSine, costaTorusProjection, Quotient.out_eq]


end SteklovLean.Costa
