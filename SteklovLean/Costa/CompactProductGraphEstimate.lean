module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import SteklovLean.Costa.HaarLaplacianRealization

@[expose] public section

/-! Actual C2 multiplication and gradient estimates from the genuine
Costa flat Green identity, preparing closed-domain potential bootstrap. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold MeasureTheory InnerProductSpace Laplacian
open scoped Topology ContDiff RealInnerProductSpace

def costaCompactScalarMultiply (w : costaCompactC2ScalarDomain) :
    costaCompactC2ScalarDomain →ₗ[ℝ] costaCompactC2ScalarDomain where
  toFun u := ⟨fun q ↦ w.val q * u.val q, w.property.mul u.property⟩
  map_add' u v := by apply Subtype.ext; funext q; exact mul_add _ _ _
  map_smul' c u := by apply Subtype.ext; funext q; simp only [RingHom.id_apply]; change _ * (c * _) = c * (_ * _); ring

lemma costaCompactScalarLaplacian_multiply (w u : costaCompactC2ScalarDomain)
    (q : CostaParameterTorus) :
    costaCompactScalarLaplacian (costaCompactScalarMultiply w u) q =
      costaCompactScalarLaplacian w q * u.val q +
      2 * (costaCompactScalarDirectionalDerivative w.val 1 q *
        costaCompactScalarDirectionalDerivative u.val 1 q +
        costaCompactScalarDirectionalDerivative w.val I q *
          costaCompactScalarDirectionalDerivative u.val I q) +
      w.val q * costaCompactScalarLaplacian u q := by
  have h := complex_inner_laplacian_product (contDiffAt_costaCompactC2Cover w (Quotient.out q))
    (contDiffAt_costaCompactC2Cover u (Quotient.out q))
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm, Function.comp_apply, costaCompactScalarLaplacian,
    costaCompactScalarMultiply, costaCompactScalarDirectionalDerivative,
    costaTorusProjection, Quotient.out_eq] using! h

def costaCompactDirectionalDerivativeContinuous (u : costaCompactC2ScalarDomain) (v : ℂ) :
    C(CostaParameterTorus, ℝ) :=
  ⟨costaCompactScalarDirectionalDerivative u.val v,
    continuous_costaCompactScalarDirectionalDerivative u.val (u.property.of_le (by norm_num)) v⟩

def costaCompactDirectionalDerivativeHaarL2 (u : costaCompactC2ScalarDomain) (v : ℂ) :
    CostaTorusHaarL2 := costaContinuousToHaarL2 (costaCompactDirectionalDerivativeContinuous u v)

lemma costaCompactDirectionalDerivativeHaarL2_norm_sq (u : costaCompactC2ScalarDomain) (v : ℂ) :
    ‖costaCompactDirectionalDerivativeHaarL2 u v‖ ^ 2 =
      ∫ q, costaCompactScalarDirectionalDerivative u.val v q *
        costaCompactScalarDirectionalDerivative u.val v q ∂costaTorusHaarProbability := by
  rw [← real_inner_self_eq_norm_sq]
  exact costaContinuousToHaarL2_inner (costaCompactDirectionalDerivativeContinuous u v)
    (costaCompactDirectionalDerivativeContinuous u v)

lemma costaCompactDirectionalDerivativeHaarL2_energy (u : costaCompactC2ScalarDomain) :
    ‖costaCompactDirectionalDerivativeHaarL2 u 1‖ ^ 2 +
      ‖costaCompactDirectionalDerivativeHaarL2 u I‖ ^ 2 =
      -inner ℝ (costaCompactC2ToHaarL2 u) (costaCompactLaplacianHaarL2Operator u) := by
  have hInt (v : ℂ) : Integrable (fun q ↦
      costaCompactScalarDirectionalDerivative u.val v q *
        costaCompactScalarDirectionalDerivative u.val v q) costaTorusHaarProbability :=
    integrable_costaCompactContinuous
      ((costaCompactDirectionalDerivativeContinuous u v).continuous.mul
        (costaCompactDirectionalDerivativeContinuous u v).continuous)
  rw [costaCompactDirectionalDerivativeHaarL2_norm_sq,
    costaCompactDirectionalDerivativeHaarL2_norm_sq, ← integral_add (hInt 1) (hInt I)]
  have hG := integral_costaCompactScalarLaplacian_green u u
  have hC := costaContinuousToHaarL2_inner (costaCompactC2ContinuousInclusion u)
    (costaCompactLaplacianContinuousOperator u)
  change inner ℝ (costaCompactC2ToHaarL2 u) (costaCompactLaplacianHaarL2Operator u) =
    ∫ q, u.val q * costaCompactScalarLaplacian u q ∂costaTorusHaarProbability at hC
  rw [hC]
  linarith

lemma costaCompactDirectionalDerivativeHaarL2_norm_bound (u : costaCompactC2ScalarDomain)
    (v : ℂ) (hv : v = 1 ∨ v = I) :
    ‖costaCompactDirectionalDerivativeHaarL2 u v‖ ≤
      ‖costaCompactC2ToHaarL2 u‖ + ‖costaCompactLaplacianHaarL2Operator u‖ := by
  have hE := costaCompactDirectionalDerivativeHaarL2_energy u
  have hC := norm_inner_le_norm (𝕜 := ℝ) (costaCompactC2ToHaarL2 u)
    (costaCompactLaplacianHaarL2Operator u)
  have h1 : -inner ℝ (costaCompactC2ToHaarL2 u) (costaCompactLaplacianHaarL2Operator u) ≤
      ‖costaCompactC2ToHaarL2 u‖ * ‖costaCompactLaplacianHaarL2Operator u‖ :=
    (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using hC)
  have hsq : ‖costaCompactDirectionalDerivativeHaarL2 u v‖ ^ 2 ≤
      (‖costaCompactC2ToHaarL2 u‖ + ‖costaCompactLaplacianHaarL2Operator u‖) ^ 2 := by
    rcases hv with rfl | rfl <;>
      nlinarith [sq_nonneg ‖costaCompactDirectionalDerivativeHaarL2 u 1‖,
        sq_nonneg ‖costaCompactDirectionalDerivativeHaarL2 u I‖,
        sq_nonneg (‖costaCompactC2ToHaarL2 u‖ - ‖costaCompactLaplacianHaarL2Operator u‖),
        mul_nonneg (norm_nonneg (costaCompactC2ToHaarL2 u))
          (norm_nonneg (costaCompactLaplacianHaarL2Operator u))]
  exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

def costaCompactPotentialScalar : costaCompactC2ScalarDomain :=
  ⟨costaCompactifiedPotential, contMDiff_costaCompactifiedPotential.of_le (by norm_num)⟩

lemma costaContinuousToHaarL2_mul_norm_bound (w u : C(CostaParameterTorus, ℝ)) :
    ‖costaContinuousToHaarL2 (w * u)‖ ≤ ‖w‖ * ‖costaContinuousToHaarL2 u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [costaContinuousToHaarL2_coeFn (w * u), costaContinuousToHaarL2_coeFn u] with q hwu hu
  rw [hwu, hu, ContinuousMap.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (w.norm_coe_le_norm q) (norm_nonneg _)

lemma costaCompactLaplacianHaarL2Operator_multiply (w u : costaCompactC2ScalarDomain) :
    costaCompactLaplacianHaarL2Operator (costaCompactScalarMultiply w u) =
      costaContinuousToHaarL2
        (costaCompactLaplacianContinuousOperator w * costaCompactC2ContinuousInclusion u) +
      (2 : ℝ) • (costaContinuousToHaarL2
        (costaCompactDirectionalDerivativeContinuous w 1 * costaCompactDirectionalDerivativeContinuous u 1) +
        costaContinuousToHaarL2
          (costaCompactDirectionalDerivativeContinuous w I * costaCompactDirectionalDerivativeContinuous u I)) +
      costaContinuousToHaarL2
        (costaCompactC2ContinuousInclusion w * costaCompactLaplacianContinuousOperator u) := by
  have he : costaCompactLaplacianContinuousOperator (costaCompactScalarMultiply w u) =
      costaCompactLaplacianContinuousOperator w * costaCompactC2ContinuousInclusion u +
      (2 : ℝ) • (costaCompactDirectionalDerivativeContinuous w 1 * costaCompactDirectionalDerivativeContinuous u 1 +
        costaCompactDirectionalDerivativeContinuous w I * costaCompactDirectionalDerivativeContinuous u I) +
      costaCompactC2ContinuousInclusion w * costaCompactLaplacianContinuousOperator u := by
    ext q
    exact costaCompactScalarLaplacian_multiply w u q
  change costaContinuousToHaarL2
    (costaCompactLaplacianContinuousOperator (costaCompactScalarMultiply w u)) = _
  rw [he, map_add, map_add, map_smul, map_add]

def costaCompactScalarMultiplyGraphBound (w : costaCompactC2ScalarDomain) : ℝ :=
  ‖costaCompactC2ContinuousInclusion w‖ + ‖costaCompactLaplacianContinuousOperator w‖ +
    2 * (‖costaCompactDirectionalDerivativeContinuous w 1‖ + ‖costaCompactDirectionalDerivativeContinuous w I‖)

lemma costaCompactScalarMultiplyGraphBound_nonneg (w : costaCompactC2ScalarDomain) :
    0 ≤ costaCompactScalarMultiplyGraphBound w := by
  unfold costaCompactScalarMultiplyGraphBound
  positivity

lemma costaCompactScalarMultiply_laplacian_norm_bound (w u : costaCompactC2ScalarDomain) :
    ‖costaCompactLaplacianHaarL2Operator (costaCompactScalarMultiply w u)‖ ≤
      costaCompactScalarMultiplyGraphBound w *
        (‖costaCompactC2ToHaarL2 u‖ + ‖costaCompactLaplacianHaarL2Operator u‖) := by
  let A := costaContinuousToHaarL2
    (costaCompactLaplacianContinuousOperator w * costaCompactC2ContinuousInclusion u)
  let B := costaContinuousToHaarL2
    (costaCompactDirectionalDerivativeContinuous w 1 * costaCompactDirectionalDerivativeContinuous u 1)
  let C := costaContinuousToHaarL2
    (costaCompactDirectionalDerivativeContinuous w I * costaCompactDirectionalDerivativeContinuous u I)
  let D := costaContinuousToHaarL2
    (costaCompactC2ContinuousInclusion w * costaCompactLaplacianContinuousOperator u)
  have hA : ‖A‖ ≤ ‖costaCompactLaplacianContinuousOperator w‖ * ‖costaCompactC2ToHaarL2 u‖ :=
    costaContinuousToHaarL2_mul_norm_bound _ _
  have hB : ‖B‖ ≤ ‖costaCompactDirectionalDerivativeContinuous w 1‖ *
      (‖costaCompactC2ToHaarL2 u‖ + ‖costaCompactLaplacianHaarL2Operator u‖) :=
    (costaContinuousToHaarL2_mul_norm_bound _ _).trans
      (mul_le_mul_of_nonneg_left
        (costaCompactDirectionalDerivativeHaarL2_norm_bound u 1 (Or.inl rfl)) (norm_nonneg _))
  have hC : ‖C‖ ≤ ‖costaCompactDirectionalDerivativeContinuous w I‖ *
      (‖costaCompactC2ToHaarL2 u‖ + ‖costaCompactLaplacianHaarL2Operator u‖) :=
    (costaContinuousToHaarL2_mul_norm_bound _ _).trans
      (mul_le_mul_of_nonneg_left
        (costaCompactDirectionalDerivativeHaarL2_norm_bound u I (Or.inr rfl)) (norm_nonneg _))
  have hD : ‖D‖ ≤ ‖costaCompactC2ContinuousInclusion w‖ * ‖costaCompactLaplacianHaarL2Operator u‖ :=
    costaContinuousToHaarL2_mul_norm_bound _ _
  have hTri : ‖A + (2 : ℝ) • (B + C) + D‖ ≤ ‖A‖ + 2 * (‖B‖ + ‖C‖) + ‖D‖ := by
    have h1 := norm_add_le (A + (2 : ℝ) • (B + C)) D
    have h2 := norm_add_le A ((2 : ℝ) • (B + C))
    have h3 := norm_add_le B C
    rw [norm_smul] at h2
    norm_num only [show ‖(2 : ℝ)‖ = 2 by norm_num] at h2
    linarith
  rw [costaCompactLaplacianHaarL2Operator_multiply]
  change ‖A + (2 : ℝ) • (B + C) + D‖ ≤ _
  apply hTri.trans
  unfold costaCompactScalarMultiplyGraphBound
  nlinarith [mul_nonneg (norm_nonneg (costaCompactC2ContinuousInclusion w))
      (norm_nonneg (costaCompactC2ToHaarL2 u)),
    mul_nonneg (norm_nonneg (costaCompactLaplacianContinuousOperator w))
      (norm_nonneg (costaCompactLaplacianHaarL2Operator u))]

lemma costaCompactScalarMultiply_graph_norm_bound (w u : costaCompactC2ScalarDomain) :
    ‖(costaCompactC2ToHaarL2 (costaCompactScalarMultiply w u),
      costaCompactLaplacianHaarL2Operator (costaCompactScalarMultiply w u))‖ ≤
      (2 * costaCompactScalarMultiplyGraphBound w) *
        ‖(costaCompactC2ToHaarL2 u, costaCompactLaplacianHaarL2Operator u)‖ := by
  have hW : ‖costaCompactC2ContinuousInclusion w‖ ≤ costaCompactScalarMultiplyGraphBound w := by
    unfold costaCompactScalarMultiplyGraphBound
    nlinarith [norm_nonneg (costaCompactLaplacianContinuousOperator w),
      norm_nonneg (costaCompactDirectionalDerivativeContinuous w 1),
      norm_nonneg (costaCompactDirectionalDerivativeContinuous w I)]
  have hF : ‖costaCompactC2ToHaarL2 (costaCompactScalarMultiply w u)‖ ≤
      costaCompactScalarMultiplyGraphBound w * ‖costaCompactC2ToHaarL2 u‖ :=
    (costaContinuousToHaarL2_mul_norm_bound (costaCompactC2ContinuousInclusion w)
      (costaCompactC2ContinuousInclusion u)).trans
        (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
  have hsum := costaCompactScalarMultiply_laplacian_norm_bound w u
  have hfirst : ‖costaCompactC2ToHaarL2 (costaCompactScalarMultiply w u)‖ ≤
      costaCompactScalarMultiplyGraphBound w *
        (‖costaCompactC2ToHaarL2 u‖ + ‖costaCompactLaplacianHaarL2Operator u‖) := by
    apply hF.trans
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
      (costaCompactScalarMultiplyGraphBound_nonneg w)
  rw [Prod.norm_def, Prod.norm_def]
  apply (max_le hfirst hsum).trans
  have h1 := le_max_left ‖costaCompactC2ToHaarL2 u‖ ‖costaCompactLaplacianHaarL2Operator u‖
  have h2 := le_max_right ‖costaCompactC2ToHaarL2 u‖ ‖costaCompactLaplacianHaarL2Operator u‖
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2)
    (costaCompactScalarMultiplyGraphBound_nonneg w)]

end SteklovLean.Costa
