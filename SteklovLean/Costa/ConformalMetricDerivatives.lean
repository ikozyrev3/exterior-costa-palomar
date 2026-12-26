module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import SteklovLean.Costa.GlobalMinimality

@[expose] public section

/-! Differentiated conformal metric identities, for the tangent cancellation
in the Gauss-normal Jacobi equation. -/
noncomputable section
namespace SteklovLean.Costa
open Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

lemma conformal_second_derivative_pairings
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : OrthonormalBasis (Fin 2) ℝ E) {X : E → V} {x : E}
    (hX : ContDiffAt ℝ 2 X x)
    (hm : ∀ᶠ y in 𝓝 x, ∃ c : ℝ, ∀ a d : E,
      inner ℝ (fderiv ℝ X y a) (fderiv ℝ X y d) = c * inner ℝ a d) :
    let D := fderiv ℝ X x
    let B := fderiv ℝ (fderiv ℝ X) x
    (∀ a : E, inner ℝ (B a (b 0)) (D (b 0)) =
      inner ℝ (B a (b 1)) (D (b 1))) ∧
    (∀ a : E, inner ℝ (B a (b 0)) (D (b 1)) +
      inner ℝ (D (b 0)) (B a (b 1)) = 0) := by
  let D := fderiv ℝ X x
  let B := fderiv ℝ (fderiv ℝ X) x
  have hD := (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hi (i : Fin 2) := hD.hasFDerivAt.clm_apply (hasFDerivAt_const (b i) x)
  have hdiag : (fun y ↦ inner ℝ (fderiv ℝ X y (b 0)) (fderiv ℝ X y (b 0))) =ᶠ[𝓝 x]
      (fun y ↦ inner ℝ (fderiv ℝ X y (b 1)) (fderiv ℝ X y (b 1))) := by
    filter_upwards [hm] with y hy
    obtain ⟨c, hc⟩ := hy
    rw [hc, hc, b.inner_eq_one, b.inner_eq_one]
  have hcross : (fun y ↦ inner ℝ (fderiv ℝ X y (b 0)) (fderiv ℝ X y (b 1))) =ᶠ[𝓝 x]
      (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hm] with y hy
    obtain ⟨c, hc⟩ := hy
    rw [hc, b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1), mul_zero]
  have hderiv (i j : Fin 2) (a : E) :
      fderiv ℝ (fun y ↦ inner ℝ (fderiv ℝ X y (b i)) (fderiv ℝ X y (b j))) x a =
        inner ℝ (B a (b i)) (D (b j)) + inner ℝ (D (b i)) (B a (b j)) := by
    have h := (hi i).inner (𝕜 := ℝ) (hi j)
    simpa [D, B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      real_inner_comm, add_comm] using congrArg (fun L ↦ L a) h.fderiv
  constructor
  · intro a
    have hd := congrArg (fun L ↦ L a) (hdiag.fderiv_eq (𝕜 := ℝ))
    simp only [hderiv, real_inner_comm] at hd
    change inner ℝ (B a (b 0)) (D (b 0)) = inner ℝ (B a (b 1)) (D (b 1))
    simp only [real_inner_comm]
    linarith
  · intro a
    have hc := congrArg (fun L ↦ L a) (hcross.fderiv_eq (𝕜 := ℝ))
    have hz : fderiv ℝ (fun _ : E ↦ (0 : ℝ)) x = 0 :=
      (hasFDerivAt_const (0 : ℝ) x).fderiv
    simpa only [hderiv, hz, zero_apply] using hc

lemma costaEuclideanCover_conformal_metric {z : ℂ} (hz : z ∈ costaRegularParameters)
    (v w : ℂ) :
    inner ℝ (fderiv ℝ costaEuclideanCover z v) (fderiv ℝ costaEuclideanCover z w) =
      dotProduct (saddleRealDifferential z 1) (saddleRealDifferential z 1) * inner ℝ v w := by
  rw [fderiv_costaEuclideanCover hz]
  change inner ℝ (costaAmbientCoordinates (saddleRealDifferential z v))
    (costaAmbientCoordinates (saddleRealDifferential z w)) = _
  rw [inner_costaAmbientCoordinates, costaRealDifferential_metric hz]
  congr 1
  simp [Complex.inner, Complex.mul_re, mul_comm]

lemma costaEuclideanCover_eventually_conformal {z : ℂ} (hz : z ∈ costaRegularParameters) :
    ∀ᶠ y in 𝓝 z, ∃ c : ℝ, ∀ v w : ℂ,
      inner ℝ (fderiv ℝ costaEuclideanCover y v) (fderiv ℝ costaEuclideanCover y w) =
        c * inner ℝ v w := by
  filter_upwards [isOpen_costaRegularParameters.mem_nhds hz] with y hy
  exact ⟨_, costaEuclideanCover_conformal_metric hy⟩

lemma costaEuclideanCover_second_metric_pairings {z : ℂ} (hz : z ∈ costaRegularParameters)
    (b : OrthonormalBasis (Fin 2) ℝ ℂ) :
    let D := fderiv ℝ costaEuclideanCover z
    let B := fderiv ℝ (fderiv ℝ costaEuclideanCover) z
    (∀ a : ℂ, inner ℝ (B a (b 0)) (D (b 0)) =
      inner ℝ (B a (b 1)) (D (b 1))) ∧
    (∀ a : ℂ, inner ℝ (B a (b 0)) (D (b 1)) +
      inner ℝ (D (b 0)) (B a (b 1)) = 0) :=
  conformal_second_derivative_pairings b
    ((contDiffAt_costaEuclideanCover hz).of_le (by simp))
    (costaEuclideanCover_eventually_conformal hz)

end SteklovLean.Costa
