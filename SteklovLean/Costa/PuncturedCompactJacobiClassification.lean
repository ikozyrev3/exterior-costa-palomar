module

public import SteklovLean.Costa.CompactJacobiOperator
public import SteklovLean.Costa.LocalIntrinsicSaddleFourier
public import SteklovLean.Costa.PuncturedWeightContinuousExtension

@[expose] public section

/-! A C² extension of a punctured compactified Jacobi field satisfies the
Jacobi equation at the filled saddle by continuity.  -/
noncomputable section
namespace SteklovLean.Costa

open Filter Laplacian
open scoped Topology Manifold ContDiff

/-- The compactified Jacobi equation extends across the saddle whenever the
scalar already has a genuine C² extension to the full parameter torus. -/
lemma costaCompactJacobiOperator_eq_zero_of_punctured
    (u : costaCompactC2ScalarDomain)
    (hJ : ∀ q : CostaParameterTorus,
      q ≠ costaTorusProjection omega → costaCompactJacobiOperator u q = 0) :
    costaCompactJacobiOperator u = 0 := by
  funext q
  by_cases hq : q = costaTorusProjection omega
  · subst q
    let p : ℂ → CostaParameterTorus := fun w => costaTorusProjection (omega + w)
    let J : CostaParameterTorus → ℝ := costaCompactJacobiOperator u
    have hpBaseAt : ContinuousAt (fun w : ℂ => omega + w) 0 := by fun_prop
    have hpBase : Tendsto (fun w : ℂ => omega + w) (𝓝[≠] 0) (𝓝 omega) := by
      simpa only [add_zero] using hpBaseAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0)
    have hp : Tendsto p (𝓝[≠] 0) (𝓝 (costaTorusProjection omega)) := by
      change Tendsto (costaTorusProjection ∘ (fun w : ℂ => omega + w))
        (𝓝[≠] 0) (𝓝 (costaTorusProjection omega))
      exact (isCoveringMap_costaTorusProjection.continuous.continuousAt.tendsto).comp hpBase
    have hJlim : Tendsto (J ∘ p) (𝓝[≠] 0)
        (𝓝 (costaCompactJacobiOperator u (costaTorusProjection omega))) := by
      change Tendsto (J ∘ p) (𝓝[≠] 0) (𝓝 (J (costaTorusProjection omega)))
      exact (continuous_costaCompactJacobiOperator u).continuousAt.tendsto.comp hp
    have hJzero : (J ∘ p) =ᶠ[𝓝[≠] 0] fun _ : ℂ => 0 := by
      filter_upwards [costaTorusProjection_eventually_ne_center omega] with w hw
      exact hJ (p w) hw
    have hzero : Tendsto (J ∘ p) (𝓝[≠] 0) (𝓝 0) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℂ => (0 : ℝ)) (𝓝[≠] 0) (𝓝 0)).congr' hJzero.symm
    exact tendsto_nhds_unique hJlim hzero
  · exact hJ q hq

/-- Under the premise `CostaNoEquivariantKernel`, a full C² extension of a
punctured, article-equivariant Jacobi solution is zero. The punctured equation
alone suffices; continuity supplies its value at the deleted saddle. -/
theorem costaCompactJacobiOperator_equivariant_zero_of_punctured
    (hN : CostaNoEquivariantKernel)
    (u : costaCompactC2ScalarDomain)
    (he : ∀ e : costaArticleSymmetryGroup, ∀ q,
      u.val (costaArticleFullTorusAction e q) = costaArticleCharacter e * u.val q)
    (hJ : ∀ q : CostaParameterTorus,
      q ≠ costaTorusProjection omega → costaCompactJacobiOperator u q = 0) :
    u.val = 0 := by
  exact costaCompactJacobiOperator_equivariant_kernel_zero hN u he
    (costaCompactJacobiOperator_eq_zero_of_punctured u hJ)

/-- Source-level clause (a) of `lem:limits`, under two premises: the zero extension
is C², and `CostaNoEquivariantKernel`. Punctured article symmetry extends automatically. -/
theorem costaSaddleZeroExtension_eq_zero_of_punctured_jacobi_and_C2
    (hN : CostaNoEquivariantKernel)
    (u : CostaParameterTorus → ℝ)
    (hC2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 (costaSaddleZeroExtension u))
    (hEquiv : ∀ e : costaArticleSymmetryGroup, ∀ q,
      q ≠ costaTorusProjection omega →
        u (costaArticleFullTorusAction e q) = costaArticleCharacter e * u q)
    (hJ : ∀ q : CostaParameterTorus, q ≠ costaTorusProjection omega →
      laplacian (costaSaddleZeroExtension u ∘ costaTorusProjection)
          (Quotient.out q) +
        costaCompactifiedPotential q * costaSaddleZeroExtension u q = 0) :
    costaSaddleZeroExtension u = 0 := by
  let uFull : costaCompactC2ScalarDomain := ⟨costaSaddleZeroExtension u, hC2⟩
  have hEquivFull : ∀ e : costaArticleSymmetryGroup, ∀ q,
      uFull.val (costaArticleFullTorusAction e q) = costaArticleCharacter e * uFull.val q := by
    exact costaSaddleZeroExtension_article_equivariant_of_punctured u hEquiv
  have hJFull : ∀ q : CostaParameterTorus,
      q ≠ costaTorusProjection omega → costaCompactJacobiOperator uFull q = 0 := by
    intro q hq
    change laplacian (uFull.val ∘ costaTorusProjection) (Quotient.out q) +
      costaCompactifiedPotential q * uFull.val q = 0
    exact hJ q hq
  exact costaCompactJacobiOperator_equivariant_zero_of_punctured hN uFull
    hEquivFull hJFull

end SteklovLean.Costa
