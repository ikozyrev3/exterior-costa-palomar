module

public import SteklovLean.Costa.CompactScalarRestriction
public import SteklovLean.Costa.CompactTorusScalarJet
public import SteklovLean.Costa.CompactifiedPotentialCover

@[expose] public section

/-! The actual compact torus C2 scalar Jacobi operator, before Holder completion
and Fredholm theory. Its Laplacian uses the genuine translation charts. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold Filter InnerProductSpace Laplacian
open scoped Topology ContDiff RealInnerProductSpace

def costaCompactC2ScalarDomain : Submodule ℝ (CostaParameterTorus → ℝ) where
  carrier := {u | ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 u}
  zero_mem' := contMDiff_const
  add_mem' := fun hf hg ↦ hf.add hg
  smul_mem' := fun _c _ hf ↦ contMDiff_const.mul hf


lemma contDiffAt_costaCompactC2Cover (u : costaCompactC2ScalarDomain) (z : ℂ) :
    ContDiffAt ℝ 2 (u.val ∘ costaTorusProjection) z :=
  contDiffAt_costaCompactScalarCover u.val z (u.property _)

lemma costaCompactScalarCover_add_period (u : CostaParameterTorus → ℝ)
    (l : squareLattice) (z : ℂ) :
    (u ∘ costaTorusProjection) (z + l) = (u ∘ costaTorusProjection) z := by
  simp only [Function.comp_apply, costaTorusProjection_add_period]

lemma costaCompactScalarLaplacian_add_period (u : CostaParameterTorus → ℝ)
    (l : squareLattice) (z : ℂ) :
    laplacian (u ∘ costaTorusProjection) (z + l) = laplacian (u ∘ costaTorusProjection) z := by
  rw [← complex_laplacian_comp_add]
  have he : (fun w : ℂ ↦ (u ∘ costaTorusProjection) (w + l)) = u ∘ costaTorusProjection :=
    funext (costaCompactScalarCover_add_period u l)
  rw [he]

def costaCompactScalarLaplacian : costaCompactC2ScalarDomain →ₗ[ℝ] (CostaParameterTorus → ℝ) where
  toFun u q := laplacian (u.val ∘ costaTorusProjection) (Quotient.out q)
  map_add' u v := by
    funext q
    change laplacian ((u.val ∘ costaTorusProjection) + (v.val ∘ costaTorusProjection)) _ = _
    exact (contDiffAt_costaCompactC2Cover u _).laplacian_add (contDiffAt_costaCompactC2Cover v _)
  map_smul' c u := by
    funext q
    change laplacian (c • (u.val ∘ costaTorusProjection)) _ = _
    exact laplacian_smul c (contDiffAt_costaCompactC2Cover u _)

lemma costaCompactScalarLaplacian_lift (u : costaCompactC2ScalarDomain) (z : ℂ) :
    costaCompactScalarLaplacian u (costaTorusProjection z) =
      laplacian (u.val ∘ costaTorusProjection) z := by
  have hm : Quotient.out (z : CostaParameterTorus) - z ∈ squareLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq (z : CostaParameterTorus))
  have h := costaCompactScalarLaplacian_add_period u.val ⟨_, hm⟩ z
  have he : z + (Quotient.out (z : CostaParameterTorus) - z) = Quotient.out (z : CostaParameterTorus) := by ring
  rw [he] at h
  exact h


def costaCompactJacobiOperator : costaCompactC2ScalarDomain →ₗ[ℝ] (CostaParameterTorus → ℝ) where
  toFun u q := costaCompactScalarLaplacian u q + costaCompactifiedPotential q * u.val q
  map_add' u v := by
    funext q
    change costaCompactScalarLaplacian (u + v) q +
      costaCompactifiedPotential q * (u.val q + v.val q) = _
    rw [map_add]
    change (costaCompactScalarLaplacian u q + costaCompactScalarLaplacian v q) + _ = _
    change (_ + _) + _ =
      (costaCompactScalarLaplacian u q + costaCompactifiedPotential q * u.val q) +
      (costaCompactScalarLaplacian v q + costaCompactifiedPotential q * v.val q)
    ring
  map_smul' c u := by
    funext q
    change costaCompactScalarLaplacian (c • u) q + costaCompactifiedPotential q * (c * u.val q) = _
    rw [map_smul]
    change c * costaCompactScalarLaplacian u q + _ =
      c * (costaCompactScalarLaplacian u q + costaCompactifiedPotential q * u.val q)
    ring

lemma costaCompactJacobiOperator_apply (u : costaCompactC2ScalarDomain) (q : CostaParameterTorus) :
    costaCompactJacobiOperator u q =
      laplacian (u.val ∘ costaTorusProjection) (Quotient.out q) +
        costaCompactifiedPotential q * u.val q := rfl


lemma costaCompactJacobiOperator_equivariant_kernel_zero (hN : CostaNoEquivariantKernel)
    (u : costaCompactC2ScalarDomain)
    (he : ∀ e : costaArticleSymmetryGroup, ∀ q,
      u.val (costaArticleFullTorusAction e q) = costaArticleCharacter e * u.val q)
    (hJ : costaCompactJacobiOperator u = 0) : u.val = 0 := by
  apply costaCompactScalar_zero_of_regular_scaled_jacobi hN u.val u.property he
  intro q
  have h := congrFun hJ q.val
  rw [costaCompactJacobiOperator_apply, costaCompactifiedPotential_eq_geometric] at h
  exact h

lemma contDiff_costaCompactC2Cover (u : costaCompactC2ScalarDomain) :
    ContDiff ℝ 2 (u.val ∘ costaTorusProjection) :=
  contDiff_iff_contDiffAt.mpr (contDiffAt_costaCompactC2Cover u)

lemma continuous_costaCompactScalarCoverLaplacian (u : costaCompactC2ScalarDomain) :
    Continuous (laplacian (u.val ∘ costaTorusProjection)) := by
  have hd := (contDiff_costaCompactC2Cover u).continuous_iteratedFDeriv'
  have h1 : Continuous (fun z : ℂ ↦ iteratedFDeriv ℝ 2
      (u.val ∘ costaTorusProjection) z ![1, 1]) := (continuous_eval_const _).comp hd
  have hI : Continuous (fun z : ℂ ↦ iteratedFDeriv ℝ 2
      (u.val ∘ costaTorusProjection) z ![I, I]) := (continuous_eval_const _).comp hd
  simpa only [laplacian_eq_iteratedFDeriv_complexPlane, Pi.add_apply] using! h1.add hI

lemma continuous_costaCompactScalarLaplacian (u : costaCompactC2ScalarDomain) :
    Continuous (costaCompactScalarLaplacian u) := by
  apply (QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuous_iff.mpr
  have he : (fun z : ℂ ↦ costaCompactScalarLaplacian u (costaTorusProjection z)) =
      laplacian (u.val ∘ costaTorusProjection) := funext (costaCompactScalarLaplacian_lift u)
  change Continuous (fun z : ℂ ↦ costaCompactScalarLaplacian u (costaTorusProjection z))
  rw [he]
  exact continuous_costaCompactScalarCoverLaplacian u

lemma continuous_costaCompactJacobiOperator (u : costaCompactC2ScalarDomain) :
    Continuous (costaCompactJacobiOperator u) :=
  (continuous_costaCompactScalarLaplacian u).add
    (continuous_costaCompactifiedPotential.mul u.property.continuous)

def costaCompactJacobiContinuousOperator : costaCompactC2ScalarDomain →ₗ[ℝ] C(CostaParameterTorus, ℝ) where
  toFun u := ⟨costaCompactJacobiOperator u, continuous_costaCompactJacobiOperator u⟩
  map_add' u v := by
    apply ContinuousMap.ext
    intro q
    exact congrFun (costaCompactJacobiOperator.map_add u v) q
  map_smul' c u := by
    apply ContinuousMap.ext
    intro q
    exact congrFun (costaCompactJacobiOperator.map_smul c u) q

end SteklovLean.Costa
