module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import SteklovLean.Costa.CompactC2Density

@[expose] public section

/-! The genuine densely defined initial C2 realization of Costa Jacobi on
actual Haar L2. No closedness, symmetry or self-adjointness is assumed. -/
noncomputable section
namespace SteklovLean.Costa
open Manifold MeasureTheory
open scoped Topology

def costaJacobiHaarC2Domain : Submodule ℝ CostaTorusHaarL2 :=
  LinearMap.range costaCompactC2ToHaarL2

def costaJacobiHaarC2DomainEquiv : costaCompactC2ScalarDomain ≃ₗ[ℝ] costaJacobiHaarC2Domain :=
  LinearEquiv.ofInjective costaCompactC2ToHaarL2 costaCompactC2ToHaarL2_injective

def costaHaarJacobiC2Realization : CostaTorusHaarL2 →ₗ.[ℝ] CostaTorusHaarL2 where
  domain := costaJacobiHaarC2Domain
  toFun := costaCompactJacobiHaarL2Operator.comp costaJacobiHaarC2DomainEquiv.symm.toLinearMap

lemma costaHaarJacobiC2Realization_apply (u : costaCompactC2ScalarDomain) :
    costaHaarJacobiC2Realization (costaJacobiHaarC2DomainEquiv u) = costaCompactJacobiHaarL2Operator u := by
  change costaCompactJacobiHaarL2Operator
    (costaJacobiHaarC2DomainEquiv.symm (costaJacobiHaarC2DomainEquiv u)) = _
  rw [LinearEquiv.symm_apply_apply]

lemma costaHaarJacobiC2Realization_domain_dense :
    Dense (costaHaarJacobiC2Realization.domain : Set CostaTorusHaarL2) :=
  costaCompactC2ToHaarL2_denseRange

lemma costaHaarJacobiC2Realization_mem_graph_iff (f g : CostaTorusHaarL2) :
    (f, g) ∈ costaHaarJacobiC2Realization.graph ↔
      ∃ u : costaCompactC2ScalarDomain,
        costaCompactC2ToHaarL2 u = f ∧ costaCompactJacobiHaarL2Operator u = g := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨x, hx, hg⟩
    obtain ⟨u, rfl⟩ := costaJacobiHaarC2DomainEquiv.surjective x
    exact ⟨u, hx, by simpa only [costaHaarJacobiC2Realization_apply] using hg⟩
  · rintro ⟨u, hu, hg⟩
    exact ⟨costaJacobiHaarC2DomainEquiv u, hu, (costaHaarJacobiC2Realization_apply u).trans hg⟩


lemma costaHaarJacobiC2Realization_graph_projection_invariant {f g : CostaTorusHaarL2}
    (h : (f, g) ∈ costaHaarJacobiC2Realization.graph) :
    (costaHaarL2OrthogonalProjection f, costaHaarL2OrthogonalProjection g) ∈
      costaHaarJacobiC2Realization.graph := by
  obtain ⟨u, rfl, rfl⟩ := (costaHaarJacobiC2Realization_mem_graph_iff f g).mp h
  apply (costaHaarJacobiC2Realization_mem_graph_iff _ _).mpr
  exact ⟨costaCompactC2ArticleAverage u, costaCompactC2ToHaarL2_average u,
    costaCompactJacobiHaarL2Operator_average u⟩

lemma costaCompactC2ToHaarL2_mem_invariants_iff (u : costaCompactC2ScalarDomain) :
    costaCompactC2ToHaarL2 u ∈ costaHaarL2Invariants ↔
      ∀ e : costaArticleSymmetryGroup, ∀ q,
        u.val (costaArticleFullTorusAction e q) = costaArticleCharacter e * u.val q := by
  constructor
  · intro hu
    have hfix : costaHaarL2OrthogonalProjection (costaCompactC2ToHaarL2 u) =
        costaCompactC2ToHaarL2 u := costaHaarL2Average_fixed _ hu
    have ha : costaCompactC2ArticleAverage u = u := costaCompactC2ToHaarL2_injective
      ((costaCompactC2ToHaarL2_average u).trans hfix)
    have he := costaCompactC2ArticleAverage_equivariant u
    rwa [ha] at he
  · intro he
    have h := costaHaarL2Average_mem_invariants (costaCompactC2ToHaarL2 u)
    change costaHaarL2OrthogonalProjection (costaCompactC2ToHaarL2 u) ∈ costaHaarL2Invariants at h
    rw [← costaCompactC2ToHaarL2_average, costaCompactC2ArticleAverage_fixed u he] at h
    exact h


end SteklovLean.Costa
