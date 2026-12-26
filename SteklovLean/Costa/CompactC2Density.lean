module

public import Mathlib.Geometry.Manifold.SmoothApprox
public import SteklovLean.Costa.CompactHaarL2Bridge

@[expose] public section

/-! Density of the genuine intrinsic compact C2 Jacobi domain, and its
article-equivariant approximations, in the explicit actual Haar L2 space. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold MeasureTheory
open scoped Topology ContDiff

lemma costaCompactC2_uniform_approx (f : C(CostaParameterTorus, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : costaCompactC2ScalarDomain, dist (costaCompactC2ContinuousInclusion u) f < ε := by
  obtain ⟨g, hg, _⟩ := f.continuous.exists_contMDiff_approx 𝓘(ℝ, ℂ) 2
    (ε := fun _ ↦ ε) continuous_const (fun _ ↦ hε)
  refine ⟨⟨g, g.contMDiff⟩, ?_⟩
  apply (ContinuousMap.dist_lt_iff hε).mpr
  exact hg

lemma costaCompactC2ContinuousInclusion_denseRange : DenseRange costaCompactC2ContinuousInclusion := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  obtain ⟨u, hu⟩ := costaCompactC2_uniform_approx f hε
  exact ⟨u, by rw [dist_comm]; exact hu⟩

lemma costaCompactC2ToHaarL2_denseRange : DenseRange costaCompactC2ToHaarL2 := by
  exact costaContinuousToHaarL2_denseRange.comp costaCompactC2ContinuousInclusion_denseRange
    costaContinuousToHaarL2.continuous


end SteklovLean.Costa
