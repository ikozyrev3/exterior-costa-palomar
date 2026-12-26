module

public import SteklovLean.Costa.ArclengthCovectorNorm
public import SteklovLean.Costa.BoundaryHolderCompatibility

@[expose] public section

/-! The actual differential of functions in the complete boundary graph. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace SteklovLean.Costa
open Filter Set Manifold Bundle
open scoped Topology NNReal ContDiff Manifold Bundle

lemma real_mvfderiv_apply_one_eq_deriv (f : ℝ → ℝ) (x : ℝ) :
    mvfderiv 𝓘(ℝ, ℝ) f x 1 = deriv f x := by
  unfold mvfderiv
  rw [mfderiv_eq_fderiv]
  exact fderiv_apply_one_eq_deriv (f := f) (x := x)

section Generic
variable {M ι : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace ℝ M] [Fintype ι]
variable (r : ι → ℝ) (hr : ∀ i, 0 < r i) (α : ℝ≥0)
  (c : ι → OpenPartialHomeomorph M ℝ)
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ M)

include hc

omit [CompactSpace M] [Fintype ι] in
lemma chartHolderBoundary_mdifferentiableAt
    (u : chartHolderBoundaryGraph r hr α c) (i : ι) (q : M)
    (hq : q ∈ boundaryChartOpenCore (c i) (r i)) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (chartHolderBoundaryToContinuous r hr α c u) q := by
  have hcoord := chartHolderBoundary_hasDerivAt r hr α c u i (c i q) hq.2
  have hchart := (contMDiffAt_of_mem_maximalAtlas (hc i) hq.1).mdifferentiableAt (by simp)
  have hcomp := hcoord.differentiableAt.mdifferentiableAt.comp q hchart
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [(c i).open_source.mem_nhds hq.1] with p hp
  change _ = chartHolderBoundaryToContinuous r hr α c u ((c i).symm (c i p))
  rw [(c i).left_inv hp]

omit [CompactSpace M] [Fintype ι] in
lemma chartHolderBoundary_mdifferentiable
    (hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i))
    (u : chartHolderBoundaryGraph r hr α c) :
    MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (chartHolderBoundaryToContinuous r hr α c u) := by
  intro q
  obtain ⟨i, hq⟩ := hcover q
  exact chartHolderBoundary_mdifferentiableAt r hr α c hc u i q hq

omit [CompactSpace M] [Fintype ι] in
lemma chartHolderBoundary_covector_coordinate
    (hsub : ∀ i, Icc (-r i) (r i) ⊆ (c i).target)
    (u : chartHolderBoundaryGraph r hr α c) (i : ι) (x : ℝ)
    (hx : x ∈ Ioo (-r i) (r i)) :
    mvfderiv 𝓘(ℝ, ℝ) (chartHolderBoundaryToContinuous r hr α c u) ((c i).symm x)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (c i).symm x 1) =
      compactHolderToContinuous α
        (intervalHolderC1Derivative (-r i) (r i) (by linarith [hr i]) α (u.val.2 i))
        (projIcc (-r i) (r i) (by linarith [hr i]) x) := by
  have ht := hsub i ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hcore : (c i).symm x ∈ boundaryChartOpenCore (c i) (r i) := by
    refine ⟨(c i).symm.map_source ht, ?_⟩
    change (c i) ((c i).symm x) ∈ Ioo (-r i) (r i)
    rwa [(c i).right_inv ht]
  have hf := chartHolderBoundary_mdifferentiableAt r hr α c hc u i _ hcore
  have hi := (contMDiffAt_symm_of_mem_maximalAtlas (hc i) ht).mdifferentiableAt (by simp)
  have he := mvfderiv_comp_apply
    (g := chartHolderBoundaryToContinuous r hr α c u) x hf hi (1 : ℝ)
  exact he.symm.trans ((real_mvfderiv_apply_one_eq_deriv _ _).trans
    (chartHolderBoundary_hasDerivAt r hr α c u i x hx).deriv)


section Riemannian
variable [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, ℝ) p)]

omit [CompactSpace M] [Fintype ι] in
lemma chartHolderBoundary_differential_norm_coordinate
    (hsub : ∀ i, Icc (-r i) (r i) ⊆ (c i).target)
    (hunit : ∀ i, ∀ x ∈ (c i).target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (c i).symm x 1‖ = 1)
    (u : chartHolderBoundaryGraph r hr α c) (i : ι) (x : ℝ)
    (hx : x ∈ Ioo (-r i) (r i)) :
    ‖mvfderiv 𝓘(ℝ, ℝ) (chartHolderBoundaryToContinuous r hr α c u) ((c i).symm x)‖ =
      |compactHolderToContinuous α
        (intervalHolderC1Derivative (-r i) (r i) (by linarith [hr i]) α (u.val.2 i))
        (projIcc (-r i) (r i) (by linarith [hr i]) x)| := by
  exact (unit_arclength_covector_norm (c i) (hc i) (hunit i) x
    (hsub i ⟨le_of_lt hx.1, le_of_lt hx.2⟩) _).trans
    (congrArg abs (chartHolderBoundary_covector_coordinate r hr α c hc hsub u i x hx))


end Riemannian
end Generic

end SteklovLean.Costa
