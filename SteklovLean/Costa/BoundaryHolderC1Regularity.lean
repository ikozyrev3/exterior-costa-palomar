module

public import SteklovLean.Costa.BoundaryHolderDifferential

@[expose] public section

/-! Actual C1 regularity of the full compatible boundary Holder graph. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace SteklovLean.Costa
open Filter Set Manifold Bundle
open scoped Topology NNReal ContDiff Manifold Bundle

lemma contDiffOn_one_of_continuous_derivative
    (f D : ℝ → ℝ) (S : Set ℝ) (hS : IsOpen S)
    (hD : ContinuousOn D S) (hf : ∀ x ∈ S, HasDerivAt f (D x) x) :
    ContDiffOn ℝ 1 f S := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hS]
  refine ⟨fun x hx => (hf x hx).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · intro h
    norm_num at h
  · have he : EqOn (deriv f) D S := fun x hx => (hf x hx).deriv
    exact (contDiffOn_congr he).mpr (contDiffOn_zero.mpr hD)


section Generic
variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace ℝ M]
variable (r : ι → ℝ) (hr : ∀ i, 0 < r i) (α : ℝ≥0)
  (c : ι → OpenPartialHomeomorph M ℝ)

omit [ChartedSpace ℝ M] in
lemma chartHolderBoundary_contDiffOn (u : chartHolderBoundaryGraph r hr α c) (i : ι) :
    ContDiffOn ℝ 1 (chartHolderBoundaryToContinuous r hr α c u ∘ (c i).symm)
      (Ioo (-r i) (r i)) := by
  apply contDiffOn_one_of_continuous_derivative _
    (fun t => compactHolderToContinuous α
      (intervalHolderC1Derivative (-r i) (r i) (by linarith [hr i]) α (u.val.2 i))
      (projIcc (-r i) (r i) (by linarith [hr i]) t)) _ isOpen_Ioo
  · exact ((compactHolderToContinuous α
      (intervalHolderC1Derivative (-r i) (r i) (by linarith [hr i]) α (u.val.2 i))).continuous.comp
        continuous_projIcc).continuousOn
  · exact chartHolderBoundary_hasDerivAt r hr α c u i

variable (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ M)
include hc

lemma chartHolderBoundary_contMDiffAt (u : chartHolderBoundaryGraph r hr α c)
    (i : ι) (q : M) (hq : q ∈ boundaryChartOpenCore (c i) (r i)) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (chartHolderBoundaryToContinuous r hr α c u) q := by
  have hcoord := (chartHolderBoundary_contDiffOn r hr α c u i).contDiffAt
    (isOpen_Ioo.mem_nhds hq.2)
  have hchart := (contMDiffAt_of_mem_maximalAtlas (hc i) hq.1).of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have hcomp := hcoord.contMDiffAt.comp q hchart
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [(c i).open_source.mem_nhds hq.1] with p hp
  change _ = chartHolderBoundaryToContinuous r hr α c u ((c i).symm (c i p))
  rw [(c i).left_inv hp]

lemma chartHolderBoundary_contMDiff
    (hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i))
    (u : chartHolderBoundaryGraph r hr α c) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (chartHolderBoundaryToContinuous r hr α c u) := by
  intro q
  obtain ⟨i, hq⟩ := hcover q
  exact chartHolderBoundary_contMDiffAt r hr α c hc u i q hq

variable [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, ℝ) p)]

lemma chartHolderBoundary_continuous_differential_norm
    (hsub : ∀ i, Icc (-r i) (r i) ⊆ (c i).target)
    (hunit : ∀ i, ∀ x ∈ (c i).target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (c i).symm x 1‖ = 1)
    (hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i))
    (u : chartHolderBoundaryGraph r hr α c) :
    Continuous (fun p => ‖mvfderiv 𝓘(ℝ, ℝ) (chartHolderBoundaryToContinuous r hr α c u) p‖) := by
  rw [continuous_iff_continuousAt]
  intro q
  obtain ⟨i, hq⟩ := hcover q
  let D := compactHolderToContinuous α
    (intervalHolderC1Derivative (-r i) (r i) (by linarith [hr i]) α (u.val.2 i))
  have hproj : ContinuousAt (fun p => projIcc (-r i) (r i) (by linarith [hr i]) (c i p)) q :=
    continuous_projIcc.continuousAt.comp ((c i).continuousAt hq.1)
  have hlocal : ContinuousAt (fun p => |D (projIcc (-r i) (r i) (by linarith [hr i]) (c i p))|) q :=
    continuous_abs.continuousAt.comp (D.continuous.continuousAt.comp hproj)
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [(boundaryChartOpenCore_isOpen (c i) (r i)).mem_nhds hq] with p hp
  have he := chartHolderBoundary_differential_norm_coordinate r hr α c hc hsub hunit u i (c i p) hp.2
  rw [(c i).left_inv hp.1] at he
  exact he

end Generic

end SteklovLean.Costa
