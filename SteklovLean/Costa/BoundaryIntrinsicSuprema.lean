module

public import SteklovLean.Costa.ScaledBoundaryHolderGraph

@[expose] public section

/-! Exact global value and intrinsic differential suprema of boundary graphs. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace SteklovLean.Costa
open Filter Set Manifold Bundle
open scoped Topology NNReal ContDiff Manifold Bundle

lemma continuousOn_Icc_eq_of_Ioo_eq (a b : ℝ) (hab : a < b)
    (f g : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (he : EqOn f g (Ioo a b)) : EqOn f g (Icc a b) := by
  have hF : Continuous (fun x => f (projIcc a b hab.le x)) :=
    hf.domRestrict.comp continuous_projIcc
  have hG : Continuous (fun x => g (projIcc a b hab.le x)) :=
    hg.domRestrict.comp continuous_projIcc
  have hs : Ioo a b ⊆ {x | f (projIcc a b hab.le x) = g (projIcc a b hab.le x)} := by
    intro x hx
    rw [mem_ofPred_eq, projIcc_of_mem _ ⟨le_of_lt hx.1, le_of_lt hx.2⟩]
    exact he hx
  have hcl := closure_minimal hs (isClosed_eq hF hG)
  intro x hx
  have hxc : x ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
  have h := hcl hxc
  change f (projIcc a b hab.le x) = g (projIcc a b hab.le x) at h
  simpa only [projIcc_of_mem _ hx] using h

section Cover
variable {M ι : Type*} [TopologicalSpace M] [CompactSpace M] [Fintype ι]
  [ChartedSpace ℝ M]
variable (r : ι → ℝ) (hr : ∀ i, 0 < r i) (α : ℝ≥0)
  (c : ι → OpenPartialHomeomorph M ℝ)
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ M)
  (hsub : ∀ i, Icc (-r i) (r i) ⊆ (c i).target)
  (hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i))

include hc hsub hcover

omit [CompactSpace M] [Fintype ι] in
lemma chartHolderBoundary_derivative_closed_coordinate
    (u : chartHolderBoundaryGraph r hr α c) (i : ι) (x : Icc (-r i) (r i)) :
    deriv (chartHolderBoundaryToContinuous r hr α c u ∘ (c i).symm) x =
      compactHolderToContinuous α
        (intervalHolderC1Derivative (-r i) (r i) (by linarith [hr i]) α (u.val.2 i)) x := by
  let D := compactHolderToContinuous α
    (intervalHolderC1Derivative (-r i) (r i) (by linarith [hr i]) α (u.val.2 i))
  have hglob := chartHolderBoundary_contMDiff r hr α c hc hcover u
  have hi := (contMDiffOn_symm_of_mem_maximalAtlas (hc i)).of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have hcoord : ContDiffOn ℝ 1 (chartHolderBoundaryToContinuous r hr α c u ∘ (c i).symm) (c i).target :=
    (hglob.comp_contMDiffOn hi).contDiffOn
  have hder := (hcoord.continuousOn_deriv_of_isOpen (c i).open_target le_rfl).mono (hsub i)
  have hg : Continuous (fun t => D (projIcc (-r i) (r i) (by linarith [hr i]) t)) :=
    D.continuous.comp continuous_projIcc
  have he := continuousOn_Icc_eq_of_Ioo_eq (-r i) (r i) (by linarith [hr i])
    (deriv (chartHolderBoundaryToContinuous r hr α c u ∘ (c i).symm))
    (fun t => D (projIcc (-r i) (r i) (by linarith [hr i]) t)) hder
    hg.continuousOn
    (fun t ht => (chartHolderBoundary_hasDerivAt r hr α c u i t ht).deriv)
  have hx := he x.property
  simpa only [projIcc_of_mem _ x.property] using hx

omit hc hsub [ChartedSpace ℝ M] in
lemma chartHolderBoundary_value_norm_eq_family
    (u : chartHolderBoundaryGraph r hr α c) :
    ‖chartHolderBoundaryToContinuous r hr α c u‖ =
      ‖fun i => intervalHolderC1ToContinuous (-r i) (r i) (by linarith [hr i]) α (u.val.2 i)‖ := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro p
    obtain ⟨i, hp⟩ := hcover p
    let t : Icc (-r i) (r i) := ⟨c i p, le_of_lt hp.2.1, le_of_lt hp.2.2⟩
    have he := u.property i t
    change u.val.1 ((c i).symm (c i p)) = _ at he
    rw [(c i).left_inv hp.1] at he
    change ‖u.val.1 p‖ ≤ _
    rw [he]
    exact (ContinuousMap.norm_coe_le_norm _ t).trans (norm_le_pi_norm (fun j => intervalHolderC1ToContinuous (-r j) (r j) (by linarith [hr j]) α (u.val.2 j)) i)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    rw [← u.property i t]
    exact ContinuousMap.norm_coe_le_norm _ _

variable [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, ℝ) p)]
  (hunit : ∀ i, ∀ x ∈ (c i).target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (c i).symm x 1‖ = 1)
include hunit

omit [CompactSpace M] [Fintype ι] in
lemma chartHolderBoundary_differential_norm_closed_coordinate
    (u : chartHolderBoundaryGraph r hr α c) (i : ι) (x : Icc (-r i) (r i)) :
    ‖mvfderiv 𝓘(ℝ, ℝ) (chartHolderBoundaryToContinuous r hr α c u) ((c i).symm x)‖ =
      |compactHolderToContinuous α
        (intervalHolderC1Derivative (-r i) (r i) (by linarith [hr i]) α (u.val.2 i)) x| := by
  have hdiff := chartHolderBoundary_mdifferentiable r hr α c hc hcover u
  exact (unit_arclength_scalar_differential_norm (c i) (hc i) (hunit i) x (hsub i x.property)
    (chartHolderBoundaryToContinuous r hr α c u) (hdiff _)).trans
    (congrArg abs (chartHolderBoundary_derivative_closed_coordinate r hr α c hc hsub hcover u i x))

def chartHolderBoundaryDifferentialNorm (u : chartHolderBoundaryGraph r hr α c) : C(M, ℝ) :=
  ⟨fun p => ‖mvfderiv 𝓘(ℝ, ℝ) (chartHolderBoundaryToContinuous r hr α c u) p‖,
    chartHolderBoundary_continuous_differential_norm r hr α c hc hsub hunit hcover u⟩

set_option maxHeartbeats 800000 in
lemma chartHolderBoundary_differential_norm_eq_family
    (u : chartHolderBoundaryGraph r hr α c) :
    ‖chartHolderBoundaryDifferentialNorm r hr α c hc hsub hcover hunit u‖ =
      ‖fun i => compactHolderToContinuous α
        (intervalHolderC1Derivative (-r i) (r i) (by linarith [hr i]) α (u.val.2 i))‖ := by
  let G := chartHolderBoundaryDifferentialNorm r hr α c hc hsub hcover hunit u
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro p
    obtain ⟨i, hp⟩ := hcover p
    let t : Icc (-r i) (r i) := ⟨c i p, le_of_lt hp.2.1, le_of_lt hp.2.2⟩
    have he := chartHolderBoundary_differential_norm_closed_coordinate r hr α c hc hsub hcover hunit u i t
    change ‖mvfderiv 𝓘(ℝ, ℝ) (chartHolderBoundaryToContinuous r hr α c u) ((c i).symm (c i p))‖ = _ at he
    rw [(c i).left_inv hp.1] at he
    change ‖‖mvfderiv 𝓘(ℝ, ℝ) (chartHolderBoundaryToContinuous r hr α c u) p‖‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg
      (mvfderiv 𝓘(ℝ, ℝ) (chartHolderBoundaryToContinuous r hr α c u) p)), he, ← Real.norm_eq_abs]
    exact (ContinuousMap.norm_coe_le_norm _ t).trans (norm_le_pi_norm (fun j => compactHolderToContinuous α (intervalHolderC1Derivative (-r j) (r j) (by linarith [hr j]) α (u.val.2 j))) i)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    have he := chartHolderBoundary_differential_norm_closed_coordinate r hr α c hc hsub hcover hunit u i t
    have hE := ContinuousMap.norm_coe_le_norm G ((c i).symm t)
    change ‖‖mvfderiv 𝓘(ℝ, ℝ) (chartHolderBoundaryToContinuous r hr α c u) ((c i).symm t)‖‖ ≤ ‖G‖ at hE
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg
      (mvfderiv 𝓘(ℝ, ℝ) (chartHolderBoundaryToContinuous r hr α c u) ((c i).symm t))), he, ← Real.norm_eq_abs] at hE
    exact hE

set_option maxHeartbeats 800000 in
lemma chartHolderBoundary_scaled_intrinsic_supremum_bounds
    (ε : ℝ) (hε : 0 < ε) (u : chartHolderBoundaryGraph r hr α c) :
    ‖chartHolderBoundaryToContinuous r hr α c u‖ ≤ ‖chartHolderScaledReading r hr α c ε u‖ ∧
      ε * ‖chartHolderBoundaryDifferentialNorm r hr α c hc hsub hcover hunit u‖ ≤
        ‖chartHolderScaledReading r hr α c ε u‖ := by
  constructor
  · rw [chartHolderBoundary_value_norm_eq_family r hr α c hcover u]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    have hv : ‖intervalHolderC1ToContinuous (-r i) (r i) (by linarith [hr i]) α (u.val.2 i)‖ ≤
        ‖intervalHolderScaledReading (-r i) (r i) (by linarith [hr i]) α ε (u.val.2 i)‖ := by
      change ‖(u.val.2 i).val.1‖ ≤ _
      rw [intervalHolderScaledReading_norm _ _ _ _ ε hε]
      exact le_max_left _ _
    exact hv.trans (norm_le_pi_norm (chartHolderScaledReading r hr α c ε u) i)
  · rw [chartHolderBoundary_differential_norm_eq_family r hr α c hc hsub hcover hunit u]
    let D := fun i => compactHolderToContinuous α
      (intervalHolderC1Derivative (-r i) (r i) (by linarith [hr i]) α (u.val.2 i))
    have hsmul : ‖fun i => ε • D i‖ = ε * ‖D‖ := by
      change ‖ε • D‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    rw [← hsmul]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    have hd : ε * ‖D i‖ ≤
        ‖intervalHolderScaledReading (-r i) (r i) (by linarith [hr i]) α ε (u.val.2 i)‖ := by
      change ε * ‖(u.val.2 i).val.2.val.1‖ ≤ _
      rw [intervalHolderScaledReading_norm _ _ _ _ ε hε]
      exact (le_max_left _ _).trans (le_max_right _ _)
    exact hd.trans (norm_le_pi_norm (chartHolderScaledReading r hr α c ε u) i)

end Cover

end SteklovLean.Costa
