module

public import SteklovLean.Costa.ClosedKernelC2Regularity
public import SteklovLean.Costa.FourierResolventCompact

@[expose] public section

/-! Compact Fredholm reduction for the invariant unshifted Jacobi operator.
The only premise on the kernel is `CostaNoEquivariantKernel`, which is proved in `InputFree.KernelFree`. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped Topology

def costaJacobiReferenceShift : ℝ := costaCompactifiedPotentialSup + 1

lemma costaJacobiReferenceShift_gt_sup : costaCompactifiedPotentialSup < costaJacobiReferenceShift := by
  unfold costaJacobiReferenceShift
  linarith

abbrev costaJacobiReferenceResolvent : CostaTorusHaarL2 →L[ℝ] CostaTorusHaarL2 :=
  costaHaarJacobiResolvent costaJacobiReferenceShift costaJacobiReferenceShift_gt_sup

def costaInvariantJacobiFredholmCompact : CostaTorusHaarL2 →L[ℝ] CostaTorusHaarL2 :=
  (costaJacobiReferenceShift • costaJacobiReferenceResolvent).comp costaHaarL2OrthogonalProjection

lemma costaJacobiReferenceResolvent_projected_invariant (f : CostaTorusHaarL2) :
    costaJacobiReferenceResolvent (costaHaarL2OrthogonalProjection f) ∈ costaHaarL2Invariants := by
  rw [costaHaarJacobiResolvent_projection]
  exact costaHaarL2Average_mem_invariants _

lemma costaInvariantJacobiFredholmCompact_invariant (f : CostaTorusHaarL2) :
    costaInvariantJacobiFredholmCompact f ∈ costaHaarL2Invariants :=
  costaHaarL2Invariants.smul_mem _ (costaJacobiReferenceResolvent_projected_invariant f)

lemma costaInvariantJacobiFredholmCompact_isCompact :
    IsCompactOperator costaInvariantJacobiFredholmCompact :=
  ((costaHaarJacobiResolvent_compact costaJacobiReferenceShift costaJacobiReferenceShift_gt_sup).comp_clm
    costaHaarL2OrthogonalProjection).clm_comp
      (costaJacobiReferenceShift • ContinuousLinearMap.id ℝ CostaTorusHaarL2)

lemma costaInvariantJacobiFredholmCompact_fixed_zero (hN : CostaNoEquivariantKernel)
    (f : CostaTorusHaarL2) (hf : costaInvariantJacobiFredholmCompact f = f) : f = 0 := by
  have hInv : f ∈ costaHaarL2Invariants := by
    rw [← hf]
    exact costaInvariantJacobiFredholmCompact_invariant f
  have hPf : costaHaarL2OrthogonalProjection f = f := costaHaarL2Average_fixed f hInv
  obtain ⟨u, hu, hsol⟩ := costaHaarJacobiResolvent_solves costaJacobiReferenceShift
    costaJacobiReferenceShift_gt_sup (costaJacobiReferenceShift • costaHaarL2OrthogonalProjection f)
  have huf : (u : CostaTorusHaarL2) = f := by
    rw [hu, map_smul]
    exact hf
  have hJu : costaHaarJacobiClosedRealization u = 0 := by
    rw [huf, hPf] at hsol
    exact sub_eq_self.mp hsol
  apply costaHaarJacobiClosed_equivariant_kernel_zero hN hInv
  simpa only [huf, hJu] using costaHaarJacobiClosedRealization.mem_graph u

lemma costaInvariantJacobiFredholmCompact_not_eigenvalue_one (hN : CostaNoEquivariantKernel) :
    ¬ Module.End.HasEigenvalue costaInvariantJacobiFredholmCompact.toLinearMap (1 : ℝ) := by
  intro h
  apply h
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  apply costaInvariantJacobiFredholmCompact_fixed_zero hN f
  simpa only [Module.End.mem_eigenspace_iff, one_smul] using! hf

lemma costaInvariantJacobiFredholm_isUnit (hN : CostaNoEquivariantKernel) :
    IsUnit (1 - costaInvariantJacobiFredholmCompact) := by
  rcases costaInvariantJacobiFredholmCompact_isCompact.hasEigenvalue_or_mem_resolventSet
      (μ := (1 : ℝ)) one_ne_zero with h | h
  · exact (costaInvariantJacobiFredholmCompact_not_eigenvalue_one hN h).elim
  · rw [spectrum.mem_resolventSet_iff] at h
    simpa only [map_one] using h

def costaInvariantJacobiFredholmEquiv (hN : CostaNoEquivariantKernel) :
    CostaTorusHaarL2 ≃L[ℝ] CostaTorusHaarL2 :=
  ContinuousLinearEquiv.ofBijective (1 - costaInvariantJacobiFredholmCompact)
    (LinearMap.ker_eq_bot.mpr
      (ContinuousLinearMap.isUnit_iff_bijective.mp (costaInvariantJacobiFredholm_isUnit hN)).injective)
    (LinearMap.range_eq_top.mpr
      (ContinuousLinearMap.isUnit_iff_bijective.mp (costaInvariantJacobiFredholm_isUnit hN)).surjective)

def costaInvariantJacobiInverse (hN : CostaNoEquivariantKernel) :
    CostaTorusHaarL2 →L[ℝ] CostaTorusHaarL2 :=
  (costaInvariantJacobiFredholmEquiv hN).symm.toContinuousLinearMap.comp
    (-(costaJacobiReferenceResolvent.comp costaHaarL2OrthogonalProjection))

lemma costaInvariantJacobiInverse_fredholm_equation (hN : CostaNoEquivariantKernel)
    (f : CostaTorusHaarL2) :
    costaInvariantJacobiInverse hN f -
      costaInvariantJacobiFredholmCompact (costaInvariantJacobiInverse hN f) =
      -costaJacobiReferenceResolvent (costaHaarL2OrthogonalProjection f) :=
  (costaInvariantJacobiFredholmEquiv hN).apply_symm_apply _

lemma costaInvariantJacobiInverse_mem_invariants (hN : CostaNoEquivariantKernel)
    (f : CostaTorusHaarL2) : costaInvariantJacobiInverse hN f ∈ costaHaarL2Invariants := by
  have he := sub_eq_iff_eq_add.mp (costaInvariantJacobiInverse_fredholm_equation hN f)
  rw [he]
  exact costaHaarL2Invariants.add_mem
    (costaHaarL2Invariants.neg_mem (costaJacobiReferenceResolvent_projected_invariant f))
    (costaInvariantJacobiFredholmCompact_invariant _)

lemma costaInvariantJacobiInverse_solves_projected (hN : CostaNoEquivariantKernel)
    (f : CostaTorusHaarL2) :
    ∃ u : costaHaarJacobiClosedRealization.domain,
      (u : CostaTorusHaarL2) = costaInvariantJacobiInverse hN f ∧
        costaHaarJacobiClosedRealization u = costaHaarL2OrthogonalProjection f := by
  let v := costaInvariantJacobiInverse hN f
  have hInv : v ∈ costaHaarL2Invariants := costaInvariantJacobiInverse_mem_invariants hN f
  have hPv : costaHaarL2OrthogonalProjection v = v := costaHaarL2Average_fixed _ hInv
  have hEq := sub_eq_iff_eq_add.mp (costaInvariantJacobiInverse_fredholm_equation hN f)
  have hre : costaJacobiReferenceResolvent
      (costaJacobiReferenceShift • costaHaarL2OrthogonalProjection v - costaHaarL2OrthogonalProjection f) = v := by
    rw [map_sub, map_smul]
    calc
      _ = -costaJacobiReferenceResolvent (costaHaarL2OrthogonalProjection f) +
          costaInvariantJacobiFredholmCompact v := by
        change _ = -costaJacobiReferenceResolvent (costaHaarL2OrthogonalProjection f) +
          costaJacobiReferenceShift • costaJacobiReferenceResolvent (costaHaarL2OrthogonalProjection v)
        module
      _ = v := hEq.symm
  obtain ⟨u, hu, hsol⟩ := costaHaarJacobiResolvent_solves costaJacobiReferenceShift
    costaJacobiReferenceShift_gt_sup
    (costaJacobiReferenceShift • costaHaarL2OrthogonalProjection v - costaHaarL2OrthogonalProjection f)
  have huv : (u : CostaTorusHaarL2) = v := hu.trans hre
  refine ⟨u, huv, ?_⟩
  rw [huv, hPv] at hsol
  exact sub_right_inj.mp hsol


end SteklovLean.Costa
