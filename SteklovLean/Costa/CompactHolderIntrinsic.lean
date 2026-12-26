module

public import SteklovLean.Costa.CompactHolderSourceAdapters

@[expose] public section

/-! Canonical periodic derivatives of intrinsic C2 functions, and the exact
full Holder source range in the intrinsic C2 carrier. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace SteklovLean.Costa
open Manifold
open scoped Topology NNReal

section Periodic
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma costaPeriodic_fderiv {f : ℂ → F}
    (hf : ∀ (l : squareLattice) z, f (z + l) = f z) (l : squareLattice) (z : ℂ) :
    fderiv ℝ f (z + l) = fderiv ℝ f z := by
  rw [← fderiv_comp_add_right, show (fun w : ℂ ↦ f (w + l)) = f from funext (hf l)]

lemma costaPeriodic_out_lift {f : ℂ → F}
    (hf : ∀ (l : squareLattice) z, f (z + l) = f z) (z : ℂ) :
    f (Quotient.out (costaTorusProjection z)) = f z := by
  have hm : Quotient.out (z : CostaParameterTorus) - z ∈ squareLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq (z : CostaParameterTorus))
  have h := hf ⟨_, hm⟩ z
  simpa only [add_sub_cancel] using! h

lemma costaPeriodic_continuous_out {f : ℂ → F}
    (hf : ∀ (l : squareLattice) z, f (z + l) = f z) (hc : Continuous f) :
    Continuous (fun q : CostaParameterTorus ↦ f (Quotient.out q)) := by
  apply (QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuous_iff.mpr
  convert! hc using 1
  funext z
  exact costaPeriodic_out_lift hf z

end Periodic

def costaCompactC2Gradient (u : costaCompactC2ScalarDomain) :
    C(CostaParameterTorus, ℂ →L[ℝ] ℝ) :=
  ⟨fun q ↦ fderiv ℝ (u.val ∘ costaTorusProjection) (Quotient.out q),
    costaPeriodic_continuous_out
      (costaPeriodic_fderiv (costaCompactScalarCover_add_period u.val))
      ((contDiff_iff_contDiffAt.mpr (contDiffAt_costaCompactC2Cover u)).fderiv_right
        (m := 1) (by norm_num)).continuous⟩

def costaCompactC2Hessian (u : costaCompactC2ScalarDomain) :
    C(CostaParameterTorus, ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) :=
  ⟨fun q ↦ fderiv ℝ (fderiv ℝ (u.val ∘ costaTorusProjection)) (Quotient.out q),
    costaPeriodic_continuous_out
      (costaPeriodic_fderiv (costaPeriodic_fderiv (costaCompactScalarCover_add_period u.val)))
      (((contDiff_iff_contDiffAt.mpr (contDiffAt_costaCompactC2Cover u)).fderiv_right
        (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous⟩

lemma costaCompactC2Gradient_lift (u : costaCompactC2ScalarDomain) (z : ℂ) :
    costaCompactC2Gradient u (costaTorusProjection z) =
      fderiv ℝ (u.val ∘ costaTorusProjection) z :=
  costaPeriodic_out_lift (costaPeriodic_fderiv (costaCompactScalarCover_add_period u.val)) z

lemma costaCompactC2Hessian_lift (u : costaCompactC2ScalarDomain) (z : ℂ) :
    costaCompactC2Hessian u (costaTorusProjection z) =
      fderiv ℝ (fderiv ℝ (u.val ∘ costaTorusProjection)) z :=
  costaPeriodic_out_lift
    (costaPeriodic_fderiv (costaPeriodic_fderiv (costaCompactScalarCover_add_period u.val))) z

lemma costaCompactC2Gradient_hasFDerivAt (u : costaCompactC2ScalarDomain) (z : ℂ) :
    HasFDerivAt (u.val ∘ costaTorusProjection)
      (costaCompactC2Gradient u (costaTorusProjection z)) z := by
  rw [costaCompactC2Gradient_lift]
  exact ((contDiffAt_costaCompactC2Cover u z).differentiableAt (by norm_num)).hasFDerivAt

lemma costaCompactC2Hessian_hasFDerivAt (u : costaCompactC2ScalarDomain) (z : ℂ) :
    HasFDerivAt (fun w ↦ costaCompactC2Gradient u (costaTorusProjection w))
      (costaCompactC2Hessian u (costaTorusProjection z)) z := by
  simp_rw [costaCompactC2Gradient_lift]
  rw [costaCompactC2Hessian_lift]
  exact (((contDiffAt_costaCompactC2Cover u z).fderiv_right (m := 1)
    (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt

/-- Every intrinsic C2 function with full Holder canonical Hessian belongs to the source. -/
def costaCompactC2ToHolderSource (α : ℝ≥0) (u : costaCompactC2ScalarDomain)
    (hH : MemHolder α (costaCompactC2Hessian u)) : CostaCompactHolderSource α :=
  compactHolderC2OfDerivatives α costaTorusProjection
    ⟨u.val, u.property.continuous⟩ (costaCompactC2Gradient u) (costaCompactC2Hessian u) hH
    (costaCompactC2Gradient_hasFDerivAt u) (costaCompactC2Hessian_hasFDerivAt u)

lemma costaCompactC2ToHolderSource_left_inverse (α : ℝ≥0) (u : costaCompactC2ScalarDomain)
    (hH : MemHolder α (costaCompactC2Hessian u)) :
    costaHolderSourceToCompactC2 α (costaCompactC2ToHolderSource α u hH) = u := by
  apply Subtype.ext
  rfl


lemma costaHolderSource_hessian (α : ℝ≥0) (u : CostaCompactHolderSource α) :
    costaCompactC2Hessian (costaHolderSourceToCompactC2 α u) =
      compactHolderToContinuous α u.val.2.2 := by
  apply ContinuousMap.ext
  intro q
  change fderiv ℝ (fderiv ℝ ((costaHolderSourceToCompactC2 α u).val ∘ costaTorusProjection))
    (Quotient.out q) = _
  have hD : fderiv ℝ ((costaHolderSourceToCompactC2 α u).val ∘ costaTorusProjection) =
      (fun w ↦ u.val.2.1 (costaTorusProjection w)) := by
    funext w
    exact (compactHolderC2Graph_first_derivative α costaTorusProjection u w).fderiv
  rw [hD]
  have h := (compactHolderC2Graph_second_derivative α costaTorusProjection u (Quotient.out q)).fderiv
  simpa only [costaTorusProjection, Quotient.out_eq] using! h

lemma costaHolderSource_canonicalHessian_memHolder (α : ℝ≥0) (u : CostaCompactHolderSource α) :
    MemHolder α (costaCompactC2Hessian (costaHolderSourceToCompactC2 α u)) := by
  rw [costaHolderSource_hessian]
  exact compactHolderSpace_memHolder α u.val.2.2

lemma costaHolderSourceToCompactC2_range (α : ℝ≥0) (u : costaCompactC2ScalarDomain) :
    u ∈ Set.range (costaHolderSourceToCompactC2 α) ↔ MemHolder α (costaCompactC2Hessian u) := by
  constructor
  · rintro ⟨v, rfl⟩
    exact costaHolderSource_canonicalHessian_memHolder α v
  · intro hH
    exact ⟨costaCompactC2ToHolderSource α u hH,
      costaCompactC2ToHolderSource_left_inverse α u hH⟩


section CanonicalNorm
set_option backward.isDefEq.respectTransparency false in
local instance costaCanonicalHessianContinuousNorm :
    Norm C(CostaParameterTorus, ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousMap.instNorm (α := CostaParameterTorus) (E := ℂ →L[ℝ] (ℂ →L[ℝ] ℝ))


end CanonicalNorm
end SteklovLean.Costa
