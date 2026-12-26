module

public import SteklovLean.Costa.CompactHolderBanach
public import SteklovLean.Costa.FourierContinuousEstimate
public import SteklovLean.Costa.InvariantJacobiFredholm

@[expose] public section

/-! The genuine projected inverse has a bounded continuous representative for
all full Holder right-hand sides. This does not assert Schauder regularity. -/
noncomputable section
namespace SteklovLean.Costa
open scoped NNReal

def costaInvariantContinuousJacobiInverse (hN : CostaNoEquivariantKernel) :
    CostaTorusHaarL2 →L[ℝ] C(CostaParameterTorus, ℝ) :=
  (costaHaarJacobiContinuousResolvent costaJacobiReferenceShift costaJacobiReferenceShift_gt_sup).comp
    (((costaJacobiReferenceShift • costaHaarL2OrthogonalProjection).comp
      (costaInvariantJacobiInverse hN)) - costaHaarL2OrthogonalProjection)

lemma costaInvariantContinuousJacobiInverse_toLp (hN : CostaNoEquivariantKernel)
    (f : CostaTorusHaarL2) :
    costaContinuousToHaarL2 (costaInvariantContinuousJacobiInverse hN f) =
      costaInvariantJacobiInverse hN f := by
  change costaContinuousToHaarL2
    (costaHaarJacobiContinuousResolvent costaJacobiReferenceShift costaJacobiReferenceShift_gt_sup
      (costaJacobiReferenceShift • costaHaarL2OrthogonalProjection (costaInvariantJacobiInverse hN f) -
        costaHaarL2OrthogonalProjection f)) = _
  rw [costaHaarJacobiContinuousResolvent_toLp, map_sub, map_smul]
  have h := sub_eq_iff_eq_add.mp (costaInvariantJacobiInverse_fredholm_equation hN f)
  change costaInvariantJacobiInverse hN f =
    -costaJacobiReferenceResolvent (costaHaarL2OrthogonalProjection f) +
      costaJacobiReferenceShift • costaJacobiReferenceResolvent
        (costaHaarL2OrthogonalProjection (costaInvariantJacobiInverse hN f)) at h
  simpa only [sub_eq_add_neg, add_comm] using h.symm

lemma costaInvariantContinuousJacobiInverse_equivariant (hN : CostaNoEquivariantKernel)
    (f : CostaTorusHaarL2) :
    ∀ e : costaArticleSymmetryGroup, ∀ q,
      costaInvariantContinuousJacobiInverse hN f (costaArticleFullTorusAction e q) =
        costaArticleCharacter e * costaInvariantContinuousJacobiInverse hN f q := by
  have hfixed : costaCompactC0ArticleAverage (costaInvariantContinuousJacobiInverse hN f) =
      costaInvariantContinuousJacobiInverse hN f := by
    apply costaContinuousToHaarL2_injective
    have h := congrArg (fun L ↦ L (costaInvariantContinuousJacobiInverse hN f))
      costaContinuousToHaarL2_averages
    change costaContinuousToHaarL2 (costaCompactC0ArticleAverage _) =
      costaHaarL2Average (costaContinuousToHaarL2 _) at h
    rw [costaInvariantContinuousJacobiInverse_toLp] at h
    exact (h.trans (costaHaarL2Average_fixed _ (costaInvariantJacobiInverse_mem_invariants hN f))).trans
      (costaInvariantContinuousJacobiInverse_toLp hN f).symm
  have he := costaCompactC0ArticleAverage_equivariant (costaInvariantContinuousJacobiInverse hN f)
  simpa only [hfixed] using he

lemma costaInvariantContinuousJacobiInverse_closed_graph (hN : CostaNoEquivariantKernel)
    (f : CostaTorusHaarL2) :
    (costaContinuousToHaarL2 (costaInvariantContinuousJacobiInverse hN f),
      costaHaarL2OrthogonalProjection f) ∈ costaHaarJacobiClosedRealization.graph := by
  obtain ⟨u, hu, hJu⟩ := costaInvariantJacobiInverse_solves_projected hN f
  have he : ((u : CostaTorusHaarL2), costaHaarJacobiClosedRealization u) =
      (costaContinuousToHaarL2 (costaInvariantContinuousJacobiInverse hN f),
        costaHaarL2OrthogonalProjection f) :=
    Prod.ext (hu.trans (costaInvariantContinuousJacobiInverse_toLp hN f).symm) hJu
  exact he ▸ costaHaarJacobiClosedRealization.mem_graph u

def costaHolderContinuousJacobiInverse (hN : CostaNoEquivariantKernel) (α : ℝ≥0) :
    CostaCompactHolderTarget α →L[ℝ] C(CostaParameterTorus, ℝ) :=
  (costaInvariantContinuousJacobiInverse hN).comp (costaHolderTargetToHaarL2 α)


lemma costaHolderContinuousJacobiInverse_equivariant (hN : CostaNoEquivariantKernel)
    (α : ℝ≥0) (f : CostaCompactHolderTarget α) :
    ∀ e : costaArticleSymmetryGroup, ∀ q,
      costaHolderContinuousJacobiInverse hN α f (costaArticleFullTorusAction e q) =
        costaArticleCharacter e * costaHolderContinuousJacobiInverse hN α f q :=
  costaInvariantContinuousJacobiInverse_equivariant hN _


lemma costaHolderContinuousJacobiInverse_solves (hN : CostaNoEquivariantKernel)
    (α : ℝ≥0) (f : CostaCompactHolderTarget α)
    (hf : ∀ e : costaArticleSymmetryGroup, ∀ q,
      costaHolderTargetToContinuous α f (costaArticleFullTorusAction e q) =
        costaArticleCharacter e * costaHolderTargetToContinuous α f q) :
    (costaContinuousToHaarL2 (costaHolderContinuousJacobiInverse hN α f),
      costaHolderTargetToHaarL2 α f) ∈ costaHaarJacobiClosedRealization.graph := by
  have hi : costaHolderTargetToHaarL2 α f ∈ costaHaarL2Invariants :=
    costaContinuousToHaarL2_mem_invariants_of_equivariant _ hf
  have hp : costaHaarL2OrthogonalProjection (costaHolderTargetToHaarL2 α f) =
      costaHolderTargetToHaarL2 α f := costaHaarL2Average_fixed _ hi
  have hg := costaInvariantContinuousJacobiInverse_closed_graph hN (costaHolderTargetToHaarL2 α f)
  exact (congrArg (fun y : CostaTorusHaarL2 ↦
    (costaContinuousToHaarL2 (costaHolderContinuousJacobiInverse hN α f), y) ∈
      costaHaarJacobiClosedRealization.graph) hp).mp hg

end SteklovLean.Costa
