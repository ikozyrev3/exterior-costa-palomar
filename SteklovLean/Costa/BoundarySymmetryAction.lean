module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.RealBoundaryNormalForm

@[expose] public section

/-! Genuine article symmetries on the physical boundary subtype. -/
noncomputable section
namespace SteklovLean.Costa
open Set

lemma costaPhysicalBoundary_action_invariant (ε : ℝ) (e : costaArticleSymmetryGroup)
    (q : CostaParameterTorus) :
    costaArticleFullTorusAction e q ∈ frontier (costaPhysicalHoleDomain ε) ↔
      q ∈ frontier (costaPhysicalHoleDomain ε) := by
  have hd : (costaArticleFullTorusAction e) ⁻¹' costaPhysicalHoleDomain ε =
      costaPhysicalHoleDomain ε := Set.ext (costaPhysicalHoleDomain_invariant ε e)
  have hf : (costaArticleFullTorusAction e) ⁻¹' frontier (costaPhysicalHoleDomain ε) =
      frontier (costaPhysicalHoleDomain ε) := by
    exact ((costaArticleFullTorusAction e).toHomeomorph.preimage_frontier
      (costaPhysicalHoleDomain ε)).trans (congrArg frontier hd)
  exact Set.ext_iff.mp hf q

def costaPhysicalBoundaryAction (ε : ℝ) (e : costaArticleSymmetryGroup)
    (q : CostaPhysicalHoleBoundary ε) : CostaPhysicalHoleBoundary ε :=
  ⟨costaArticleFullTorusAction e q.val, (costaPhysicalBoundary_action_invariant ε e q.val).mpr q.property⟩

lemma costaPhysicalBoundaryAction_one (ε : ℝ) (q : CostaPhysicalHoleBoundary ε) :
    costaPhysicalBoundaryAction ε 1 q = q := by
  apply Subtype.ext
  change costaArticleFullTorusAction 1 q.val = q.val
  rw [map_one]
  rfl

lemma costaPhysicalBoundaryAction_mul (ε : ℝ) (e f : costaArticleSymmetryGroup)
    (q : CostaPhysicalHoleBoundary ε) :
    costaPhysicalBoundaryAction ε (e * f) q =
      costaPhysicalBoundaryAction ε e (costaPhysicalBoundaryAction ε f q) := by
  apply Subtype.ext
  change costaArticleFullTorusAction (e * f) q.val =
    costaArticleFullTorusAction e (costaArticleFullTorusAction f q.val)
  rw [map_mul]
  rfl

lemma costaPhysicalBoundaryAction_isometry (ε : ℝ) (e : costaArticleSymmetryGroup) :
    Isometry (costaPhysicalBoundaryAction ε e) := by
  intro p q
  exact (costaArticleFullTorusAction e).isometry p.val q.val

end SteklovLean.Costa
