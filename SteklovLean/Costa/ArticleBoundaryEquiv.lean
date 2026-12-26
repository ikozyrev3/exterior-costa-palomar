module

public import SteklovLean.Costa.BoundarySymmetryAction

@[expose] public section

/-! The article action on the frontier is an actual isometric equivalence. -/
noncomputable section
namespace SteklovLean.Costa

def costaPhysicalBoundaryActionEquiv (ε : ℝ) (e : costaArticleSymmetryGroup) :
    CostaPhysicalHoleBoundary ε ≃ᵢ CostaPhysicalHoleBoundary ε where
  toFun := costaPhysicalBoundaryAction ε e
  invFun := costaPhysicalBoundaryAction ε e⁻¹
  left_inv q := by rw [← costaPhysicalBoundaryAction_mul, inv_mul_cancel, costaPhysicalBoundaryAction_one]
  right_inv q := by rw [← costaPhysicalBoundaryAction_mul, mul_inv_cancel, costaPhysicalBoundaryAction_one]
  isometry_toFun := costaPhysicalBoundaryAction_isometry ε e

theorem costaPhysicalBoundaryAction_measurableEmbedding (ε : ℝ)
    (e : costaArticleSymmetryGroup) : MeasurableEmbedding (costaPhysicalBoundaryAction ε e) :=
  (costaPhysicalBoundaryActionEquiv ε e).toHomeomorph.measurableEmbedding

end SteklovLean.Costa
