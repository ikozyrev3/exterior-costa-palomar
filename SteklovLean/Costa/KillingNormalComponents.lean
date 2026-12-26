module

public import SteklovLean.Costa.GaussNormal

@[expose] public section

/-! Actual normal components of translations and axial rotations.
No Jacobi equation or nullity classification is asserted here. -/
noncomputable section
namespace SteklovLean.Costa
open Manifold
open scoped RealInnerProductSpace

def costaTranslationNormalComponent (a : CostaAmbient) (q : costaRegularTorusOpen) : ℝ :=
  inner ℝ (costaUnitNormal q) a


lemma costaTranslationNormalComponent_abs_le (a : CostaAmbient) (q : costaRegularTorusOpen) :
    |costaTranslationNormalComponent a q| ≤ ‖a‖ := by
  have h := abs_real_inner_le_norm (costaUnitNormal q) a
  simpa only [costaTranslationNormalComponent, costaUnitNormal_norm, one_mul] using h


end SteklovLean.Costa
