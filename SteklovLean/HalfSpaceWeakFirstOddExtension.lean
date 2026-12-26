module

public import SteklovLean.HalfSpaceWeakFirstGreen

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HalfSpaceDirichletOddExtension
end SteklovLean.HalfSpaceDirichletOddExtension
namespace SteklovLean.HalfSpaceWithinGreen
end SteklovLean.HalfSpaceWithinGreen

@[expose] public section

/-!
# Odd extension of first-order half-space data

The `W¹,²` analogue of the existing Green-jet odd extension.  A zero value
trace is the only seam condition needed for the odd value and its two first
weak derivatives.  No second derivative is assumed.
-/

noncomputable section

open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal

namespace SteklovLean.HalfSpaceWeakFirstOddExtension

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceWeakFirstApprox HalfSpaceWeakFirstTrace HalfSpaceWeakFirstGreen
open HalfSpaceSmoothGreenWitness HalfSpaceDirichletOddExtension
open HalfSpaceWeakTraceOperator

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}

/-- Transport the lower-half value pairing to the upper half and apply the
first-order Green identity. -/
theorem lower_value_deriv_green (data : Approx f g) {r : ℝ} (hr : 0 < r)
    (i : Fin 2) {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, f (normalRescale r x) * fderiv ℝ φ x (coordinateAxis i)
        ∂(volume.restrict openLowerHalfPlane) =
      jacobianDirectionScale r i *
        (-(if i = 0 then boundaryPairing (trace data) φ else 0) -
          ∫ y, g i y * pullbackTest r φ y
            ∂(volume.restrict upperHalfPlane)) := by
  rw [integral_comp_mul_fderiv_axis_restrict_openLower hr data.value_memLp
      hφ hφc i,
    firstGreen data i (contDiff_pullbackTest hφ)
      (hasCompactSupport_pullbackTest hr.ne' hφc),
    boundaryPairing_pullbackTest]


end SteklovLean.HalfSpaceWeakFirstOddExtension

section AxiomCheck


end AxiomCheck
