module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import SteklovLean.HalfSpaceWeakTraceOperator

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HalfSpaceBoundaryLimits
end SteklovLean.HalfSpaceBoundaryLimits
namespace SteklovLean.HalfSpaceInwardMollifier
end SteklovLean.HalfSpaceInwardMollifier

@[expose] public section

/-!
# The L² trace as a linear operator on the closed normal H¹ graph

The closure consists of actual L² pairs arising as limits of smooth values
and normal derivatives. The existing smooth trace extends continuously and
linearly to this closure, with the same bound. Approximation identifies its
output with the boundary limits already constructed from weak interior data.
-/

noncomputable section

open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal

namespace SteklovLean.HalfSpaceL2TraceClosure

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceInwardMollifier
open HalfSpaceWeakTraceOperator HalfSpaceBoundaryLimits

/-- The closed graph of smooth value/normal-derivative pairs in L². -/
def energyClosure : Submodule ℝ (L2up × L2up) := embLM.range.topologicalClosure

/-- Smooth pairs read in their actual graph closure. -/
def energyCore : H1CS →ₗ[ℝ] energyClosure :=
  embLM.codRestrict energyClosure (fun u ↦ subset_closure ⟨u, rfl⟩)

/-- Density is a consequence of the definition of the graph closure. -/
theorem energyCore_dense : DenseRange energyCore := by
  intro p
  rw [closure_subtype]
  have he : (Subtype.val : energyClosure → L2up × L2up) '' range energyCore = range embLM := by
    rw [← range_comp]
    rfl
  rw [he]
  change (p : L2up × L2up) ∈ energyClosure
  exact p.property

/-- The actual bounded linear trace on the closed normal H¹ graph. -/
def closureTrace : energyClosure →L[ℝ] L2bd := traceLM.extendOfNorm energyCore

/-- The extension agrees with the original trace on every smooth field. -/
theorem closureTrace_energyCore (u : H1CS) : closureTrace (energyCore u) = traceCLM u :=
  LinearMap.extendOfNorm_eq energyCore_dense ⟨Real.sqrt 2, norm_traceLM_le⟩ u


/-- Any convergent smooth energy sequence determines a point of the
closed graph; membership is proved from convergence. -/
theorem mem_energyClosure_of_tendsto {s : ℕ → H1CS} {p : L2up × L2up}
    (h : Tendsto (embLM ∘ s) atTop (𝓝 p)) : p ∈ energyClosure :=
  (embLM.range.isClosed_topologicalClosure).mem_of_tendsto h
    (.of_forall fun n ↦ subset_closure ⟨s n, rfl⟩)


variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {hh : Fin 2 → Fin 2 → CoordinatePlane → ℝ}


end SteklovLean.HalfSpaceL2TraceClosure
