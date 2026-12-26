module

public import Mathlib.Analysis.Calculus.Implicit
public import SteklovLean.Costa.BoundaryJetPullback

@[expose] public section

/-! Exact closed-face derivative readings of full weighted-source values and
gradients. No ambient extension of a source function is assumed. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
namespace SteklovLean.Costa
open Filter Set
open scoped Topology NNReal ContDiff

section Generic
variable {X E G F : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [CompactSpace X] in
lemma hasFDerivWithinAt_pullback_closure_of_lifted_derivative
    (U T : Set E) (hU : IsOpen U) (hUT : U ⊆ T) (π : T → X) (hπ : Continuous π)
    (f : C(X, F)) (D : C(X, E →L[ℝ] F))
    (hd : ∀ z : U, HasFDerivAt
      (openLiftReading U (fun y => π ⟨y.val, hUT y.property⟩) f)
      (D (π ⟨z.val, hUT z.property⟩)) z.val)
    (S V : Set G) (hS : IsOpen S) (hconv : Convex ℝ S)
    (hV : IsOpen V) (hSV : closure S ⊆ V)
    (ψ : G → E) (hψ : ContDiffOn ℝ 1 ψ V)
    (hψT : MapsTo ψ (closure S) T) (hψU : MapsTo ψ S U)
    {x : G} (hx : x ∈ closure S) :
    HasFDerivWithinAt (openLiftReading T π f ∘ ψ)
      ((openLiftReading T π D (ψ x)).comp (fderiv ℝ ψ x)) (closure S) x := by
  have hp : ContinuousOn ψ (closure S) := hψ.continuousOn.mono hSV
  have hf : ContinuousOn (openLiftReading T π f ∘ ψ) (closure S) :=
    (openLiftReading_continuousOn T π hπ f).comp hp hψT
  have hD : ContinuousOn (openLiftReading T π D ∘ ψ) (closure S) :=
    (openLiftReading_continuousOn T π hπ D).comp hp hψT
  have hA : ContinuousOn (fderiv ℝ ψ) (closure S) :=
    ((hψ.fderiv_of_isOpen hV (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousOn).mono hSV
  apply hasFDerivWithinAt_closure_of_continuous_derivative hS hconv hf (hD.clm_comp hA) _ hx
  intro y hy
  have hz := hd ⟨ψ y, hψU hy⟩
  have ht := hz.congr_of_eventuallyEq
    (openLiftReading_restrict_eventuallyEq U T hU hUT π f (hψU hy))
  have hpy : HasFDerivAt ψ (fderiv ℝ ψ y) y :=
    ((hψ.differentiableOn (by norm_num)) y (hSV (subset_closure hy))).differentiableAt
      (hV.mem_nhds (hSV (subset_closure hy))) |>.hasFDerivAt
  change HasFDerivAt (openLiftReading T π f ∘ ψ)
    ((openLiftReading T π D (ψ y)).comp (fderiv ℝ ψ y)) y
  rw [show openLiftReading T π D (ψ y) = D (π ⟨ψ y, hUT (hψU hy)⟩) from
    openLiftReading_mem T π D ⟨ψ y, hUT (hψU hy)⟩]
  exact ht.comp y hpy


end Generic

section Actual
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]


end Actual


end SteklovLean.Costa
