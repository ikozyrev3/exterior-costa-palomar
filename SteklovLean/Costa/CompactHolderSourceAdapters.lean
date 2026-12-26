module

public import SteklovLean.Costa.CompactDerivativeGraph

@[expose] public section

/-! Function, derivative, norm and intrinsic regularity adapters for the full
compact Holder source. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace SteklovLean.Costa
open Manifold
open scoped Topology NNReal

section Generic
variable {X E F : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def compactHolderC2ToContinuous (α : ℝ≥0) (π : E → X) :
    compactHolderC2Graph (F := F) α π →L[ℝ] C(X, F) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (compactHolderC2Graph (F := F) α π).subtypeL

lemma compactHolderC2ToContinuous_injective (α : ℝ≥0) (π : E → X)
    (hπ : Function.Surjective π) :
    Function.Injective (compactHolderC2ToContinuous (F := F) α π) := by
  intro u v huv
  have hfun : u.val.1 = v.val.1 := huv
  have hD : u.val.2.1 = v.val.2.1 := by
    apply ContinuousMap.ext
    intro x
    obtain ⟨z, rfl⟩ := hπ x
    exact (compactHolderC2Graph_first_derivative α π u z).unique
      (by simpa only [hfun] using compactHolderC2Graph_first_derivative α π v z)
  have hH : u.val.2.2 = v.val.2.2 := by
    apply compactHolderToContinuous_injective α
    apply ContinuousMap.ext
    intro x
    obtain ⟨z, rfl⟩ := hπ x
    exact (compactHolderC2Graph_second_derivative α π u z).unique
      (by simpa only [hD] using compactHolderC2Graph_second_derivative α π v z)
  apply Subtype.ext
  exact Prod.ext hfun (Prod.ext hD hH)

lemma compactHolderC2Graph_contDiff_cover (α : ℝ≥0) (π : E → X)
    (hπ : Continuous π) (u : compactHolderC2Graph (F := F) α π) :
    ContDiff ℝ 2 (fun z ↦ u.val.1 (π z)) := by
  apply contDiff_succ_iff_hasFDerivAt.mpr
  refine ⟨fun z ↦ u.val.2.1 (π z), ?_, compactHolderC2Graph_first_derivative α π u⟩
  apply contDiff_one_iff_hasFDerivAt.mpr
  exact ⟨fun z ↦ compactHolderToContinuous α u.val.2.2 (π z),
    (compactHolderToContinuous α u.val.2.2).continuous.comp hπ,
    compactHolderC2Graph_second_derivative α π u⟩


/-- Store an actual continuous derivative pair and a full Holder Hessian. -/
def compactHolderC2OfDerivatives (α : ℝ≥0) (π : E → X)
    (f : C(X, F)) (D : C(X, E →L[ℝ] F)) (H : C(X, E →L[ℝ] (E →L[ℝ] F)))
    (hH : MemHolder α H)
    (hD : ∀ z, HasFDerivAt (fun w ↦ f (π w)) (D (π z)) z)
    (hDD : ∀ z, HasFDerivAt (fun w ↦ D (π w)) (H (π z)) z) :
    compactHolderC2Graph (F := F) α π :=
  ⟨(f, D, compactHolderOfMemHolder α H hH), hD, hDD⟩


end Generic

lemma costaCompactHolderSource_contDiff_cover (α : ℝ≥0) (u : CostaCompactHolderSource α) :
    ContDiff ℝ 2 (fun z ↦ u.val.1 (costaTorusProjection z)) :=
  compactHolderC2Graph_contDiff_cover α costaTorusProjection
    (isCoveringMap_costaTorusProjection.continuous) u

lemma costaCompactHolderSource_contMDiff (α : ℝ≥0) (u : CostaCompactHolderSource α) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 u.val.1 := by
  intro q
  apply contMDiffAt_iff.mpr
  refine ⟨u.val.1.continuous.continuousAt, ?_⟩
  have h := (costaCompactHolderSource_contDiff_cover α u).contDiffAt (x := Quotient.out q)
  apply ContDiffAt.contDiffWithinAt
  convert! h using 1
  · funext w
    change u.val.1 ((costaTorusChart q).symm w) = _
    rw [costaTorusChart_symm]
  · exact costaTorusChart_apply q

def costaHolderSourceToContinuous (α : ℝ≥0) :
    CostaCompactHolderSource α →L[ℝ] C(CostaParameterTorus, ℝ) :=
  compactHolderC2ToContinuous α costaTorusProjection

lemma costaHolderSourceToContinuous_injective (α : ℝ≥0) :
    Function.Injective (costaHolderSourceToContinuous α) :=
  compactHolderC2ToContinuous_injective α costaTorusProjection
    (fun q ↦ ⟨Quotient.out q, Quotient.out_eq q⟩)

def costaHolderSourceToCompactC2 (α : ℝ≥0) :
    CostaCompactHolderSource α →ₗ[ℝ] costaCompactC2ScalarDomain where
  toFun u := ⟨u.val.1, costaCompactHolderSource_contMDiff α u⟩
  map_add' u v := by apply Subtype.ext; rfl
  map_smul' c u := by apply Subtype.ext; rfl


def costaHolderSourceToHaarL2 (α : ℝ≥0) :
    CostaCompactHolderSource α →L[ℝ] CostaTorusHaarL2 :=
  costaContinuousToHaarL2.comp (costaHolderSourceToContinuous α)

lemma costaHolderSourceToHaarL2_injective (α : ℝ≥0) :
    Function.Injective (costaHolderSourceToHaarL2 α) :=
  costaContinuousToHaarL2_injective.comp (costaHolderSourceToContinuous_injective α)

lemma costaHolderSourceToHaarL2_compactC2 (α : ℝ≥0) (u : CostaCompactHolderSource α) :
    costaHolderSourceToHaarL2 α u =
      costaCompactC2ToHaarL2 (costaHolderSourceToCompactC2 α u) := rfl

end SteklovLean.Costa
