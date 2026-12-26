module

public import SteklovLean.Costa.ConvexBoundaryDerivatives
public import SteklovLean.Costa.WeightedSourceRegularity

@[expose] public section

/-! Pull continuous compact-carrier jets through a smooth one-sided coordinate
map. Interior derivative compatibility yields C2 on the closed coordinate set. -/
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

local instance boundaryJetGradientNormedAddCommGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance boundaryJetGradientNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance

omit [CompactSpace X] [NormedSpace ℝ E] in
lemma openLiftReading_restrict_eventuallyEq
    (U T : Set E) (hU : IsOpen U) (hUT : U ⊆ T) (π : T → X)
    (f : C(X, F)) {z : E} (hz : z ∈ U) :
    openLiftReading T π f =ᶠ[𝓝 z]
      openLiftReading U (fun y => π ⟨y.val, hUT y.property⟩) f := by
  filter_upwards [hU.mem_nhds hz] with y hy
  change openLiftReading T π f (⟨y, hUT hy⟩ : T).val =
    openLiftReading U (fun y => π ⟨y.val, hUT y.property⟩) f (⟨y, hy⟩ : U).val
  rw [openLiftReading_mem, openLiftReading_mem]

omit [CompactSpace X] in
lemma contDiffOn_two_pullback_closure_of_lifted_jets
    (U T : Set E) (hU : IsOpen U) (hUT : U ⊆ T) (π : T → X) (hπ : Continuous π)
    (f : C(X, F)) (D : C(X, E →L[ℝ] F)) (H : C(X, E →L[ℝ] (E →L[ℝ] F)))
    (hd : ∀ z : U, HasFDerivAt
      (openLiftReading U (fun y => π ⟨y.val, hUT y.property⟩) f)
      (D (π ⟨z.val, hUT z.property⟩)) z.val)
    (hdd : ∀ z : U, HasFDerivAt
      (openLiftReading U (fun y => π ⟨y.val, hUT y.property⟩) D)
      (H (π ⟨z.val, hUT z.property⟩)) z.val)
    (S V : Set G) (hS : IsOpen S) (hconv : Convex ℝ S) (hne : S.Nonempty)
    (hV : IsOpen V) (hSV : closure S ⊆ V)
    (ψ : G → E) (hψ : ContDiffOn ℝ 2 ψ V)
    (hψT : MapsTo ψ (closure S) T) (hψU : MapsTo ψ S U) :
    ContDiffOn ℝ 2 (openLiftReading T π f ∘ ψ) (closure S) := by
  let A : G → G →L[ℝ] E := fderiv ℝ ψ
  have hA : ContDiffOn ℝ 1 A (closure S) :=
    (hψ.fderiv_of_isOpen hV (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).mono hSV
  have hp : ContinuousOn ψ (closure S) := hψ.continuousOn.mono hSV
  have hf : ContinuousOn (openLiftReading T π f ∘ ψ) (closure S) :=
    (openLiftReading_continuousOn T π hπ f).comp hp hψT
  have hD : ContinuousOn (openLiftReading T π D ∘ ψ) (closure S) :=
    (openLiftReading_continuousOn T π hπ D).comp hp hψT
  have hH : ContinuousOn (openLiftReading T π H ∘ ψ) (closure S) :=
    (openLiftReading_continuousOn T π hπ H).comp hp hψT
  have hpsiD (x : G) (hx : x ∈ S) : HasFDerivAt ψ (A x) x :=
    ((hψ.differentiableOn (by norm_num)) x (hSV (subset_closure hx))).differentiableAt
      (hV.mem_nhds (hSV (subset_closure hx))) |>.hasFDerivAt
  have hdf (x : G) (hx : x ∈ S) :
      HasFDerivAt (openLiftReading T π f ∘ ψ)
        ((openLiftReading T π D (ψ x)).comp (A x)) x := by
    have hu := hd ⟨ψ x, hψU hx⟩
    have ht := hu.congr_of_eventuallyEq
      (openLiftReading_restrict_eventuallyEq U T hU hUT π f (hψU hx))
    have he := ht.comp x (hpsiD x hx)
    rw [show openLiftReading T π D (ψ x) = D (π ⟨ψ x, hUT (hψU hx)⟩) from
      openLiftReading_mem T π D ⟨ψ x, hUT (hψU hx)⟩]
    exact he
  have hdD (x : G) (hx : x ∈ S) :
      HasFDerivAt (openLiftReading T π D ∘ ψ)
        ((openLiftReading T π H (ψ x)).comp (A x)) x := by
    have hu := hdd ⟨ψ x, hψU hx⟩
    have ht := hu.congr_of_eventuallyEq
      (openLiftReading_restrict_eventuallyEq U T hU hUT π D (hψU hx))
    have he := ht.comp x (hpsiD x hx)
    rw [show openLiftReading T π H (ψ x) = H (π ⟨ψ x, hUT (hψU hx)⟩) from
      openLiftReading_mem T π H ⟨ψ x, hUT (hψU hx)⟩]
    exact he
  have huniq : UniqueDiffOn ℝ (closure S) :=
    uniqueDiffOn_convex hconv.closure (hne.mono hS.subset_interior_closure)
  have hDC1 : ContDiffOn ℝ 1 (openLiftReading T π D ∘ ψ) (closure S) := by
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0) huniq).mpr
    refine ⟨by norm_num, fun x => (openLiftReading T π H (ψ x)).comp (A x), ?_, ?_⟩
    · exact contDiffOn_zero.mpr (hH.clm_comp hA.continuousOn)
    · exact fun x hx => hasFDerivWithinAt_closure_of_continuous_derivative hS hconv hD
        (hH.clm_comp hA.continuousOn) hdD hx
  have hDC : ContDiffOn ℝ 1 (fun x => (openLiftReading T π D (ψ x)).comp (A x)) (closure S) :=
    hDC1.clm_comp hA
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 1) huniq).mpr
  refine ⟨by norm_num, _, hDC, ?_⟩
  exact fun x hx => hasFDerivWithinAt_closure_of_continuous_derivative hS hconv hf
    hDC.continuousOn hdf hx

end Generic

/-- Reads the closed physical domain, including actual boundary values. -/
def costaPhysicalHoleClosedLift (ε : ℝ) : Set ℂ :=
  costaTorusProjection ⁻¹' costaPhysicalHoleDomain ε

def costaPhysicalHoleClosedReading (ε : ℝ) :
    costaPhysicalHoleClosedLift ε → CostaPhysicalHoleCarrier ε :=
  fun z => ⟨costaTorusProjection z.val, z.property⟩

lemma costaPhysicalHoleClosedReading_continuous (ε : ℝ) :
    Continuous (costaPhysicalHoleClosedReading ε) :=
  (isCoveringMap_costaTorusProjection.continuous.comp continuous_subtype_val).subtype_mk _

lemma costaPhysicalHoleInteriorLift_subset_closed (ε : ℝ) :
    costaPhysicalHoleInteriorLift ε ⊆ costaPhysicalHoleClosedLift ε :=
  fun z hz => show costaTorusProjection z ∈ costaPhysicalHoleDomain ε from interior_subset hz

lemma costaPhysicalHoleWeightedSource_contDiffOn_coordinate_closure
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (S V : Set G) (hS : IsOpen S) (hconv : Convex ℝ S) (hne : S.Nonempty)
    (hV : IsOpen V) (hSV : closure S ⊆ V)
    (ψ : G → ℂ) (hψ : ContDiffOn ℝ 2 ψ V)
    (hψT : MapsTo ψ (closure S) (costaPhysicalHoleClosedLift ε))
    (hψU : MapsTo ψ S (costaPhysicalHoleInteriorLift ε)) :
    ContDiffOn ℝ 2 (openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1) ∘ ψ)
      (closure S) := by
  apply contDiffOn_two_pullback_closure_of_lifted_jets
    (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleClosedLift ε)
    (costaPhysicalHoleInteriorLift_isOpen ε) (costaPhysicalHoleInteriorLift_subset_closed ε)
    (costaPhysicalHoleClosedReading ε) (costaPhysicalHoleClosedReading_continuous ε)
    _ u.val.2.1 (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2)
    _ _ S V hS hconv hne hV hSV ψ hψ hψT hψU
  · exact u.property.1
  · exact u.property.2

end SteklovLean.Costa
