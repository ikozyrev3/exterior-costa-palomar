module

public import SteklovLean.Costa.OpenLiftDerivativeGraph
public import SteklovLean.Costa.PhysicalHoleHolderTarget

@[expose] public section

/-! Weighted two-jets with actual derivative compatibility on an open lift. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 3000000
namespace SteklovLean.Costa
open scoped Topology NNReal

section Generic
variable {X E F : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The first component stores u/w; the last stores the weighted Hessian
and its exact local difference quotients. -/
abbrev WeightedOpenTwoJet (α : ℝ≥0) (w : C(X, ℝ)) :=
  C(X, F) × (C(X, E →L[ℝ] F) ×
    ScaledLocalHolderSpace (F := E →L[ℝ] (E →L[ℝ] F)) α w)

def weightedOpenTwoJetFirst (α : ℝ≥0) (w : C(X, ℝ)) :
    WeightedOpenTwoJet (E := E) (F := F) α w →L[ℝ]
      (C(X, F) × C(X, E →L[ℝ] F)) :=
  ((localWeightedHolderScalarMultiplier w).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

def weightedOpenTwoJetSecond (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x) :
    WeightedOpenTwoJet (E := E) (F := F) α w →L[ℝ]
      (C(X, E →L[ℝ] F) × C(X, E →L[ℝ] (E →L[ℝ] F))) :=
  ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
    ((scaledLocalHolderToContinuous α w hw).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

def weightedOpenC2Graph (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (S : Set E) (π : S → X) :
    Submodule ℝ (WeightedOpenTwoJet (E := E) (F := F) α w) :=
  (openLiftDerivativeGraph S π).comap (weightedOpenTwoJetFirst α w).toLinearMap ⊓
    (openLiftDerivativeGraph S π).comap (weightedOpenTwoJetSecond α w hw).toLinearMap

omit [CompleteSpace F] in
lemma weightedOpenC2Graph_isClosed (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (S : Set E) (hS : IsOpen S) (π : S → X) :
    IsClosed (weightedOpenC2Graph (F := F) α w hw S π :
      Set (WeightedOpenTwoJet (E := E) (F := F) α w)) := by
  exact ((openLiftDerivativeGraph_isClosed (F := F) S hS π).preimage
    (weightedOpenTwoJetFirst α w).continuous).inter
    ((openLiftDerivativeGraph_isClosed (F := E →L[ℝ] F) S hS π).preimage
      (weightedOpenTwoJetSecond α w hw).continuous)

lemma weightedOpenC2Graph_complete (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (S : Set E) (hS : IsOpen S) (π : S → X) :
    CompleteSpace (weightedOpenC2Graph (F := F) α w hw S π) :=
  (weightedOpenC2Graph_isClosed α w hw S hS π).completeSpace_coe

omit [CompleteSpace F] in
lemma weightedOpenC2Graph_first_derivative (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (S : Set E) (π : S → X) (u : weightedOpenC2Graph (F := F) α w hw S π) (z : S) :
    HasFDerivAt (openLiftReading S π (localWeightedHolderScalarMultiplier w u.val.1))
      (u.val.2.1 (π z)) z.val := u.property.1 z

omit [CompleteSpace F] in
lemma weightedOpenC2Graph_second_derivative (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (S : Set E) (π : S → X) (u : weightedOpenC2Graph (F := F) α w hw S π) (z : S) :
    HasFDerivAt (openLiftReading S π u.val.2.1)
      (scaledLocalHolderToContinuous α w hw u.val.2.2 (π z)) z.val := u.property.2 z

omit [CompleteSpace F] in
lemma weightedOpenC2Graph_value_injective (α : ℝ≥0) (w : C(X, ℝ))
    (hw : ∀ x, 0 < w x) (S : Set E) (π : S → X) (hπ : DenseRange π) :
    Function.Injective (fun u : weightedOpenC2Graph (F := F) α w hw S π =>
      localWeightedHolderScalarMultiplier w u.val.1) := by
  intro u v huv
  change localWeightedHolderScalarMultiplier w u.val.1 =
    localWeightedHolderScalarMultiplier w v.val.1 at huv
  have hD : u.val.2.1 = v.val.2.1 := by
    apply openLiftDerivativeGraph_derivative_unique S π hπ u.property.1
    have hv := v.property.1
    change (localWeightedHolderScalarMultiplier w v.val.1, v.val.2.1) ∈
      openLiftDerivativeGraph S π at hv
    rw [← huv] at hv
    exact hv
  have hH : scaledLocalHolderToContinuous α w hw u.val.2.2 =
      scaledLocalHolderToContinuous α w hw v.val.2.2 := by
    apply openLiftDerivativeGraph_derivative_unique S π hπ u.property.2
    have hv := v.property.2
    change (v.val.2.1, scaledLocalHolderToContinuous α w hw v.val.2.2) ∈
      openLiftDerivativeGraph S π at hv
    rw [← hD] at hv
    exact hv
  have h0 : u.val.1 = v.val.1 := by
    ext x
    have hx := congrArg (fun f : C(X, F) => f x) huv
    change w x • u.val.1 x = w x • v.val.1 x at hx
    exact (smul_right_injective _ (hw x).ne') hx
  apply Subtype.ext
  exact Prod.ext h0 (Prod.ext hD (scaledLocalHolderToContinuous_injective α w hw hH))

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
lemma weightedOpenC2Graph_norm_iff (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (S : Set E) (π : S → X) (u : weightedOpenC2Graph (F := F) α w hw S π)
    (K : ℝ) (hK : 0 ≤ K) :
    ‖u‖ ≤ K ↔
      (∀ x, ‖u.val.1 x‖ ≤ K) ∧ (∀ x, ‖u.val.2.1 x‖ ≤ K) ∧
      (∀ x, w x * ‖scaledLocalHolderToContinuous α w hw u.val.2.2 x‖ ≤ K) ∧
      (∀ p : LocalWeightedHolderPairs X (fun x => w x / (8 * Real.pi)),
        ‖localWeightedHolderDifference α (fun x => w x ^ (1 + (α : ℝ)))
          (fun x => w x / (8 * Real.pi))
          (scaledLocalHolderToContinuous α w hw u.val.2.2) p‖ ≤ K) := by
  change max ‖u.val.1‖ (max ‖u.val.2.1‖ ‖u.val.2.2‖) ≤ K ↔ _
  rw [max_le_iff, max_le_iff]
  have h0 := ContinuousMap.norm_le u.val.1 hK
  have h1 := ContinuousMap.norm_le u.val.2.1 hK
  have h2 := scaledLocalHolderSpace_norm_iff α w hw u.val.2.2 K hK
  constructor
  · rintro ⟨hv, hD, hH⟩
    exact ⟨h0.mp hv, h1.mp hD, h2.mp hH⟩
  · rintro ⟨hv, hD, hH⟩
    exact ⟨h0.mpr hv, h1.mpr hD, h2.mpr hH⟩

end Generic

/-- Only the interior lift, without a cross-boundary extension. -/
def costaPhysicalHoleInteriorLift (ε : ℝ) : Set ℂ :=
  costaTorusProjection ⁻¹' interior (costaPhysicalHoleDomain ε)

lemma costaPhysicalHoleInteriorLift_isOpen (ε : ℝ) : IsOpen (costaPhysicalHoleInteriorLift ε) :=
  isOpen_interior.preimage isCoveringMap_costaTorusProjection.continuous

def costaPhysicalHoleInteriorReading (ε : ℝ) :
    costaPhysicalHoleInteriorLift ε → CostaPhysicalHoleCarrier ε :=
  fun z => ⟨costaTorusProjection z.val, interior_subset z.property⟩

/-- Actual weighted derivative-compatible jets on the closed physical hole
carrier. Identification with functions requires interior-density uniqueness. -/
abbrev CostaPhysicalHoleWeightedSource (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :=
  weightedOpenC2Graph (F := ℝ) α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε)
    (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε)

/-- The article source itself is the weight times the stored `u/weight`
coordinate. Keeping this readout explicit prevents confusing the Banach
coordinate with the geometric normal displacement. -/
def costaPhysicalHoleWeightedSourceValue
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    C(CostaPhysicalHoleCarrier ε, ℝ) :=
  localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1

@[simp] lemma costaPhysicalHoleWeightedSourceValue_apply
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) :
    costaPhysicalHoleWeightedSourceValue hHM ε hε α u q =
      costaPhysicalHoleWeight hHM ε q * u.val.1 q := by
  rfl

lemma costaPhysicalHoleWeightedSourceValue_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) :
    ‖costaPhysicalHoleWeightedSourceValue hHM ε hε α u q‖ ≤
      costaPhysicalHoleWeight hHM ε q * ‖u‖ := by
  have hw : 0 ≤ costaPhysicalHoleWeight hHM ε q := by
    simpa [costaPhysicalHoleWeight] using
      (costaArticleSaddleWeight_bounds hHM q.val).1
  rw [costaPhysicalHoleWeightedSourceValue_apply, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg hw]
  apply mul_le_mul_of_nonneg_left _ hw
  have hfirst : ‖u.val.1‖ ≤ ‖u‖ := by
    change ‖u.val.1‖ ≤ max ‖u.val.1‖ (max ‖u.val.2.1‖ ‖u.val.2.2‖)
    exact le_max_left _ _
  simpa only [Real.norm_eq_abs] using
    (u.val.1.norm_coe_le_norm q).trans hfirst

lemma costaPhysicalHoleWeightedSourceValue_continuous
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    Continuous (costaPhysicalHoleWeightedSourceValue hHM ε hε α u) := by
  exact (costaPhysicalHoleWeight hHM ε).continuous.mul u.val.1.continuous

instance costaPhysicalHoleWeightedSource_complete (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    CompleteSpace (CostaPhysicalHoleWeightedSource hHM ε hε α) :=
  weightedOpenC2Graph_complete α _ _ _ (costaPhysicalHoleInteriorLift_isOpen ε) _

end SteklovLean.Costa
