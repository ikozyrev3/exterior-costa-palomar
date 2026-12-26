module

public import SteklovLean.Costa.CompactHolderBanach

@[expose] public section

/-! Closed graphs of actual derivatives of compact functions lifted to a vector space.
The lift map is arbitrary; derivative compatibility is imposed at every point. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace SteklovLean.Costa
open Filter
open scoped Topology NNReal

section Generic
variable {X E F : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F] in
lemma compactMap_tendstoUniformly_lift {ι : Type*} {l : Filter ι}
    {u : ι → C(X, F)} {v : C(X, F)} (hu : Tendsto u l (𝓝 v)) (π : E → X) :
    TendstoUniformly (fun i z ↦ u i (π z)) (fun z ↦ v (π z)) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hu) ε hε] with i hi z
  exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := v) (g := u i) (π z)) (by simpa only [dist_comm] using hi)

omit [CompleteSpace F] in
lemma compactLift_hasFDerivAt_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    (π : E → X) {u : ι → C(X, F)} {v : C(X, F)}
    {D : ι → C(X, E →L[ℝ] F)} {A : C(X, E →L[ℝ] F)}
    (hu : Tendsto u l (𝓝 v)) (hD : Tendsto D l (𝓝 A))
    (h : ∀ i z, HasFDerivAt (fun w ↦ u i (π w)) (D i (π z)) z) (z : E) :
    HasFDerivAt (fun w ↦ v (π w)) (A (π z)) z := by
  apply hasFDerivAt_of_tendstoUniformly (compactMap_tendstoUniformly_lift hD π) h
  intro w
  exact ((ContinuousMap.evalCLM (R := ℝ) (π w)).continuous.tendsto v).comp hu

def compactLiftDerivativeGraph (π : E → X) :
    Submodule ℝ (C(X, F) × C(X, E →L[ℝ] F)) where
  carrier := {p | ∀ z, HasFDerivAt (fun w ↦ p.1 (π w)) (p.2 (π z)) z}
  zero_mem' := by intro z; simpa using (hasFDerivAt_const (𝕜 := ℝ) (0 : F) z)
  add_mem' := by intro p q hp hq z; exact (hp z).add (hq z)
  smul_mem' := by intro c p hp z; exact (hp z).const_smul c

lemma compactLiftDerivativeGraph_isClosed (π : E → X) :
    IsClosed (compactLiftDerivativeGraph (F := F) π :
      Set (C(X, F) × C(X, E →L[ℝ] F))) := by
  let : PseudoMetricSpace (C(X, F) × C(X, E →L[ℝ] F)) := inferInstance
  apply isSeqClosed_iff_isClosed.mp
  intro p q hp hq
  exact compactLift_hasFDerivAt_of_tendsto π
    (continuous_fst.tendsto q |>.comp hq)
    (continuous_snd.tendsto q |>.comp hq) hp


end Generic

section HolderJets
variable {X E F : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

abbrev CompactHolderTwoJet (α : ℝ≥0) :=
  C(X, F) × (C(X, E →L[ℝ] F) × CompactHolderSpace (X := X) (F := E →L[ℝ] (E →L[ℝ] F)) α)

def compactHolderTwoJetFirst (α : ℝ≥0) :
    CompactHolderTwoJet (X := X) (E := E) (F := F) α →L[ℝ]
      (C(X, F) × C(X, E →L[ℝ] F)) :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

def compactHolderTwoJetSecond (α : ℝ≥0) :
    CompactHolderTwoJet (X := X) (E := E) (F := F) α →L[ℝ]
      (C(X, E →L[ℝ] F) × C(X, E →L[ℝ] (E →L[ℝ] F))) :=
  ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
    ((compactHolderToContinuous α).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- Actual first and second derivative compatibility, with a full Holder Hessian. -/
def compactHolderC2Graph (α : ℝ≥0) (π : E → X) :
    Submodule ℝ (CompactHolderTwoJet (X := X) (E := E) (F := F) α) :=
  (compactLiftDerivativeGraph π).comap (compactHolderTwoJetFirst α).toLinearMap ⊓
    (compactLiftDerivativeGraph π).comap (compactHolderTwoJetSecond α).toLinearMap

lemma compactHolderC2Graph_isClosed (α : ℝ≥0) (π : E → X) :
    IsClosed (compactHolderC2Graph (F := F) α π :
      Set (CompactHolderTwoJet (X := X) (E := E) (F := F) α)) := by
  exact ((compactLiftDerivativeGraph_isClosed (F := F) π).preimage
    (compactHolderTwoJetFirst α).continuous).inter
    ((compactLiftDerivativeGraph_isClosed (F := E →L[ℝ] F) π).preimage
      (compactHolderTwoJetSecond α).continuous)

instance compactHolderC2Graph_complete (α : ℝ≥0) (π : E → X) :
    CompleteSpace (compactHolderC2Graph (F := F) α π) :=
  (compactHolderC2Graph_isClosed α π).completeSpace_coe

lemma compactHolderC2Graph_first_derivative (α : ℝ≥0) (π : E → X)
    (u : compactHolderC2Graph (F := F) α π) (z : E) :
    HasFDerivAt (fun w ↦ u.val.1 (π w)) (u.val.2.1 (π z)) z :=
  u.property.1 z

lemma compactHolderC2Graph_second_derivative (α : ℝ≥0) (π : E → X)
    (u : compactHolderC2Graph (F := F) α π) (z : E) :
    HasFDerivAt (fun w ↦ u.val.2.1 (π w))
      (compactHolderToContinuous α u.val.2.2 (π z)) z :=
  u.property.2 z

end HolderJets

/-- Full flat-cover C2 Holder jets on the actual Costa parameter torus. -/
abbrev CostaCompactHolderSource (α : ℝ≥0) :=
  compactHolderC2Graph (F := ℝ) α costaTorusProjection


end SteklovLean.Costa
