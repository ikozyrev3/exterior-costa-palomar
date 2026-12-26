module

public import SteklovLean.Costa.FiniteArclengthCover
public import SteklovLean.Costa.IntervalHolderDerivativeGraph

@[expose] public section

/-! Closed global compatibility graphs for full C1alpha interval data.
The global value is an actual continuous function, not a formal jet. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace SteklovLean.Costa
open Filter Set Manifold Bundle
open scoped Topology NNReal ContDiff Manifold Bundle

section Cover
variable {M ι : Type*} [TopologicalSpace M] [CompactSpace M] [Fintype ι]
variable (r : ι → ℝ) (hr : ∀ i, 0 < r i) (α : ℝ≥0)

abbrev BoundaryHolderJetFamily :=
  (i : ι) → intervalHolderC1Graph (-r i) (r i) (by linarith [hr i]) α

def chartHolderBoundaryGraph (c : ι → OpenPartialHomeomorph M ℝ) :
    Submodule ℝ (C(M, ℝ) × BoundaryHolderJetFamily r hr α) where
  carrier := {p | ∀ i (t : Icc (-r i) (r i)), p.1 ((c i).symm t) =
    intervalHolderC1ToContinuous (-r i) (r i) (by linarith [hr i]) α (p.2 i) t}
  zero_mem' := by intro i t; rfl
  add_mem' := by
    intro p q hp hq i t
    change p.1 ((c i).symm t) + q.1 ((c i).symm t) = _
    rw [hp i t, hq i t]
    rfl
  smul_mem' := by
    intro k p hp i t
    change k * p.1 ((c i).symm t) = _
    rw [hp i t]
    rfl

omit [CompactSpace M] [Fintype ι] in
lemma chartHolderBoundaryGraph_isClosed (c : ι → OpenPartialHomeomorph M ℝ) :
    IsClosed (chartHolderBoundaryGraph r hr α c :
      Set (C(M, ℝ) × BoundaryHolderJetFamily r hr α)) := by
  have he : (chartHolderBoundaryGraph r hr α c :
      Set (C(M, ℝ) × BoundaryHolderJetFamily r hr α)) =
      ⋂ i, ⋂ t : Icc (-r i) (r i),
        {p : C(M, ℝ) × BoundaryHolderJetFamily r hr α |
          p.1 ((c i).symm t) =
            intervalHolderC1ToContinuous (-r i) (r i) (by linarith [hr i]) α (p.2 i) t} := by
    ext p
    simp only [mem_iInter, mem_ofPred_eq]
    rfl
  rw [he]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro t
  exact isClosed_eq
    ((ContinuousMap.evalCLM (R := ℝ) ((c i).symm t)).continuous.comp continuous_fst)
    ((ContinuousMap.evalCLM (R := ℝ) t).continuous.comp
      ((intervalHolderC1ToContinuous (-r i) (r i) (by linarith [hr i]) α).continuous.comp
        ((continuous_apply i).comp continuous_snd)))

instance chartHolderBoundaryGraph_complete (c : ι → OpenPartialHomeomorph M ℝ) :
    CompleteSpace (chartHolderBoundaryGraph r hr α c) :=
  (chartHolderBoundaryGraph_isClosed r hr α c).completeSpace_coe

def chartHolderBoundaryToContinuous (c : ι → OpenPartialHomeomorph M ℝ) :
    chartHolderBoundaryGraph r hr α c →L[ℝ] C(M, ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (chartHolderBoundaryGraph r hr α c).subtypeL

omit [CompactSpace M] [Fintype ι] in
lemma chartHolderBoundaryToContinuous_injective (c : ι → OpenPartialHomeomorph M ℝ) :
    Function.Injective (chartHolderBoundaryToContinuous r hr α c) := by
  intro u v huv
  have hf : u.val.1 = v.val.1 := huv
  apply Subtype.ext
  apply Prod.ext hf
  funext i
  apply intervalHolderC1ToContinuous_injective (-r i) (r i)
    (by linarith [hr i]) (by linarith [hr i]) α
  apply ContinuousMap.ext
  intro t
  exact (u.property i t).symm.trans
    ((congrArg (fun f : C(M, ℝ) => f ((c i).symm t)) hf).trans (v.property i t))

instance chartHolderBoundaryGraph_normedAddCommGroup (c : ι → OpenPartialHomeomorph M ℝ) :
    NormedAddCommGroup (chartHolderBoundaryGraph r hr α c) :=
  letI : NormedAddCommGroup (C(M, ℝ) × BoundaryHolderJetFamily r hr α) := inferInstance
  Submodule.normedAddCommGroup (chartHolderBoundaryGraph r hr α c)

instance chartHolderBoundaryGraph_normedSpace (c : ι → OpenPartialHomeomorph M ℝ) :
    NormedSpace ℝ (chartHolderBoundaryGraph r hr α c) := by
  letI : NormedAddCommGroup (BoundaryHolderJetFamily r hr α) := inferInstance
  letI : NormedSpace ℝ (BoundaryHolderJetFamily r hr α) := inferInstance
  letI : NormedAddCommGroup (C(M, ℝ) × BoundaryHolderJetFamily r hr α) := inferInstance
  letI : NormedSpace ℝ (C(M, ℝ) × BoundaryHolderJetFamily r hr α) := inferInstance
  exact Submodule.normedSpace (chartHolderBoundaryGraph r hr α c)


omit [CompactSpace M] [Fintype ι] in
lemma chartHolderBoundary_hasDerivAt (c : ι → OpenPartialHomeomorph M ℝ)
    (u : chartHolderBoundaryGraph r hr α c) (i : ι) (x : ℝ)
    (hx : x ∈ Ioo (-r i) (r i)) :
    HasDerivAt (chartHolderBoundaryToContinuous r hr α c u ∘ (c i).symm)
      (compactHolderToContinuous α
        (intervalHolderC1Derivative (-r i) (r i) (by linarith [hr i]) α (u.val.2 i))
        (projIcc (-r i) (r i) (by linarith [hr i]) x)) x := by
  apply (intervalHolderC1_hasDerivAt (-r i) (r i) (by linarith [hr i]) α (u.val.2 i) x hx).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  have he := u.property i (projIcc (-r i) (r i) (by linarith [hr i]) t)
  rw [projIcc_of_mem _ ⟨le_of_lt ht.1, le_of_lt ht.2⟩] at he
  rw [projIcc_of_mem _ ⟨le_of_lt ht.1, le_of_lt ht.2⟩]
  exact he

lemma chartHolderBoundary_norm_eq_local_family (c : ι → OpenPartialHomeomorph M ℝ)
    (hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i))
    (u : chartHolderBoundaryGraph r hr α c) : ‖u‖ = ‖u.val.2‖ := by
  have hnorm : ‖u.val.1‖ ≤ ‖u.val.2‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro p
    obtain ⟨i, hp⟩ := hcover p
    let t : Icc (-r i) (r i) := ⟨c i p, le_of_lt hp.2.1, le_of_lt hp.2.2⟩
    have he := u.property i t
    change u.val.1 ((c i).symm (c i p)) = _ at he
    rw [(c i).left_inv hp.1] at he
    rw [he]
    exact (ContinuousMap.norm_coe_le_norm _ t).trans
      ((intervalHolderC1_value_norm_le (-r i) (r i) (by linarith [hr i]) α (u.val.2 i)).trans
        (norm_le_pi_norm u.val.2 i))
  change ‖u.val‖ = _
  rw [Prod.norm_def, max_eq_right hnorm]

def chartHolderBoundaryOfLocalDerivatives (c : ι → OpenPartialHomeomorph M ℝ)
    (hsub : ∀ i, Icc (-r i) (r i) ⊆ (c i).target) (f : C(M, ℝ))
    (D : (i : ι) → CompactHolderSpace (X := Icc (-r i) (r i)) (F := ℝ) α)
    (hD : ∀ i (x : ℝ) (hx : x ∈ Ioo (-r i) (r i)), HasDerivAt (f ∘ (c i).symm)
      (compactHolderToContinuous α (D i) ⟨x, le_of_lt hx.1, le_of_lt hx.2⟩) x) :
    chartHolderBoundaryGraph r hr α c := by
  let v : BoundaryHolderJetFamily r hr α := fun i =>
    intervalHolderC1OfHasDerivAt (-r i) (r i) (by linarith [hr i]) α
      (f ∘ (c i).symm) (f.continuous.comp_continuousOn ((c i).symm.continuousOn.mono (hsub i)))
      (D i) (hD i)
  exact ⟨(f, v), fun i t => rfl⟩

end Cover
set_option maxHeartbeats 800000 in
lemma costaBoundary_exists_complete_Holder_compatibility_graph
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
    let := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
    ∃ (s : Finset (CostaPhysicalHoleBoundary ε))
      (c : CostaPhysicalHoleBoundary ε → OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ)
      (r : CostaPhysicalHoleBoundary ε → ℝ) (hr : ∀ q, 0 < r q),
      (∀ q, q ∈ (c q).source ∧ c q q = 0 ∧
        c q ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) ∧
        (∀ u ∈ (c q).target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (c q).symm u 1‖ = 1) ∧
        Icc (-r q) (r q) ⊆ (c q).target) ∧
      (∀ p, ∃ q : s, p ∈ boundaryChartOpenCore (c q) (r q)) ∧
      (∀ α : ℝ≥0,
        CompleteSpace (chartHolderBoundaryGraph (fun q : s => r q) (fun q => hr q) α (fun q => c q)) ∧
        Function.Injective (chartHolderBoundaryToContinuous
          (fun q : s => r q) (fun q => hr q) α (fun q => c q))) := by
  classical
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
  obtain ⟨s, c, r, hp, hcover, _⟩ :=
    costaBoundary_exists_finite_buffered_arclength_cover hHM ε hε hερ
  refine ⟨s, c, r, fun q => (hp q).1, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨hr, hq, hzero, hc, hu, hbuffer⟩ := hp q
    refine ⟨hq, hzero, hc, hu, fun x hx => hbuffer ?_⟩
    constructor <;> linarith [hx.1, hx.2]
  · intro p
    obtain ⟨q, hqs, hq⟩ := hcover p
    exact ⟨⟨q, hqs⟩, hq⟩
  · intro α
    exact ⟨inferInstance, chartHolderBoundaryToContinuous_injective _ _ _ _⟩

end SteklovLean.Costa
