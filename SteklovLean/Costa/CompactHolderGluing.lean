module

public import SteklovLean.Costa.CompactHolderBanach

@[expose] public section

/-! Global Holder estimates from actual open covers of compact metric carriers. -/
noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped Topology NNReal

variable {F : Type*} [NormedAddCommGroup F]

/-- Quantitative gluing with a specified ball-cover radius. The radius is
geometric data independent of the function and its local Holder constant. -/
lemma holder_gluing_bound_of_ball_cover
    {X : Type*} [MetricSpace X] [CompactSpace X] {ι : Sort*}
    (U : ι → Set X) (δ : ℝ) (hδ : 0 < δ)
    (hball : ∀ x : X, ∃ i, ball x δ ⊆ U i)
    (α C : ℝ≥0) (f : C(X, F)) (hf : ∀ i, HolderOnWith C α f (U i)) :
    MemHolder α f ∧ (nnHolderNorm α f : ℝ) ≤
      (C : ℝ) + (2 * ‖f‖) / δ ^ (α : ℝ) := by
  have hδpow : 0 < δ ^ (α : ℝ) := Real.rpow_pos_of_pos hδ _
  let D : ℝ := (2 * ‖f‖) / δ ^ (α : ℝ)
  have hD : 0 ≤ D := div_nonneg (by positivity) hδpow.le
  let K : ℝ≥0 := C + ⟨D, hD⟩
  have hK : HolderWith K α f := by
    apply compactHolderWith_of_dist_bound
    intro x y
    by_cases hnear : dist x y < δ
    · obtain ⟨i, hi⟩ := hball x
      have hx : x ∈ U i := hi (mem_ball_self hδ)
      have hy : y ∈ U i := hi (by simpa only [mem_ball, dist_comm] using hnear)
      exact ((hf i).dist_le hx hy).trans
        (mul_le_mul_of_nonneg_right (by change (C : ℝ) ≤ C + D; linarith)
          (Real.rpow_nonneg dist_nonneg _))
    · have hd : δ ≤ dist x y := le_of_not_gt hnear
      have hpow : δ ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) :=
        Real.rpow_le_rpow hδ.le hd α.coe_nonneg
      have hbound : dist (f x) (f y) ≤ 2 * ‖f‖ := by
        calc
          dist (f x) (f y) ≤ ‖f x‖ + ‖f y‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (ContinuousMap.norm_coe_le_norm f x)
            (ContinuousMap.norm_coe_le_norm f y)
          _ = 2 * ‖f‖ := by ring
      calc
        dist (f x) (f y) ≤ 2 * ‖f‖ := hbound
        _ = D * δ ^ (α : ℝ) := by dsimp [D]; field_simp
        _ ≤ D * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_left hpow hD
        _ ≤ (K : ℝ) * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (by change D ≤ (C : ℝ) + D; exact le_add_of_nonneg_left C.coe_nonneg)
            (Real.rpow_nonneg dist_nonneg _)
  refine ⟨hK.memHolder, ?_⟩
  exact_mod_cast hK.nnholderNorm_le

/-- One radius works simultaneously for all functions and all common local
Holder constants on the given open cover. -/
lemma compact_holder_gluing_bound
    {X : Type*} [MetricSpace X] [CompactSpace X] {ι : Sort*}
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (α C : ℝ≥0) (f : C(X, F)),
      (∀ i, HolderOnWith C α f (U i)) →
      MemHolder α f ∧ (nnHolderNorm α f : ℝ) ≤
        (C : ℝ) + (2 * ‖f‖) / δ ^ (α : ℝ) := by
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hcover
  exact ⟨δ, hδ, fun α C f hf => holder_gluing_bound_of_ball_cover U δ hδ
    (fun x => hball x (mem_univ x)) α C f hf⟩


/-- A fixed geometric cover with local constants proportional to N gives
a global best-seminorm bound proportional to N, simultaneously for all f. -/
lemma compact_holder_gluing_scaled_bound
    {X : Type*} [MetricSpace X] [CompactSpace X] {ι : Type*}
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i)
    (α : ℝ≥0) (B : ι → ℝ≥0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : C(X, F)) (N : ℝ≥0), ‖f‖ ≤ (N : ℝ) →
      (∀ i, HolderOnWith (B i * N) α f (U i)) →
      (nnHolderNorm α f : ℝ) ≤ A * N := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  have hcover' : univ ⊆ ⋃ i : t, U i := by
    simpa only [iUnion_subtype, Finset.mem_coe] using ht
  obtain ⟨δ, hδ, hbound⟩ := compact_holder_gluing_bound (F := F) (fun i : t => U i)
    (fun i => hU i) hcover'
  let B₀ : ℝ≥0 := t.sup B
  refine ⟨(B₀ : ℝ) + 2 / δ ^ (α : ℝ), by positivity, ?_⟩
  intro f N hN hf
  have hlocal : ∀ i : t, HolderOnWith (B₀ * N) α f (U i) :=
    fun i => (hf i).mono_const (mul_le_mul_of_nonneg_right (Finset.le_sup i.property) (show 0 ≤ N from zero_le))
  have he := (hbound α (B₀ * N) f hlocal).2
  simp only [NNReal.coe_mul] at he
  calc
    (nnHolderNorm α f : ℝ) ≤ B₀ * (N : ℝ) + 2 * ‖f‖ / δ ^ (α : ℝ) := he
    _ ≤ B₀ * (N : ℝ) + 2 * (N : ℝ) / δ ^ (α : ℝ) := by
      gcongr
    _ = ((B₀ : ℝ) + 2 / δ ^ (α : ℝ)) * N := by ring


/-- A common local Holder constant on an open cover of a compact carrier
implies a global Holder estimate. -/
lemma compact_holder_gluing_uniform
    {X : Type*} [MetricSpace X] [CompactSpace X] {ι : Sort*}
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i)
    (α C : ℝ≥0) (f : C(X, F)) (hf : ∀ i, HolderOnWith C α f (U i)) :
    MemHolder α f := by
  obtain ⟨δ, _, hbound⟩ := compact_holder_gluing_bound (F := F) U hU hcover
  exact (hbound α C f hf).1

/-- Compactness also removes any need for a uniform local constant:
only finitely many members of the given open cover are used. -/
lemma compact_holder_gluing
    {X : Type*} [MetricSpace X] [CompactSpace X] {ι : Type*}
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i)
    (α : ℝ≥0) (C : ι → ℝ≥0) (f : C(X, F))
    (hf : ∀ i, HolderOnWith (C i) α f (U i)) : MemHolder α f := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  have hcover' : univ ⊆ ⋃ i : t, U i := by
    simpa only [iUnion_subtype, Finset.mem_coe] using ht
  apply compact_holder_gluing_uniform (fun i : t => U i) (fun i => hU i)
    hcover' α (t.sup C) f
  intro i
  exact (hf i).mono_const (Finset.le_sup i.property)

lemma compact_memHolder_of_locally_holder
    {X : Type*} [MetricSpace X] [CompactSpace X] (α : ℝ≥0) (f : C(X, F))
    (hf : ∀ q : X, ∃ U : Set X, IsOpen U ∧ q ∈ U ∧
      ∃ C : ℝ≥0, HolderOnWith C α f U) : MemHolder α f := by
  classical
  choose U hU hq C hC using hf
  apply compact_holder_gluing U hU _ α C f hC
  intro x _
  exact mem_iUnion.mpr ⟨x, hq x⟩

end SteklovLean.Costa
