module

public import SteklovLean.Costa.CompactHolderBanach

@[expose] public section

/-! Bounded linear postcomposition on the full compact Holder space. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace SteklovLean.Costa
open scoped NNReal ENNReal
section Generic
variable {X F G : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def compactHolderPostContinuous (α : ℝ≥0) (L : F →L[ℝ] G)
    (u : CompactHolderSpace (X := X) (F := F) α) : C(X, G) :=
  ⟨fun x ↦ L (compactHolderToContinuous α u x),
    L.continuous.comp (compactHolderToContinuous α u).continuous⟩

lemma compactHolderPost_holderWith (α : ℝ≥0) (L : F →L[ℝ] G)
    (u : CompactHolderSpace (X := X) (F := F) α) :
    HolderWith (‖L‖₊ * ‖u.val.2‖₊) α (compactHolderPostContinuous α L u) := by
  apply compactHolderWith_of_dist_bound
  intro x y
  change dist (L (compactHolderToContinuous α u x)) (L (compactHolderToContinuous α u y)) ≤ _
  calc
    _ ≤ ‖L‖ * dist (compactHolderToContinuous α u x) (compactHolderToContinuous α u y) := by
      simpa only [dist_eq_norm, ← map_sub] using L.le_opNorm
        (compactHolderToContinuous α u x - compactHolderToContinuous α u y)
    _ ≤ ‖L‖ * (‖u.val.2‖ * dist x y ^ (α : ℝ)) :=
      mul_le_mul_of_nonneg_left (compactHolderSpace_pair_bound α u x y) (norm_nonneg L)
    _ = _ := by simp only [NNReal.coe_mul, coe_nnnorm]; ring

def compactHolderPost (α : ℝ≥0) (L : F →L[ℝ] G)
    (u : CompactHolderSpace (X := X) (F := F) α) :
    CompactHolderSpace (X := X) (F := G) α :=
  compactHolderOfMemHolder α (compactHolderPostContinuous α L u)
    (compactHolderPost_holderWith α L u).memHolder


lemma compactHolderPost_norm_le (α : ℝ≥0) (L : F →L[ℝ] G)
    (u : CompactHolderSpace (X := X) (F := F) α) :
    ‖compactHolderPost α L u‖ ≤ ‖L‖ * ‖u‖ := by
  rw [compactHolderSpace_norm_eq]
  apply max_le
  · apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg L) (norm_nonneg u))).mpr
    intro x
    calc
      _ ≤ ‖L‖ * ‖compactHolderToContinuous α u x‖ := L.le_opNorm _
      _ ≤ ‖L‖ * ‖u‖ := mul_le_mul_of_nonneg_left
        ((compactHolderToContinuous α u).norm_coe_le_norm x |>.trans (compactHolderToContinuous_norm_le α u)) (norm_nonneg L)
  · have h := (compactHolderPost_holderWith α L u).nnholderNorm_le
    have h' : (nnHolderNorm α (compactHolderPostContinuous α L u) : ℝ) ≤
        ‖L‖ * ‖u.val.2‖ := by exact_mod_cast h
    exact h'.trans (mul_le_mul_of_nonneg_left (by
      change ‖u.val.2‖ ≤ ‖u.val‖
      exact le_max_right _ _) (norm_nonneg L))

def compactHolderPostCLM (α : ℝ≥0) (L : F →L[ℝ] G) :
    CompactHolderSpace (X := X) (F := F) α →L[ℝ]
      CompactHolderSpace (X := X) (F := G) α :=
  LinearMap.mkContinuous
    { toFun := compactHolderPost α L
      map_add' := by
        intro u v
        apply compactHolderToContinuous_injective α
        apply ContinuousMap.ext
        intro x
        exact L.map_add _ _
      map_smul' := by
        intro c u
        apply compactHolderToContinuous_injective α
        apply ContinuousMap.ext
        intro x
        exact L.map_smul c _ }
    ‖L‖ (compactHolderPost_norm_le α L)

end Generic
end SteklovLean.Costa
