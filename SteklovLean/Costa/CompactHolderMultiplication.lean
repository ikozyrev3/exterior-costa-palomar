module

public import SteklovLean.Costa.CompactHolderBanach

@[expose] public section

/-! Bounded multiplication on the full scalar Holder carrier. -/
noncomputable section
namespace SteklovLean.Costa
open scoped NNReal
section Scalar
variable {X : Type*} [MetricSpace X] [CompactSpace X]

lemma compactHolderScalar_norm_apply_le (α : ℝ≥0)
    (u : CompactHolderSpace (X := X) (F := ℝ) α) (x : X) :
    ‖compactHolderToContinuous α u x‖ ≤ ‖u‖ :=
  ((compactHolderToContinuous α u).norm_coe_le_norm x).trans (compactHolderToContinuous_norm_le α u)

lemma compactHolderScalar_dist_le (α : ℝ≥0)
    (u : CompactHolderSpace (X := X) (F := ℝ) α) (x y : X) :
    dist (compactHolderToContinuous α u x) (compactHolderToContinuous α u y) ≤
      ‖u‖ * dist x y ^ (α : ℝ) :=
  (compactHolderSpace_pair_bound α u x y).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))

lemma compactHolderScalarMul_holderWith (α : ℝ≥0)
    (u v : CompactHolderSpace (X := X) (F := ℝ) α) :
    HolderWith (2 * ‖u‖₊ * ‖v‖₊) α
      (compactHolderToContinuous α u * compactHolderToContinuous α v) := by
  apply compactHolderWith_of_dist_bound
  intro x y
  let f := compactHolderToContinuous α u
  let g := compactHolderToContinuous α v
  change dist (f x * g x) (f y * g y) ≤ _
  have he : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
  rw [dist_eq_norm, he]
  calc
    _ ≤ ‖f x * (g x - g y)‖ + ‖(f x - f y) * g y‖ := norm_add_le _ _
    _ = ‖f x‖ * dist (g x) (g y) + dist (f x) (f y) * ‖g y‖ := by
      rw [norm_mul, norm_mul, dist_eq_norm, dist_eq_norm]
    _ ≤ ‖u‖ * (‖v‖ * dist x y ^ (α : ℝ)) +
        (‖u‖ * dist x y ^ (α : ℝ)) * ‖v‖ :=
      add_le_add
        (mul_le_mul (compactHolderScalar_norm_apply_le α u x)
          (compactHolderScalar_dist_le α v x y) dist_nonneg (norm_nonneg u))
        (mul_le_mul (compactHolderScalar_dist_le α u x y)
          (compactHolderScalar_norm_apply_le α v y) (norm_nonneg _) (by positivity))
    _ = _ := by simp only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnnorm]; ring

def compactHolderScalarMul (α : ℝ≥0)
    (u v : CompactHolderSpace (X := X) (F := ℝ) α) :
    CompactHolderSpace (X := X) (F := ℝ) α :=
  compactHolderOfMemHolder α (compactHolderToContinuous α u * compactHolderToContinuous α v)
    (compactHolderScalarMul_holderWith α u v).memHolder


lemma compactHolderScalarMul_norm_le (α : ℝ≥0)
    (u v : CompactHolderSpace (X := X) (F := ℝ) α) :
    ‖compactHolderScalarMul α u v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  rw [compactHolderSpace_norm_eq]
  apply max_le
  · apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    change ‖compactHolderToContinuous α u x * compactHolderToContinuous α v x‖ ≤ _
    rw [norm_mul]
    have h := mul_le_mul (compactHolderScalar_norm_apply_le α u x)
      (compactHolderScalar_norm_apply_le α v x) (norm_nonneg _) (norm_nonneg u)
    nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v)]
  · exact_mod_cast (compactHolderScalarMul_holderWith α u v).nnholderNorm_le

def compactHolderScalarMulCLM (α : ℝ≥0)
    (u : CompactHolderSpace (X := X) (F := ℝ) α) :
    CompactHolderSpace (X := X) (F := ℝ) α →L[ℝ] CompactHolderSpace (X := X) (F := ℝ) α :=
  LinearMap.mkContinuous
    { toFun := compactHolderScalarMul α u
      map_add' := by
        intro v w
        apply compactHolderToContinuous_injective α
        apply ContinuousMap.ext
        intro x
        exact mul_add _ _ _
      map_smul' := by
        intro c v
        apply compactHolderToContinuous_injective α
        apply ContinuousMap.ext
        intro x
        change u.val.1 x * (c * v.val.1 x) = c * (u.val.1 x * v.val.1 x)
        ring }
    (2 * ‖u‖) (compactHolderScalarMul_norm_le α u)

end Scalar
end SteklovLean.Costa
