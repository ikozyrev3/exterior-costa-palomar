module

public import SteklovLean.Costa.CompactHolderIntrinsic
public import SteklovLean.Costa.CompactHolderSourceLipschitz
public import SteklovLean.Costa.CompactProductGraphEstimate

@[expose] public section

/-! Full Holder regularity of the actual compactified geometric potential. -/
noncomputable section
namespace SteklovLean.Costa
open scoped NNReal

lemma compactLipschitz_holderWith {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] (f : X → F) (C : ℝ≥0)
    (hf : LipschitzWith C f) (hb : ∀ x, ‖f x‖ ≤ (C : ℝ))
    (α : ℝ≥0) (hα : α ≤ 1) : HolderWith (2 * C) α f := by
  apply compactHolderWith_of_dist_bound
  intro x y
  change dist _ _ ≤ (2 * (C : ℝ)) * dist x y ^ (α : ℝ)
  by_cases hxy : x = y
  · subst y
    simp only [dist_self]
    positivity
  have hd : 0 < dist x y := dist_pos.mpr hxy
  by_cases hsmall : dist x y ≤ 1
  · have hp : dist x y ≤ dist x y ^ (α : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd hsmall
        (show (α : ℝ) ≤ 1 by exact_mod_cast hα)
    calc
      _ ≤ (C : ℝ) * dist x y := hf.dist_le_mul x y
      _ ≤ (C : ℝ) * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_left hp C.coe_nonneg
      _ ≤ _ := by nlinarith [mul_nonneg C.coe_nonneg (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) (α : ℝ))]
  · have hp : 1 ≤ dist x y ^ (α : ℝ) := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
        (le_of_not_ge hsmall) α.coe_nonneg
    have h : dist (f x) (f y) ≤ 2 * (C : ℝ) := by
      calc
        _ ≤ ‖f x‖ + ‖f y‖ := dist_le_norm_add_norm _ _
        _ ≤ (C : ℝ) + (C : ℝ) := add_le_add (hb x) (hb y)
        _ = _ := by ring
    exact h.trans (le_mul_of_one_le_right (by positivity) hp)

lemma costaCompactC2_lipschitz (u : costaCompactC2ScalarDomain) :
    LipschitzWith ‖costaCompactC2Gradient u‖₊ u.val := by
  apply costaTorus_lipschitz_of_cover
  apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
  · intro z
    exact (costaCompactC2Gradient_hasFDerivAt u z).differentiableAt
  · intro z
    change ‖fderiv ℝ (u.val ∘ costaTorusProjection) z‖₊ ≤ _
    rw [(costaCompactC2Gradient_hasFDerivAt u z).fderiv]
    exact_mod_cast (costaCompactC2Gradient u).norm_coe_le_norm (costaTorusProjection z)

lemma costaCompactC2_memHolder (α : ℝ≥0) (hα : α ≤ 1) (u : costaCompactC2ScalarDomain) :
    MemHolder α u.val := by
  let C : ℝ≥0 := ‖costaCompactC2Gradient u‖₊ + ‖costaCompactC2ContinuousInclusion u‖₊
  have hL : LipschitzWith C u.val :=
    (costaCompactC2_lipschitz u).weaken (le_add_of_nonneg_right (by positivity))
  apply (compactLipschitz_holderWith u.val C hL ?_ α hα).memHolder
  intro q
  exact ((costaCompactC2ContinuousInclusion u).norm_coe_le_norm q).trans
    (by change _ ≤ ‖costaCompactC2Gradient u‖ + ‖costaCompactC2ContinuousInclusion u‖; exact le_add_of_nonneg_left (norm_nonneg (costaCompactC2Gradient u)))

def costaCompactifiedPotentialHolder (α : ℝ≥0) (hα : α ≤ 1) : CostaCompactHolderTarget α :=
  compactHolderOfMemHolder α (costaCompactC2ContinuousInclusion costaCompactPotentialScalar)
    (costaCompactC2_memHolder α hα costaCompactPotentialScalar)


lemma costaCompactifiedPotential_memHolder (α : ℝ≥0) (hα : α ≤ 1) :
    MemHolder α costaCompactifiedPotential :=
  costaCompactC2_memHolder α hα costaCompactPotentialScalar

end SteklovLean.Costa
