module

public import SteklovLean.Costa.CompactHolderSourceAdapters

@[expose] public section

/-! Mean-value control on the actual covering plane and actual quotient metric. -/
noncomputable section
namespace SteklovLean.Costa
open scoped NNReal

lemma costaHolderSource_cover_lipschitz (α : ℝ≥0) (u : CostaCompactHolderSource α) :
    LipschitzWith ‖u‖₊ (fun z ↦ u.val.1 (costaTorusProjection z)) := by
  apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
  · intro z
    exact (compactHolderC2Graph_first_derivative α costaTorusProjection u z).differentiableAt
  · intro z
    rw [(compactHolderC2Graph_first_derivative α costaTorusProjection u z).fderiv]
    change ‖u.val.2.1 (costaTorusProjection z)‖₊ ≤ ‖u‖₊
    exact_mod_cast ((u.val.2.1.norm_coe_le_norm (costaTorusProjection z)).trans
      ((le_max_left _ _).trans (le_max_right _ _) : ‖u.val.2.1‖ ≤ ‖u‖))

lemma costaTorus_lipschitz_of_cover {F : Type*} [PseudoMetricSpace F]
    (f : CostaParameterTorus → F) (C : ℝ≥0)
    (hf : LipschitzWith C (fun z ↦ f (costaTorusProjection z))) : LipschitzWith C f := by
  apply LipschitzWith.of_dist_le_mul
  intro q r
  by_cases hC : C = 0
  · have h := hf.dist_le_mul (Quotient.out q) (Quotient.out r)
    simpa only [costaTorusProjection, Quotient.out_eq, hC, NNReal.coe_zero, zero_mul] using h
  · have hpos : 0 < (C : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC)
    have hb : dist (f q) (f r) / (C : ℝ) ≤ ‖q - r‖ := by
      apply (QuotientAddGroup.le_norm_iff (S := squareLattice.toAddSubgroup) (x := q - r)).mpr
      intro z hz
      have he : costaTorusProjection (z + Quotient.out r) = q := by
        change (z : CostaParameterTorus) + ((Quotient.out r : ℂ) : CostaParameterTorus) = q
        have hr : ((Quotient.out r : ℂ) : CostaParameterTorus) = r := Quotient.out_eq r
        rw [hr, hz]
        abel
      have h := hf.dist_le_mul (z + Quotient.out r) (Quotient.out r)
      rw [he] at h
      have h' : dist (f q) (f r) ≤ (C : ℝ) * ‖z‖ := by
        simpa only [costaTorusProjection, Quotient.out_eq, dist_eq_norm, add_sub_cancel_right] using h
      exact (div_le_iff₀ hpos).mpr (by simpa only [mul_comm] using h')
    simpa only [dist_eq_norm, mul_comm] using (div_le_iff₀ hpos).mp hb

lemma costaHolderSource_lipschitz (α : ℝ≥0) (u : CostaCompactHolderSource α) :
    LipschitzWith ‖u‖₊ (costaHolderSourceToContinuous α u) :=
  costaTorus_lipschitz_of_cover _ _ (costaHolderSource_cover_lipschitz α u)


lemma costaHolderSource_function_holderWith (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaCompactHolderSource α) :
    HolderWith (2 * ‖u‖₊) α (costaHolderSourceToContinuous α u) := by
  apply compactHolderWith_of_dist_bound
  intro x y
  have hnorm (q : CostaParameterTorus) : ‖costaHolderSourceToContinuous α u q‖ ≤ ‖u‖ := by
    exact (u.val.1.norm_coe_le_norm q).trans (le_max_left _ _)
  change dist _ _ ≤ (2 * ‖u‖) * dist x y ^ (α : ℝ)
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
      _ ≤ ‖u‖ * dist x y := (costaHolderSource_lipschitz α u).dist_le_mul x y
      _ ≤ ‖u‖ * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_left hp (norm_nonneg u)
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg u) (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) (α : ℝ))]
  · have hp : 1 ≤ dist x y ^ (α : ℝ) := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
        (le_of_not_ge hsmall) α.coe_nonneg
    have hb : dist (costaHolderSourceToContinuous α u x)
        (costaHolderSourceToContinuous α u y) ≤ 2 * ‖u‖ := by
      calc
        _ ≤ ‖costaHolderSourceToContinuous α u x‖ + ‖costaHolderSourceToContinuous α u y‖ :=
          dist_le_norm_add_norm _ _
        _ ≤ ‖u‖ + ‖u‖ := add_le_add (hnorm x) (hnorm y)
        _ = _ := by ring
    exact hb.trans (le_mul_of_one_le_right (by positivity) hp)


def costaHolderSourceFunction (α : ℝ≥0) (hα : α ≤ 1) (u : CostaCompactHolderSource α) :
    CostaCompactHolderTarget α :=
  compactHolderOfMemHolder α (costaHolderSourceToContinuous α u)
    (costaHolderSource_function_holderWith α hα u).memHolder


lemma costaHolderSourceFunction_norm_le (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaCompactHolderSource α) : ‖costaHolderSourceFunction α hα u‖ ≤ 2 * ‖u‖ := by
  rw [compactHolderSpace_norm_eq]
  apply max_le
  · change ‖u.val.1‖ ≤ 2 * ‖u‖
    have h : ‖u.val.1‖ ≤ ‖u‖ := le_max_left _ _
    nlinarith [norm_nonneg u]
  · have h := (costaHolderSource_function_holderWith α hα u).nnholderNorm_le
    exact_mod_cast h

def costaHolderSourceFunctionCLM (α : ℝ≥0) (hα : α ≤ 1) :
    CostaCompactHolderSource α →L[ℝ] CostaCompactHolderTarget α :=
  LinearMap.mkContinuous
    { toFun := costaHolderSourceFunction α hα
      map_add' := by
        intro u v
        apply compactHolderToContinuous_injective α
        rfl
      map_smul' := by
        intro c u
        apply compactHolderToContinuous_injective α
        rfl }
    2 (costaHolderSourceFunction_norm_le α hα)


end SteklovLean.Costa
