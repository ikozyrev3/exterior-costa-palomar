module

public import SteklovLean.Costa.IntervalHolderDerivativeGraph

@[expose] public section

/-! Epsilon-scaled readings of the full local boundary Holder carrier.
Constants below are for fixed positive epsilon, not uniform in epsilon. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace SteklovLean.Costa
open Set
open scoped Topology NNReal ENNReal

section Interval
variable (a b : ℝ) (hab : a ≤ b) (α : ℝ≥0)

instance intervalHolderC1Graph_cachedNormedAddCommGroup :
    NormedAddCommGroup (intervalHolderC1Graph a b hab α) :=
  letI : NormedAddCommGroup (IntervalHolderFirstJet a b α) := inferInstance
  Submodule.normedAddCommGroup (intervalHolderC1Graph a b hab α)

abbrev IntervalHolderScaledAmbient :=
  C(Icc a b, ℝ) × (C(Icc a b, ℝ) × lp (fun _ : CompactHolderPairs (Icc a b) => ℝ) ∞)

def intervalHolderC1Quotients : intervalHolderC1Graph a b hab α →L[ℝ]
    lp (fun _ : CompactHolderPairs (Icc a b) => ℝ) ∞ :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((compactHolderDifferenceGraph α).subtypeL.comp (intervalHolderC1Derivative a b hab α))

def intervalHolderScaledReading (ε : ℝ) :
    intervalHolderC1Graph a b hab α →L[ℝ] IntervalHolderScaledAmbient a b :=
  (intervalHolderC1ToContinuous a b hab α).prod
    ((ε • ((compactHolderToContinuous α).comp (intervalHolderC1Derivative a b hab α))).prod
      ((ε ^ (1 + (α : ℝ))) • intervalHolderC1Quotients a b hab α))

lemma intervalHolderScaledReading_norm (ε : ℝ) (hε : 0 < ε)
    (u : intervalHolderC1Graph a b hab α) :
    ‖intervalHolderScaledReading a b hab α ε u‖ =
      max ‖u.val.1‖ (max (ε * ‖u.val.2.val.1‖) (ε ^ (1 + (α : ℝ)) * ‖u.val.2.val.2‖)) := by
  change ‖(u.val.1, (ε • u.val.2.val.1, ε ^ (1 + (α : ℝ)) • u.val.2.val.2))‖ = _
  rw [Prod.norm_def, Prod.norm_def, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hε, abs_of_pos (Real.rpow_pos_of_pos hε _)]


lemma intervalHolder_norm_le_scaledReading (ε : ℝ) (hε : 0 < ε)
    (u : intervalHolderC1Graph a b hab α) :
    ‖u‖ ≤ max 1 (max ε⁻¹ ((ε ^ (1 + (α : ℝ)))⁻¹)) *
      ‖intervalHolderScaledReading a b hab α ε u‖ := by
  let N := ‖intervalHolderScaledReading a b hab α ε u‖
  have hpow : 0 < ε ^ (1 + (α : ℝ)) := Real.rpow_pos_of_pos hε _
  have hv : ‖u.val.1‖ ≤ N := by
    dsimp [N]
    rw [intervalHolderScaledReading_norm a b hab α ε hε u]
    exact le_max_left _ _
  have hd : ε * ‖u.val.2.val.1‖ ≤ N := by
    dsimp [N]
    rw [intervalHolderScaledReading_norm a b hab α ε hε u]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hq : ε ^ (1 + (α : ℝ)) * ‖u.val.2.val.2‖ ≤ N := by
    dsimp [N]
    rw [intervalHolderScaledReading_norm a b hab α ε hε u]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hd' : ‖u.val.2.val.1‖ ≤ ε⁻¹ * N := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hε).mpr (by simpa only [mul_comm] using hd)
  have hq' : ‖u.val.2.val.2‖ ≤ (ε ^ (1 + (α : ℝ)))⁻¹ * N := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hpow).mpr (by simpa only [mul_comm] using hq)
  change max ‖u.val.1‖ (max ‖u.val.2.val.1‖ ‖u.val.2.val.2‖) ≤ _
  apply max_le
  · exact hv.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 _) (norm_nonneg _))
  · apply max_le
    · exact hd'.trans (mul_le_mul_of_nonneg_right
        ((le_max_left ε⁻¹ _).trans (le_max_right 1 _)) (norm_nonneg _))
    · exact hq'.trans (mul_le_mul_of_nonneg_right
        ((le_max_right ε⁻¹ _).trans (le_max_right 1 _)) (norm_nonneg _))


lemma intervalHolderScaledReading_norm_eq_Holder (ε : ℝ) (hε : 0 < ε)
    (u : intervalHolderC1Graph a b hab α) :
    ‖intervalHolderScaledReading a b hab α ε u‖ =
      max ‖intervalHolderC1ToContinuous a b hab α u‖
        (max (ε * ‖compactHolderToContinuous α (intervalHolderC1Derivative a b hab α u)‖)
          (ε ^ (1 + (α : ℝ)) *
            (nnHolderNorm α (compactHolderToContinuous α (intervalHolderC1Derivative a b hab α u)) : ℝ))) := by
  change ‖intervalHolderScaledReading a b hab α ε u‖ =
    max ‖u.val.1‖ (max (ε * ‖u.val.2.val.1‖)
      (ε ^ (1 + (α : ℝ)) * (nnHolderNorm α (compactHolderToContinuous α u.val.2) : ℝ)))
  rw [intervalHolderScaledReading_norm a b hab α ε hε u, compactHolderSpace_quotient_norm]


end Interval

end SteklovLean.Costa
