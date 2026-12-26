module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import SteklovLean.Costa.Statement.Challenge

@[expose] public section

/-! Small Lipschitz perturbations of the identity in the ambient space. -/
noncomputable section
namespace CostaChallenge
open Set
open scoped NNReal ContDiff Topology

/-- A perturbation with Lipschitz constant at most one half gives a global
homeomorphism. The forward map is the indicated sum. -/
def perturbationHomeomorph (v : Space → Space) (hv : LipschitzWith (1/2) v) :
    Space ≃ₜ Space := by
  have h : ApproximatesLinearOn (fun x : Space ↦ x + v x)
      (ContinuousLinearEquiv.refl ℝ Space : Space →L[ℝ] Space) univ (1/2) := by
    intro x _ y _
    change ‖x + v x - (y + v y) - (x - y)‖ ≤ _
    have he : x + v x - (y + v y) - (x - y) = v x - v y := by abel
    rw [he]
    exact (lipschitzWith_iff_norm_sub_le.mp hv) x y
  exact h.toHomeomorph _ (Or.inr (by
    change (1/2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ Space‖₊⁻¹
    norm_num))

@[simp] theorem perturbationHomeomorph_apply (v : Space → Space)
    (hv : LipschitzWith (1/2) v) (x : Space) :
    perturbationHomeomorph v hv x = x + v x := rfl

/-- A finite linear combination of uniformly Lipschitz fields has the
corresponding sum of Lipschitz bounds. -/
theorem lipschitz_fieldSum {n : ℕ} (V : Fin n → Space → Space) (K : ℝ≥0)
    (hV : ∀ i, LipschitzWith K (V i)) (c : Fin n → ℝ)
    (hc : ∑ i, |c i| * (K : ℝ) ≤ 1/2) :
    LipschitzWith (1/2) (fun x ↦ ∑ i, c i • V i x) := by
  classical
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ i, (c i • V i x - c i • V i y)‖ ≤
        ∑ i, ‖c i • V i x - c i • V i y‖ := norm_sum_le _ _
    _ ≤ ∑ i, (|c i| * (K : ℝ)) * ‖x - y‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      calc
        |c i| * ‖V i x - V i y‖ ≤ |c i| * ((K : ℝ) * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left ((lipschitzWith_iff_norm_sub_le.mp (hV i)) x y)
            (abs_nonneg _)
        _ = _ := by ring
    _ = (∑ i, |c i| * (K : ℝ)) * ‖x - y‖ := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)

/-- Smooth truncation of a parameter, agreeing with it near zero. -/
def truncateParameter (r t : ℝ) : ℝ := t * Real.smoothTransition (2 - (t / r)^2)

theorem truncateParameter_smooth (r : ℝ) : ContDiff ℝ ∞ (truncateParameter r) := by
  unfold truncateParameter
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_id.div_const r).pow 2)))

theorem truncateParameter_eq (r t : ℝ) (hr : 0 < r) (ht : |t| ≤ r) :
    truncateParameter r t = t := by
  have h : |t / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr]
    exact (div_le_iff₀ hr).mpr (by simpa using ht)
  have hs : (t / r)^2 ≤ 1 := by
    have := (abs_le.mp h)
    nlinarith
  rw [truncateParameter, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem truncateParameter_bound (r t : ℝ) (hr : 0 < r) :
    |truncateParameter r t| ≤ 2*r := by
  by_cases ht : |t| ≤ 2*r
  · rw [truncateParameter, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc
      |t| * Real.smoothTransition (2 - (t / r)^2) ≤ |t| * 1 :=
        mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (abs_nonneg _)
      _ ≤ _ := by simpa using ht
  · have h : 2 - (t / r)^2 ≤ 0 := by
      have h' : 2*r < |t| := lt_of_not_ge ht
      have hd : 2 < |t / r| := by
        rw [abs_div, abs_of_pos hr]
        exact (lt_div_iff₀ hr).mpr h'
      have ha := sq_abs (t / r)
      nlinarith
    rw [truncateParameter, Real.smoothTransition.zero_of_nonpos h, mul_zero, abs_zero]
    positivity

/-- A radius small enough for all truncated coefficients simultaneously. -/
def fieldParameterRadius (n : ℕ) (K : ℝ≥0) : ℝ :=
  1 / (4 * ((n : ℝ) + 1) * ((K : ℝ) + 1))

theorem fieldParameterRadius_pos (n : ℕ) (K : ℝ≥0) :
    0 < fieldParameterRadius n K := by
  unfold fieldParameterRadius
  positivity

theorem truncated_fieldSum_bound (n : ℕ) (K : ℝ≥0) (a : Fin n → ℝ) :
    ∑ i, |truncateParameter (fieldParameterRadius n K) (a i)| * (K : ℝ) ≤ 1/2 := by
  let r := fieldParameterRadius n K
  have hr : 0 < r := fieldParameterRadius_pos n K
  have h : 2 * r * ((n : ℝ) + 1) * ((K : ℝ) + 1) = 1/2 := by
    dsimp [r, fieldParameterRadius]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hk : (K : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  calc
    _ ≤ ∑ _i : Fin n, (2*r) * (K : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (truncateParameter_bound _ _ hr) K.coe_nonneg
    _ = (n : ℝ) * ((2*r) * (K : ℝ)) := by simp
    _ ≤ 2*r * ((n : ℝ)+1) * ((K : ℝ)+1) := by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      have hk : 0 ≤ (K : ℝ) := K.coe_nonneg
      calc
        _ = 2*r * (n : ℝ) * (K : ℝ) := by ring
        _ ≤ _ := by gcongr <;> linarith
    _ = _ := h

/-- The resulting global family has smooth forward evaluation and agrees
with the linear field variation near the zero parameter. -/
def fieldVariation {n : ℕ} (V : Fin n → Space → Space) (K : ℝ≥0)
    (hV : ∀ i, LipschitzWith K (V i)) (a : Fin n → ℝ) : Space ≃ₜ Space :=
  perturbationHomeomorph (fun x ↦ ∑ i, truncateParameter (fieldParameterRadius n K) (a i) • V i x)
    (lipschitz_fieldSum V K hV _ (truncated_fieldSum_bound n K a))

@[simp] theorem fieldVariation_apply {n : ℕ} (V : Fin n → Space → Space) (K : ℝ≥0)
    (hV : ∀ i, LipschitzWith K (V i)) (a : Fin n → ℝ) (x : Space) :
    fieldVariation V K hV a x =
      x + ∑ i, truncateParameter (fieldParameterRadius n K) (a i) • V i x := rfl

theorem fieldVariation_smooth {n : ℕ} (V : Fin n → Space → Space) (K : ℝ≥0)
    (hV : ∀ i, LipschitzWith K (V i)) (hs : ∀ i, ContDiff ℝ ∞ (V i)) :
    ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × Space ↦ fieldVariation V K hV p.1 p.2) := by
  simp only [fieldVariation_apply]
  apply contDiff_snd.add
  apply ContDiff.sum
  intro i _
  exact ((truncateParameter_smooth _).comp ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp contDiff_fst)).smul
    ((hs i).comp contDiff_snd)

theorem fieldVariation_zero {n : ℕ} (V : Fin n → Space → Space) (K : ℝ≥0)
    (hV : ∀ i, LipschitzWith K (V i)) : fieldVariation V K hV 0 = Homeomorph.refl Space := by
  apply Homeomorph.ext
  intro x
  simp [fieldVariation_apply, truncateParameter]

theorem fieldVariation_eq {n : ℕ} (V : Fin n → Space → Space) (K : ℝ≥0)
    (hV : ∀ i, LipschitzWith K (V i)) (a : Fin n → ℝ)
    (ha : ∀ i, |a i| ≤ fieldParameterRadius n K) (x : Space) :
    fieldVariation V K hV a x = x + ∑ i, a i • V i x := by
  simp only [fieldVariation_apply, truncateParameter_eq _ _ (fieldParameterRadius_pos n K) (ha _)]

theorem fieldVariation_fixed {n : ℕ} (V : Fin n → Space → Space) (K : ℝ≥0)
    (hV : ∀ i, LipschitzWith K (V i)) (a : Fin n → ℝ) (x : Space)
    (hx : ∀ i, V i x = 0) : fieldVariation V K hV a x = x := by
  simp [fieldVariation_apply, hx]

/-- If the fields vanish on the sphere, the family preserves it pointwise
and hence as a set. -/
theorem fieldVariation_sphere {n : ℕ} (V : Fin n → Space → Space) (K : ℝ≥0)
    (hV : ∀ i, LipschitzWith K (V i))
    (hS : ∀ i x, x ∈ UnitSphere → V i x = 0) (a : Fin n → ℝ) :
    (fieldVariation V K hV a) '' UnitSphere = UnitSphere := by
  have hf : ∀ x ∈ UnitSphere, fieldVariation V K hV a x = x := by
    intro x hx
    exact fieldVariation_fixed V K hV a x (fun i ↦ hS i x hx)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [hf y hy] using hy
  · intro hx
    exact ⟨x, hx, hf x hx⟩

/-- Smooth compactly supported fields admit a common global Lipschitz bound. -/
theorem exists_lipschitz_field_bound {n : ℕ} (V : Fin n → Space → Space)
    (hc : ∀ i, HasCompactSupport (V i)) (hs : ∀ i, ContDiff ℝ ∞ (V i)) :
    ∃ K : ℝ≥0, ∀ i, LipschitzWith K (V i) := by
  classical
  choose K hK using fun i ↦ (hs i).lipschitzWith_of_hasCompactSupport (hc i) (by simp)
  refine ⟨∑ i, K i, fun i ↦ (hK i).weaken ?_⟩
  exact Finset.single_le_sum (fun j _ ↦ bot_le : ∀ j ∈ Finset.univ, 0 ≤ K j)
    (Finset.mem_univ i)

/-- A smooth compactly supported family vanishing on the sphere gives a
smooth global ambient family fixing the sphere and realizing its normal
linear variation in a neighborhood of zero. -/
theorem exists_fieldVariation {n : ℕ} (V : Fin n → Space → Space)
    (hc : ∀ i, HasCompactSupport (V i)) (hs : ∀ i, ContDiff ℝ ∞ (V i))
    (hS : ∀ i x, x ∈ UnitSphere → V i x = 0) :
    ∃ (r : ℝ) (_ : 0 < r) (F : (Fin n → ℝ) → Space ≃ₜ Space),
      ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × Space ↦ F p.1 p.2) ∧
      F 0 = Homeomorph.refl Space ∧
      (∀ a, (F a) '' UnitSphere = UnitSphere) ∧
      (∀ a x, (∀ i, V i x = 0) → F a x = x) ∧
      (∀ a, (∀ i, |a i| ≤ r) → ∀ x, F a x = x + ∑ i, a i • V i x) := by
  obtain ⟨K, hK⟩ := exists_lipschitz_field_bound V hc hs
  exact ⟨fieldParameterRadius n K, fieldParameterRadius_pos n K,
    fieldVariation V K hK, fieldVariation_smooth V K hK hs,
    fieldVariation_zero V K hK, fieldVariation_sphere V K hK hS,
    fieldVariation_fixed V K hK, fieldVariation_eq V K hK⟩

end CostaChallenge
