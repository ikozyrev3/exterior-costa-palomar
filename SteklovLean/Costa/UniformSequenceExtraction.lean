module

public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! Generic contradiction-sequence extraction for a family of source spaces
indexed by a positive small parameter. A nonnegative, absolutely homogeneous
residual replaces any choice of target presentation. -/

noncomputable section

open Filter Topology

namespace SteklovLean.Costa

/-- A positive parameter below a fixed geometric cutoff. -/
abbrev CostaSmallParameter (ρ : ℝ) := {ε : ℝ // 0 < ε ∧ ε < ρ}

variable {ρ : ℝ}
variable (X : CostaSmallParameter ρ → Type*)

/-- If no small-parameter range admits a uniform source-by-residual estimate,
a normalized sequence exists whose residual tends to zero. The family of
source spaces may depend on the parameter. -/
theorem exists_unit_sequence_residual_tendsto_zero_of_no_uniform_estimate
    (hρ : 0 < ρ)
    (nrm : ∀ e, X e → ℝ) (zero : ∀ e, X e)
    (smul : ∀ e, ℝ → X e → X e)
    (F : ∀ e, X e → ℝ)
    (hnrm_nonneg : ∀ e u, 0 ≤ nrm e u)
    (hnrm_zero : ∀ e, nrm e (zero e) = 0)
    (hnrm_eq_zero : ∀ e u, nrm e u = 0 → u = zero e)
    (hnrm_smul : ∀ e (c : ℝ) (u : X e),
      nrm e (smul e c u) = |c| * nrm e u)
    (hFzero : ∀ e, F e (zero e) = 0)
    (hFsmul : ∀ e (c : ℝ) (u : X e),
      F e (smul e c u) = |c| * F e u)
    (hFnonneg : ∀ e u, 0 ≤ F e u)
    (hno : ¬ ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ e : CostaSmallParameter ρ, (e : ℝ) < δ → ∀ u : X e,
        nrm e u ≤ C * F e u) :
    ∃ e : ℕ → CostaSmallParameter ρ, ∃ u : ∀ n, X (e n),
      (∀ n, nrm (e n) (u n) = 1) ∧
      Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => F (e n) (u n)) atTop (𝓝 0) := by
  classical
  let δ : ℕ → ℝ := fun n => min (ρ / 2) (1 / ((n : ℝ) + 1))
  let C : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hδpos (n : ℕ) : 0 < δ n := by
    dsimp [δ]
    exact lt_min (by linarith [hρ]) (by positivity)
  have hCpos (n : ℕ) : 0 < C n := by
    dsimp [C]
    positivity
  have hbad (n : ℕ) :
      ∃ e : CostaSmallParameter ρ, (e : ℝ) < δ n ∧
        ∃ u : X e, C n * F e u < nrm e u := by
    have hnot : ¬ ∀ e : CostaSmallParameter ρ, (e : ℝ) < δ n →
        ∀ u : X e, nrm e u ≤ C n * F e u := by
      intro hbound
      exact hno ⟨δ n, C n, hδpos n, hCpos n, hbound⟩
    push Not at hnot
    obtain ⟨e, he, u, hu⟩ := hnot
    exact ⟨e, he, u, hu⟩
  choose e he using hbad
  choose u hu using fun n => (he n).2
  let v : ∀ n, X (e n) := fun n =>
    smul (e n) (nrm (e n) (u n))⁻¹ (u n)
  have huNormPos (n : ℕ) : 0 < nrm (e n) (u n) := by
    by_contra hn
    have hzeroNorm : nrm (e n) (u n) = 0 :=
      le_antisymm (le_of_not_gt hn) (hnrm_nonneg (e n) (u n))
    have hu0 : u n = zero (e n) := hnrm_eq_zero (e n) (u n) hzeroNorm
    have hcontr := hu n
    rw [hu0, hFzero (e n), hnrm_zero (e n)] at hcontr
    norm_num at hcontr
  have hvnorm (n : ℕ) : nrm (e n) (v n) = 1 := by
    dsimp [v]
    rw [hnrm_smul, abs_of_pos (inv_pos.mpr (huNormPos n))]
    exact inv_mul_cancel₀ (ne_of_gt (huNormPos n))
  have hδle (n : ℕ) : δ n ≤ 1 / ((n : ℝ) + 1) := by
    dsimp [δ]
    exact min_le_right _ _
  have hepsle (n : ℕ) : 0 ≤ (e n : ℝ) ∧
      (e n : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
    exact ⟨(e n).property.1.le, (he n).1.le.trans (hδle n)⟩
  have hepsTendsto : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (hepsle n).1) (fun n => (hepsle n).2)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hFv_nonneg (n : ℕ) : 0 ≤ F (e n) (v n) := hFnonneg (e n) (v n)
  have hFv_bound (n : ℕ) : F (e n) (v n) < 1 / ((n : ℝ) + 1) := by
    have hratio : F (e n) (u n) / nrm (e n) (u n) < 1 / C n := by
      apply (div_lt_div_iff₀ (huNormPos n) (hCpos n)).2
      simpa [C, mul_comm] using hu n
    have hhom := hFsmul (e n) (nrm (e n) (u n))⁻¹ (u n)
    have hval : F (e n) (v n) = F (e n) (u n) / nrm (e n) (u n) := by
      dsimp [v]
      rw [hhom, abs_of_pos (inv_pos.mpr (huNormPos n)), div_eq_mul_inv]
      ring
    calc
      F (e n) (v n) = F (e n) (u n) / nrm (e n) (u n) := hval
      _ < 1 / C n := hratio
      _ = 1 / ((n : ℝ) + 1) := by simp [C]
  have hFvTendsto : Tendsto (fun n => F (e n) (v n)) atTop (𝓝 0) := by
    apply squeeze_zero hFv_nonneg (fun n => (hFv_bound n).le)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨e, v, hvnorm, hepsTendsto, hFvTendsto⟩

end SteklovLean.Costa
