module

public import SteklovLean.Costa.CompactIndexGauss
public import SteklovLean.Costa.CompactIndexInput
public import SteklovLean.Costa.CostaIndexExternalInput

@[expose] public section

/-!
# One negative direction of the Costa surface

The form of the compactified torus is
negative on the constant function one, because the potential is nonnegative and has
finitely many zeros. A cutoff gives a smooth test function with compact support.
-/

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Filter Topology Manifold InnerProductSpace
open scoped ContDiff Manifold
local notation "J" => 𝓘(ℝ, ℂ)
local notation "T" => CostaParameterTorus
local notation "Q" => costaRegularTorusOpen
local notation "π₀" => costaTorusProjection
local notation "ν" => costaTorusHaarProbability

theorem costaCompactForm_const_neg {c : ℝ} (hc : c ≠ 0) :
    costaCompactForm (fun _ : T => c) < 0 := by
  have h := costaWeighted_pos continuous_costaCompactifiedPotential
    costaCompactifiedPotential_nonneg costaCompactifiedPotential_zeros_finite
    (continuous_const (y := c)) (fun h => hc (congrFun h 0))
  have he : costaCompactForm (fun _ : T => c) =
      -∫ q, costaCompactifiedPotential q * c^2 ∂ν := by
    rw [costaCompactForm, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    have h0 : ((fun _ : T => c) ∘ π₀) = fun _ => c := rfl
    simp [costaCompactDensity, h0]
  rw [he]
  exact neg_neg_of_pos h

/-- **The background is unstable**: a smooth compactly supported function on the regular
torus with negative second variation. -/
theorem costa_one_negative_direction : ∃ v : Q → ℝ,
    ContMDiff J 𝓘(ℝ, ℝ) ∞ v ∧ HasCompactSupport v ∧ costaSecondVariationForm v < 0 := by
  let w : Fin 1 → T → ℝ := fun _ _ => 1
  have hw (i) : ContDiff ℝ ∞ (w i ∘ π₀) := contDiff_const
  obtain ⟨η, hη, hηs, hn⟩ := costaCompact_negative_tests w hw (fun b hb => by
    have h0 : b 0 ≠ 0 := fun h => hb (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
    simpa [w] using costaCompactForm_const_neg h0)
  have h1 := hn 1 one_ne_zero
  simp only [w, Pi.one_apply, mul_one, Finset.univ_unique, Finset.sum_const, Finset.card_singleton,
    one_smul] at h1
  have hs : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun q : Q => η q.val) :=
    (costaTorus_contMDiff_of_cover hη).comp contMDiff_subtype_val
  refine ⟨fun q => η q.val, hs, ?_, (costaSecondVariationForm_flat (hs.of_le (by simp))).trans_lt h1⟩
  refine HasCompactSupport.intro (K := Subtype.val ⁻¹' tsupport η) ?_ fun q hq =>
    image_eq_zero_of_notMem_tsupport hq
  refine Topology.IsInducing.subtypeVal.isCompact_preimage' (isClosed_tsupport η).isCompact ?_
  rw [Subtype.range_coe]; exact hηs

/-- The one-dimensional negative space. -/
theorem costaCompactNegativeSpace_one : costaCompactNegativeSpace 1 := by
  obtain ⟨v, hv, hc, hn⟩ := costa_one_negative_direction
  have h0 : v ≠ 0 := by
    rintro rfl
    have h := costaSecondVariationForm_smul (0 : Q → ℝ) contMDiff_const 0
    simp only [smul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h
    exact hn.ne h
  refine ⟨Submodule.span ℝ {v}, finrank_span_singleton h0, fun u hu => ?_, fun u hu => ?_,
    fun u hu hu0 => ?_⟩ <;> obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  · exact contMDiff_const.mul hv
  · exact hc.mul_left (f := fun _ => c)
  · have hc0 : c ≠ 0 := by rintro rfl; exact hu0 (zero_smul ℝ v)
    rw [costaSecondVariationForm_smul v (hv.of_le (by norm_num))]
    exact mul_neg_of_pos_of_neg (by positivity) hn

end SteklovLean.Costa
