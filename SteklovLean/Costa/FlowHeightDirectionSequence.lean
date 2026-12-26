module

public import SteklovLean.Costa.FlowHeightFlatFirstJet

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1200000

def costaPositiveStep (r : ℝ) (n : ℕ) : ℝ := r / (n+1)

theorem costaPositiveStep_properties (r : ℝ) (hr : 0 < r) :
    (∀ n, 0 < costaPositiveStep r n ∧ costaPositiveStep r n ≤ r) ∧
    Tendsto (costaPositiveStep r) atTop (𝓝[≠] (0:ℝ)) := by
  have hp (n : ℕ) : 0 < costaPositiveStep r n := by
    unfold costaPositiveStep
    positivity
  constructor
  · intro n
    refine ⟨hp n,?_⟩
    unfold costaPositiveStep
    exact div_le_self hr.le (by exact_mod_cast Nat.one_le_cast.mpr (Nat.succ_le_succ (Nat.zero_le n)))
  · apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
      convert ht using 1
      · funext n
        simp [costaPositiveStep,div_eq_mul_inv]
      · simp
    · exact Eventually.of_forall (fun n => by simp [ne_of_gt (hp n)])

theorem costaFlatChart_unit_direction (r : ℝ) (hr : r ≠ 0) (v : ℂ) :
    costaHeightFlatLinear r (r⁻¹ • equivRealProdCLM v) = v := by
  change r • equivRealProdCLM.symm (r⁻¹ • equivRealProdCLM v) = v
  rw [map_smul,ContinuousLinearEquiv.symm_apply_apply,smul_smul,mul_inv_cancel₀ hr,one_smul]


end SteklovLean.Costa
