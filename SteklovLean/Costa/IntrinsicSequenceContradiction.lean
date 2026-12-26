module

public import SteklovLean.Costa.IntrinsicSequencePositiveWeight
public import SteklovLean.Costa.PositiveWeightPoissonContradiction

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Filter Topology
open scoped NNReal
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
attribute [local instance] weightedRobinSourceNormedAddCommGroup
  weightedRobinSourceNormedSpace weightedHoleTargetNormedAddCommGroup
  weightedHoleTargetNormedSpace

/-- The actual Costa Jacobi nondegeneracy excludes an equivariant unit
sequence with vanishing intrinsic residual and interior nonvanishing values.
No uniform Step 1 estimate is assumed. -/
theorem costa_intrinsic_nonvanishing_unit_sequence_contradicts_nayatani
    (hN : CostaNoEquivariantKernel) (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : α ≤ 1) (hαpos : 0 < (α : ℝ))
    (e : ℕ → CostaSmallParameter (costaUniformSequenceCutoff H))
    (u : ∀ n, CostaUniformSequenceSource H α (e n))
    (hunit : ∀ n, ‖u n‖ = 1)
    (he : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0))
    (hres : Tendsto (fun n => costaUniformIntrinsicArticleResidual H α hα (e n) (u n)) atTop (𝓝 0))
    (c : ℝ) (hc : 0 < c)
    (hvalue : ∀ᶠ n in atTop, ∃ z : costaPhysicalHoleInteriorLift (e n).val,
      c ≤ ‖(u n).val.val.1 (costaPhysicalHoleInteriorReading (e n).val z)‖) :
    False := by
  obtain ⟨φ,hφ,q,⟨θ,hθ,hweight⟩,hselected⟩ :=
    costa_intrinsic_nonvanishing_sequence_selects_positive_weight H α hα hαpos e u hunit he hres c hc hvalue
  let e' : ℕ → CostaSmallParameter (costaUniformSequenceCutoff H) := fun n => e (φ n)
  let u' : ∀ n, CostaUniformSequenceSource H α (e' n) := fun n => u (φ n)
  have he' : Tendsto (fun n => (e' n : ℝ)) atTop (𝓝 0) := he.comp hφ.tendsto_atTop
  have hu' (n : ℕ) : ‖u' n‖ = 1 := hunit (φ n)
  have hr' : Tendsto (fun n => costaUniformIntrinsicArticleResidual H α hα (e' n) (u' n))
      atTop (𝓝 0) := hres.comp hφ.tendsto_atTop
  have hJ (n : ℕ) : ‖costaWeightedHoleJacobi H (e' n : ℝ) (e' n).property.1
      ((costaUniformSequenceParameter_lt_boundaryRadius H (e' n)).trans_le
        (costaWeightedHoleBoundaryRadius_le_value H)) α hα (u' n).val‖ ≤
      costaUniformIntrinsicArticleResidual H α hα (e' n) (u' n) := by
    dsimp [costaUniformIntrinsicArticleResidual]
    exact le_add_of_nonneg_right (costaActualGTArticleRobinZData_nonneg H (e' n).val
      (e' n).property.1 ((costaUniformSequenceParameter_lt_boundaryRadius H (e' n)).trans_le
        (costaWeightedHoleBoundaryRadius_le_Robin H)) α hα (u' n).val)
  exact costa_positive_weight_article_sequence_contradicts_nayatani hN H α hαpos hα
    (costaUniformIntrinsicArticleResidual H α hα) e' u' hu' he' q θ hθ
    (by simpa [e'] using hweight) c hc
    (by simpa [e',u'] using hselected.mono fun _ h => h.2) hJ hr'

end SteklovLean.Costa
