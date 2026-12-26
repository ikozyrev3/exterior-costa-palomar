module

public import SteklovLean.Costa.ArticleUniformSequenceExtraction
public import SteklovLean.Costa.UniformScaleRegimes

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Filter Topology
open scoped NNReal
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
attribute [local instance] weightedRobinSourceNormedAddCommGroup
  weightedRobinSourceNormedSpace weightedHoleTargetNormedAddCommGroup
  weightedHoleTargetNormedSpace

/-- Interior nonvanishing values select one of the three actual Costa weight
scales, without a separate uniform Step 1 estimate. -/
theorem costa_interior_nonvanishing_selects_weight_regime
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (e : ℕ → CostaSmallParameter (costaUniformSequenceCutoff H))
    (u : ∀ n, CostaUniformSequenceSource H α (e n))
    (he : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0))
    (c : ℝ) (hc : 0 < c)
    (hvalue : ∀ᶠ n in atTop, ∃ z : costaPhysicalHoleInteriorLift (e n).val,
      c ≤ ‖(u n).val.val.1 (costaPhysicalHoleInteriorReading (e n).val z)‖) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ q : ∀ n, CostaPhysicalHoleCarrier (e (φ n)).val,
      costaActualHoleWeightScaleRegime
        (fun n => (e (φ n) : ℝ))
        (fun n => costaPhysicalHoleWeight H (e (φ n)).val (q n)) ∧
      (∀ᶠ n in atTop,
        (q n).val ∈ interior (costaPhysicalHoleDomain (e (φ n)).val) ∧
        c ≤ ‖(u (φ n)).val.val.1 (q n)‖) := by
  classical
  have hzeroEnd : (0 : CostaParameterTorus) ∉ costaRegularTorusDomain := by
    intro h
    exact h.1 rfl
  let qdefault : ∀ n, CostaPhysicalHoleCarrier (e n).val := fun n =>
    ⟨0, costaPhysicalHoleDomain_contains_ends H (e n).val
      (costaUniformSequenceParameter_lt_articleScaleRadius H (e n)) 0 hzeroEnd⟩
  let P (n : ℕ) : Prop := ∃ z : costaPhysicalHoleInteriorLift (e n).val,
    c ≤ ‖(u n).val.val.1 (costaPhysicalHoleInteriorReading (e n).val z)‖
  let qseq : ∀ n, CostaPhysicalHoleCarrier (e n).val := fun n =>
    if h : P n then costaPhysicalHoleInteriorReading (e n).val (Classical.choose h)
    else qdefault n
  have hselected : ∀ᶠ n in atTop,
      (qseq n).val ∈ interior (costaPhysicalHoleDomain (e n).val) ∧
        c ≤ ‖(u n).val.val.1 (qseq n)‖ := by
    filter_upwards [hvalue] with n hn
    have hp : P n := hn
    refine ⟨?_,?_⟩
    · simp only [qseq, dif_pos hp]
      exact (Classical.choose hp).property
    · simpa [qseq,hp] using Classical.choose_spec hp
  obtain ⟨φ,hφ,_,hregime⟩ :=
    costa_actual_hole_point_scale_trichotomy H (fun n => (e n : ℝ))
      (fun n => (e n).property.1) he
      (fun n => costaUniformSequenceParameter_lt_articleScaleRadius H (e n)) qseq
  refine ⟨φ,hφ,(fun n => qseq (φ n)),?_,hφ.tendsto_atTop.eventually hselected⟩
  simpa only [costaActualHoleWeightScaleRegime] using hregime

end SteklovLean.Costa
