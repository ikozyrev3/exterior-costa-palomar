module

public import SteklovLean.Costa.IntrinsicInteriorScaleSelection
public import SteklovLean.Costa.IntrinsicSequenceDiagonal
public import SteklovLean.Costa.UniformBoundedHoleContradiction
public import SteklovLean.Costa.UniformIntermediatePuncturedContradiction

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Filter Topology
open scoped NNReal
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1000000
attribute [local instance] weightedRobinSourceNormedAddCommGroup
  weightedRobinSourceNormedSpace weightedHoleTargetNormedAddCommGroup
  weightedHoleTargetNormedSpace

/-- A unit equivariant sequence with vanishing intrinsic residual and
nonvanishing interior values has a nonvanishing point sequence with positive
limiting Costa weight. Neither failure of a uniform estimate nor a Step 1 bound is assumed. -/
theorem costa_intrinsic_nonvanishing_sequence_selects_positive_weight
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : α ≤ 1) (hαpos : 0 < (α : ℝ))
    (e : ℕ → CostaSmallParameter (costaUniformSequenceCutoff H))
    (u : ∀ n, CostaUniformSequenceSource H α (e n))
    (hunit : ∀ n, ‖u n‖ = 1)
    (he : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0))
    (hres : Tendsto (fun n => costaUniformIntrinsicArticleResidual H α hα (e n) (u n)) atTop (𝓝 0))
    (c : ℝ) (hc : 0 < c)
    (hvalue : ∀ᶠ n in atTop, ∃ z : costaPhysicalHoleInteriorLift (e n).val,
      c ≤ ‖(u n).val.val.1 (costaPhysicalHoleInteriorReading (e n).val z)‖) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ q : ∀ n, CostaPhysicalHoleCarrier (e (φ n)).val,
      (∃ θ : ℝ, 0 < θ ∧ Tendsto (fun n =>
        costaPhysicalHoleWeight H (e (φ n)).val (q n)) atTop (𝓝 θ)) ∧
      (∀ᶠ n in atTop, (q n).val ∈ interior (costaPhysicalHoleDomain (e (φ n)).val) ∧
        c ≤ ‖(u (φ n)).val.val.1 (q n)‖) := by
  obtain ⟨κ,hκ,hdecay⟩ :=
    costa_intrinsic_unit_sequence_has_bounded_interior_value_decay H α hα hαpos e u hunit he hres
  let e' : ℕ → CostaSmallParameter (costaUniformSequenceCutoff H) := fun n => e (κ n)
  let u' : ∀ n, CostaUniformSequenceSource H α (e' n) := fun n => u (κ n)
  have he' : Tendsto (fun n => (e' n : ℝ)) atTop (𝓝 0) := he.comp hκ.tendsto_atTop
  have hu' (n : ℕ) : ‖u' n‖ = 1 := hunit (κ n)
  have hr' : Tendsto (fun n => costaUniformIntrinsicArticleResidual H α hα (e' n) (u' n))
      atTop (𝓝 0) := hres.comp hκ.tendsto_atTop
  have hv' : ∀ᶠ n in atTop, ∃ z : costaPhysicalHoleInteriorLift (e' n).val,
      c ≤ ‖(u' n).val.val.1 (costaPhysicalHoleInteriorReading (e' n).val z)‖ :=
    hκ.tendsto_atTop.eventually hvalue
  obtain ⟨ψ,hψ,q,hregime,hselected⟩ :=
    costa_interior_nonvanishing_selects_weight_regime H α e' u' he' c hc hv'
  have hpositive : ∃ θ : ℝ, 0 < θ ∧ Tendsto (fun n =>
      costaPhysicalHoleWeight H (e' (ψ n)).val (q n)) atTop (𝓝 θ) := by
    rcases hregime with haway | hsmall
    · exact haway
    · rcases hsmall with hfinite | hintermediate
      · rcases hfinite with ⟨hweight,r,hr,hratio⟩
        exact False.elim <| costa_positive_ratio_article_sources_contradict_diagonal_decay
          H α e' u' hu' he' ψ hψ q (hselected.mono fun _ h => h.1) hweight r hr hratio
          c hc (hselected.mono fun _ h => h.2) (by simpa [e',u'] using hdecay)
      · let εsub : ℕ → ℝ := fun n => (e' (ψ n) : ℝ)
        let usub : ∀ n, CostaPhysicalHoleWeightedSource H (εsub n)
            ((e' (ψ n)).property.1) α := fun n => (u' (ψ n)).val
        have hεsub (n : ℕ) : 0 < εsub n := (e' (ψ n)).property.1
        have htarget (n : ℕ) : εsub n < costaWeightedSourceValueHolderRadius H :=
          (e' (ψ n)).property.2.trans_le (costaUniformSequenceCutoff_le_sourceValueRadius H)
        have hbound (n : ℕ) : ‖usub n‖ ≤ 1 := by change ‖u' (ψ n)‖ ≤ 1; rw [hu']
        have hequiv (n : ℕ) : usub n ∈ costaPhysicalHoleArticleWeightedSource H
            (εsub n) (hεsub n) α := (u' (ψ n)).property
        have hY : Tendsto (fun n => ‖costaWeightedHoleJacobi H (εsub n) (hεsub n)
            (htarget n) α hα (usub n)‖) atTop (𝓝 0) := by
          apply squeeze_zero (fun n => norm_nonneg _) _ (hr'.comp hψ.tendsto_atTop)
          intro n
          dsimp [costaUniformIntrinsicArticleResidual,usub,εsub]
          exact le_add_of_nonneg_right (costaActualGTArticleRobinZData_nonneg H
            (e' (ψ n)).val (e' (ψ n)).property.1
            ((costaUniformSequenceParameter_lt_boundaryRadius H (e' (ψ n))).trans_le
              (costaWeightedHoleBoundaryRadius_le_Robin H)) α hα (u' (ψ n)).val)
        exact False.elim <| costa_actual_hole_intermediate_scale_contradicts_punctured_diagonal
          H εsub hεsub q α hαpos hα usub hbound hequiv
          (by simpa [εsub] using hselected.mono fun _ h => h.1)
          (by simpa [εsub] using hintermediate.1)
          (by simpa [εsub] using hintermediate.2)
          c hc (by simpa [εsub,usub] using hselected.mono fun _ h => h.2) htarget hY
  refine ⟨κ ∘ ψ,hκ.comp hψ,q,?_,?_⟩
  · simpa [e',Function.comp_def] using hpositive
  · simpa [e',u',Function.comp_def] using hselected

end SteklovLean.Costa
