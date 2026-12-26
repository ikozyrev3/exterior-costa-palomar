module

public import SteklovLean.Costa.ActualGTIntrinsicStep1Adapter
public import SteklovLean.Costa.RescaledPlanarLimitClassification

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

/-- Any equivariant unit source sequence with vanishing intrinsic Jacobi--Robin
residual has a subsequence whose rescaled values decay at all bounded moving
interior points. This is the existing diagonal argument without the unrelated
assumption that a uniform estimate fails. -/
theorem costa_intrinsic_unit_sequence_has_bounded_interior_value_decay
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : α ≤ 1) (hαpos : 0 < (α : ℝ))
    (e : ℕ → CostaSmallParameter (costaUniformSequenceCutoff hHM))
    (u : ∀ n, CostaUniformSequenceSource hHM α (e n))
    (hunit : ∀ n, ‖u n‖ = 1)
    (hε : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0))
    (hres : Tendsto (fun n => costaUniformIntrinsicArticleResidual hHM α hα
      (e n) (u n)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ (B : ℝ), 0 < B → ∀ (x : ℕ → ℂ),
        (∀ᶠ n in atTop, ‖x n‖ ≤ B) →
        (∀ᶠ n in atTop,
          omega + ((e (φ n) : ℝ) / Real.pi) • x n ∈
            costaPhysicalHoleInteriorLift (e (φ n) : ℝ)) →
        Tendsto (fun n => costaPhysicalHoleRescaledJacobiReadout hHM
          (e (φ n) : ℝ) (e (φ n)).property.1 α (u (φ n)).val (x n))
          atTop (𝓝 0) := by
  let εcap := costaUniformSequenceCutoff hHM
  have hcap : εcap ≤ costaWeightedSourceValueHolderRadius hHM :=
    costaUniformSequenceCutoff_le_sourceValueRadius hHM
  let sequence : ℕ → CostaRescaledHessianDatum hHM α εcap := fun n =>
    { ε := (e n).val
      hε := (e n).property.1
      hεscale := costaUniformSequenceParameter_lt_articleScaleRadius hHM (e n)
      hε₀ := (e n).property.2
      u := (u n).val
      hu := by
        change ‖u n‖ ≤ 1
        rw [hunit n] }
  have hεSequence : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0) := by
    simpa [sequence] using hε
  have hequiv : ∀ n, (sequence n).u ∈ costaPhysicalHoleArticleWeightedSource hHM
      (sequence n).ε (sequence n).hε α := by
    intro n
    exact (u n).property
  have hY : Tendsto (fun n => ‖costaWeightedHoleJacobi hHM
      (sequence n).ε (sequence n).hε
      ((sequence n).hε₀.trans_le hcap) α hα ((sequence n).u)‖)
      atTop (𝓝 0) := by
    have hle (n : ℕ) : ‖costaWeightedHoleJacobi hHM
        (sequence n).ε (sequence n).hε
        ((sequence n).hε₀.trans_le hcap) α hα ((sequence n).u)‖ ≤
          costaUniformIntrinsicArticleResidual hHM α hα (e n) (u n) := by
      dsimp [costaUniformIntrinsicArticleResidual, sequence, εcap]
      exact le_add_of_nonneg_right
        (costaActualGTArticleRobinZData_nonneg hHM (e n).val
          (e n).property.1
          ((costaUniformSequenceParameter_lt_boundaryRadius hHM (e n)).trans_le
            (costaWeightedHoleBoundaryRadius_le_Robin hHM)) α hα (u n).val)
    apply squeeze_zero (fun n => norm_nonneg _) hle
    exact hres
  have hRobinRadius : ∀ n, (sequence n).ε < costaBoundaryNormalRadius hHM := by
    intro n
    exact (costaUniformSequenceParameter_lt_boundaryRadius hHM (e n)).trans_le
      ((costaWeightedHoleBoundaryRadius_le_Robin hHM).trans
        (costaWeightedRobinOperatorRadius_le hHM))
  have hRobinNorm : Tendsto (fun n =>
      ‖costaWeightedSourceBoundaryRobinContinuousOperator hHM
        (sequence n).ε (sequence n).hε (hRobinRadius n) α (sequence n).u‖)
      atTop (𝓝 0) := by
    have h := costaWeightedRobinContinuousOperator_tendsto_zero_of_intrinsic_residual
      hHM α hα e u hres
    simpa [sequence] using h
  obtain ⟨φ, hφ, Fv, Fg, Fh, Lv, Lg, Lh,
      hlimV, hlimG, hlimH, hactualV, hactualG, hactualH,
      hcompatV, hcompatG, hcompatH⟩ :=
    costaPhysicalHoleRescaledExteriorJets_exists_diagonal_subsequence
      hHM α hαpos εcap sequence hεSequence
  let jet := costaPhysicalHoleRescaledExteriorBoundaryJetCertificate_of_diagonal
    hHM α hαpos εcap sequence hεSequence φ hφ Fv Fg Fh Lv Lg Lh
    hlimV hlimG hlimH hactualV hactualG hactualH
    hcompatV hcompatG hcompatH
  have hclosed : ∀ z, 1 ≤ ‖z‖ →
      costaRescaledExteriorClosedLimitValue Lv Lg jet.valueDerivative
        (1 / Real.pi) (by positivity) jet.gradientBound z = 0 := by
    intro z hz
    exact costaPhysicalHoleRescaledExteriorClosedLimitValue_eq_zero_of_diagonal
      hHM α hαpos hα εcap hcap sequence hεSequence hY φ hφ Fv Fg Fh Lv Lg Lh
      hlimV hlimG hlimH hactualV hactualG hactualH hcompatV hcompatG hcompatH
      hequiv hRobinRadius hRobinNorm jet z hz
  have hzero : ∀ z : CostaRescaledExteriorPoint,
      costaRescaledExteriorLimitValue Lv z = 0 := by
    intro z
    have hz := hclosed z.val (le_of_lt z.property)
    simpa [costaRescaledExteriorClosedLimitValue, z.property] using hz
  refine ⟨φ, hφ, ?_⟩
  intro B hB x hxBound hinside
  have hεφ : Tendsto (fun n => (sequence (φ n)).ε) atTop (𝓝 0) :=
    hεSequence.comp hφ.tendsto_atTop
  have hinsideSequence : ∀ᶠ n in atTop,
      omega + ((sequence (φ n)).ε / Real.pi) • x n ∈
        costaPhysicalHoleInteriorLift (sequence (φ n)).ε := by
    filter_upwards [hinside] with n hn
    simpa [sequence] using hn
  have hdecay := costaPhysicalHoleRescaledJacobiReadout_tendsto_zero_on_bounded_interior_of_diagonal_zero
    hHM α εcap sequence φ hφ Fv Lv hlimV hactualV hcompatV hzero hεφ
    x B hB hxBound hinsideSequence
  simpa [sequence] using hdecay

end SteklovLean.Costa
