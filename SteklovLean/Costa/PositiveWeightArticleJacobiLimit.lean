module

public import SteklovLean.Costa.PositiveWeightLocalJacobiLimit
public import SteklovLean.Costa.UniformBoundedHoleContradiction

@[expose] public section

/-! The article's normalized positive-weight contradiction branch now yields
an actual nonzero local Jacobi solution, rather than only pointwise PDE data. -/
noncomputable section
namespace SteklovLean.Costa

open Filter Metric Laplacian
open scoped NNReal Topology BoundedContinuousFunction

attribute [local instance] weightedRobinSourceNormedAddCommGroup
  weightedRobinSourceNormedSpace weightedRobinSourceCompleteSpace

set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 100000

/-- A failed-uniform-estimate article sequence in the positive-weight branch
has a nonzero local Jacobi limit around its away-from-saddle anchor. The
source lower bound, vanishing Jacobi residual, and exact target readback are
all derived from the article residual and its actual selected points. -/
theorem costa_positive_weight_article_sequence_has_nonzero_local_jacobi_limit
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hαpos : 0 < (α : ℝ)) (hα : α ≤ 1)
    (R : ∀ e : CostaSmallParameter (costaUniformSequenceCutoff hHM),
      CostaUniformSequenceSource hHM α e → ℝ)
    (e : ℕ → CostaSmallParameter (costaUniformSequenceCutoff hHM))
    (u : ∀ n, CostaUniformSequenceSource hHM α (e n))
    (hunit : ∀ n, ‖u n‖ = 1)
    (hεlim : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0))
    (q : ∀ n, CostaPhysicalHoleCarrier (e n : ℝ))
    (thetaLimit : ℝ) (htheta : 0 < thetaLimit)
    (hweight : Tendsto (fun n => costaPhysicalHoleWeight hHM
      (e n : ℝ) (q n)) atTop (𝓝 thetaLimit))
    (a : ℝ) (ha : 0 < a)
    (hsource : ∀ᶠ n in atTop,
      a ≤ ‖(u n).val.val.1 (q n)‖)
    (hJacobiBound : ∀ n,
      ‖costaWeightedHoleJacobi hHM (e n : ℝ) (e n).property.1
        ((costaUniformSequenceParameter_lt_boundaryRadius hHM (e n)).trans_le
          (costaWeightedHoleBoundaryRadius_le_value hHM)) α hα (u n).val‖ ≤
        R (e n) (u n))
    (hresidual : Tendsto
      (fun n => R (e n) (u n))
      atTop (𝓝 0)) :
    ∃ selected : ℕ → ℕ, StrictMono selected ∧
    ∃ anchor : ℂ, ∃ r c : ℝ, ∃ N : ℕ,
      costaTorusProjection anchor ≠ costaTorusProjection omega ∧
      0 < r ∧ r ≤ 1 / 8 ∧ 0 < c ∧
      (∀ z : CostaActualLocalLiftBall anchor r,
        c ≤ costaArticleSaddleWeight hHM (costaTorusProjection z.val)) ∧
      ∃ hinside : ∀ n, ∀ z : CostaActualLocalLiftBall anchor r,
        z.val ∈ costaPhysicalHoleInteriorLift ((e (selected (n + N)) : ℝ)),
      ∃ limit : CostaActualLocalLiftBall anchor r →ᵇ CostaWeightScaleJet,
      ∃ extract : ℕ → ℕ, StrictMono extract ∧
        Tendsto (fun n => costaActualLocalJetMap hHM α
          (e (selected (extract n + N)) : ℝ)
          (e (selected (extract n + N))).property.1
          (u (selected (extract n + N))).val
          anchor r (hinside (extract n))) atTop (𝓝 limit) ∧
        (∀ x ∈ Metric.ball anchor r,
          HasFDerivAt (costaActualLocalJetLimitValue anchor r limit)
            (costaActualLocalJetLimitGradient anchor r limit x) x) ∧
        (∀ x ∈ Metric.ball anchor r,
          HasFDerivAt (costaActualLocalJetLimitGradient anchor r limit)
            (costaActualLocalJetLimitHessian anchor r limit x) x) ∧
        (∀ x ∈ Metric.ball anchor r,
          laplacian (costaActualLocalJetLimitValue anchor r limit) x +
            costaCompactifiedPotential (costaTorusProjection x) *
              costaActualLocalJetLimitValue anchor r limit x = 0) ∧
        0 < ‖costaActualLocalJetLimitValue anchor r limit anchor‖ := by
  obtain ⟨ψ, hψ, hεψ, qLimit, hqψ, hqNe, hscale, hinterior,
      valueLower, hvalueLower, hsourceLower, hjacobiAt⟩ :=
    costa_positive_weight_article_sequence_has_away_pointwise_pde_data
      hHM α hα R e u hεlim q thetaLimit htheta hweight a ha hsource
      hJacobiBound hresidual
  let eψ : ℕ → CostaSmallParameter (costaUniformSequenceCutoff hHM) :=
    fun n => e (ψ n)
  let uψ : ∀ n, CostaUniformSequenceSource hHM α (eψ n) :=
    fun n => u (ψ n)
  let qψ : ∀ n, CostaPhysicalHoleCarrier (eψ n : ℝ) :=
    fun n => q (ψ n)
  let ε : ℕ → ℝ := fun n => (eψ n : ℝ)
  let hε : ∀ n, 0 < ε n := fun n => (eψ n).property.1
  let source : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α :=
    fun n => (uψ n).val
  have hεlimψ : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, eψ, Function.comp_def] using hεψ
  have hqTendsto : Tendsto (fun n => (qψ n).val) atTop (𝓝 qLimit) := by
    simpa [qψ, eψ, Function.comp_def] using hqψ
  have hsourceNorm : ∀ n, ‖source n‖ ≤ 1 := by
    intro n
    change ‖u (ψ n)‖ ≤ 1
    rw [hunit (ψ n)]
  have hsourceLower' : ∀ᶠ n in atTop,
      valueLower ≤ ‖costaWeightedSourceValueContinuousOperator hHM
        (ε n) (hε n) α (source n) (qψ n)‖ := by
    simpa [ε, eψ, uψ, qψ, source, Function.comp_def] using hsourceLower
  have hresidualψ : Tendsto
      (fun n => R (eψ n) (uψ n))
      atTop (𝓝 0) := by
    simpa [eψ, uψ, Function.comp_def] using hresidual.comp hψ.tendsto_atTop
  let hερ : ∀ n, ε n < costaWeightedSourceValueHolderRadius hHM := fun n =>
    (costaUniformSequenceParameter_lt_boundaryRadius hHM (eψ n)).trans_le
      (costaWeightedHoleBoundaryRadius_le_value hHM)
  let jacobiTarget : ∀ n, CostaPhysicalHoleHolderTarget hHM (ε n) α := fun n =>
    costaWeightedHoleJacobi hHM (ε n) (hε n) (hερ n) α hα (source n)
  have hjacobiBound (n : ℕ) : ‖jacobiTarget n‖ ≤
      R (eψ n) (uψ n) := by
    simpa [jacobiTarget, ε, hε, source, hερ, eψ, uψ] using hJacobiBound (ψ n)
  have hjacobiNorm : Tendsto (fun n => ‖jacobiTarget n‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => norm_nonneg (jacobiTarget n)) hjacobiBound
    exact hresidualψ
  have hjacobiRead (n : ℕ) :
      costaPhysicalHoleHolderTargetToContinuous hHM (ε n) (hε n) α
        (jacobiTarget n) =
      costaWeightedHoleJacobiContinuousOperator hHM (ε n) (hε n) α (source n) :=
    costaWeightedHoleJacobi_read hHM (ε n) (hε n) (hερ n) α hα (source n)
  obtain ⟨anchor, r, c, N, ha, hr, hrle, hc, hweight, hinside,
      limit, ψ', hψ', hjet, hfirst, hsecond, hjacobi, hnonzero⟩ :=
    costa_positive_away_limit_sources_have_nonzero_local_jacobi_limit
      hHM α hαpos ε hε hεlimψ source hsourceNorm qLimit hqNe hscale qψ
      hqTendsto valueLower hsourceLower' jacobiTarget hjacobiNorm
      hjacobiRead
  have hanchor : costaTorusProjection anchor ≠ costaTorusProjection omega := by
    intro heq
    apply hqNe
    rw [← ha, heq]
  have hnonzero' : 0 < ‖costaActualLocalJetLimitValue anchor r limit anchor‖ :=
    lt_of_lt_of_le hvalueLower hnonzero
  exact ⟨ψ, hψ, anchor, r, c, N, hanchor, hr, hrle, hc, hweight, hinside,
    limit, ψ', hψ', hjet, hfirst, hsecond, hjacobi, hnonzero'⟩

end SteklovLean.Costa
