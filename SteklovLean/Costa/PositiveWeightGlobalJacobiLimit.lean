module

public import SteklovLean.Costa.PositiveWeightArticleJacobiLimit
public import SteklovLean.Costa.PositiveWeightCountableJacobiLimit

@[expose] public section

/-! The positive limiting physical-weight branch supplies a global actual
Jacobi limit on the punctured Costa torus, not merely a local solution. -/
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 100000

namespace SteklovLean.Costa

open Filter Topology Laplacian
open scoped BoundedContinuousFunction NNReal Topology Uniformity Manifold ContDiff

attribute [local instance] weightedRobinSourceNormedAddCommGroup
  weightedRobinSourceNormedSpace weightedRobinSourceCompleteSpace

/-- In the positive limiting physical-weight branch of a failed uniform
estimate, one can choose a single countable-chart diagonal whose patched
scalar is nonzero at an actual regular point, solves the Costa Jacobi equation
throughout the regular locus, retains the article character, and is C2 on the
punctured parameter torus. The saddle remains excluded from the derivative and
Jacobi assertions. -/
theorem costa_positive_weight_article_sequence_has_global_nonzero_equivariant_jacobi_limit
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
    ∃ ε : ℕ → ℝ, ∃ hε : ∀ n, 0 < ε n,
    ∃ source : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α,
      Tendsto ε atTop (𝓝 0) ∧
      (∀ n, ‖source n‖ ≤ 1) ∧
      (∀ n, source n ∈ costaPhysicalHoleArticleWeightedSource hHM
        (ε n) (hε n) α) ∧
      ∃ D : CostaActualSaddleAwayDiagonalData hHM α ε hε source,
      ∃ anchor : ℂ,
        anchor ∈ costaSaddleAwayLiftDomain ∧
        0 < ‖costaActualSaddleAwayLimitValue D anchor‖ ∧
        (∀ z, z ∈ costaSaddleAwayLiftDomain →
          laplacian (costaActualSaddleAwayLimitValue D) z +
            costaCompactifiedPotential (costaTorusProjection z) *
              costaActualSaddleAwayLimitValue D z = 0) ∧
        (∀ e q, costaActualSaddleAwayLimitValueOnTorus D
            (costaArticleFullTorusAction e q) =
          costaArticleCharacter e * costaActualSaddleAwayLimitValueOnTorus D q) ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2
          (costaActualSaddleAwayLimitValueOnTorus D)
          {q | q ≠ costaTorusProjection omega} ∧
        ∃ jacobiTarget : ∀ n, CostaPhysicalHoleHolderTarget hHM (ε n) α,
          Filter.Tendsto (fun n => ‖jacobiTarget n‖) Filter.atTop (𝓝 0) ∧
          (∀ n, costaPhysicalHoleHolderTargetToContinuous hHM
            (ε n) (hε n) α (jacobiTarget n) =
              costaWeightedHoleJacobiContinuousOperator hHM (ε n) (hε n) α
                (source n)) := by
  obtain ⟨selected, hselected, anchor, r, c, N, hanchor, hr, hrle,
      hc, hweightLocal, hinsideOld, limit, extract, hextract, hjetOld,
      hfirstOld, hsecondOld, hjacobiOld, hnonzeroOld⟩ :=
    costa_positive_weight_article_sequence_has_nonzero_local_jacobi_limit
      hHM α hαpos hα R e u hunit hεlim q thetaLimit htheta hweight
      a ha hsource hJacobiBound hresidual
  have hshift : Tendsto (fun n => extract n + N) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro m
    filter_upwards [hextract.tendsto_atTop.eventually (eventually_ge_atTop m)]
      with n hn
    omega
  let index : ℕ → ℕ := fun n => selected (extract n + N)
  have hindex : Tendsto index atTop atTop :=
    hselected.tendsto_atTop.comp hshift
  let ε : ℕ → ℝ := fun n => (e (index n) : ℝ)
  let hε : ∀ n, 0 < ε n := fun n => (e (index n)).property.1
  let source : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α :=
    fun n => (u (index n)).val
  have hεlimFinal : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, index, Function.comp_def] using hεlim.comp hindex
  have hsourceNorm : ∀ n, ‖source n‖ ≤ 1 := by
    intro n
    change ‖u (index n)‖ ≤ 1
    rw [hunit]
  have hequiv : ∀ n, source n ∈
      costaPhysicalHoleArticleWeightedSource hHM (ε n) (hε n) α := by
    intro n
    exact (u (index n)).property
  let insideOld : ∀ n, ∀ z : CostaActualLocalLiftBall anchor r,
      z.val ∈ costaPhysicalHoleInteriorLift (ε n) :=
    fun n => hinsideOld (extract n)
  have hjetFinal : Tendsto
      (fun n => costaActualLocalJetMap hHM α (ε n) (hε n) (source n)
        anchor r (insideOld n)) atTop (𝓝 limit) := by
    simpa [ε, hε, source, index, insideOld, Function.comp_def] using hjetOld
  have hρ (n : ℕ) : ε n < costaWeightedSourceValueHolderRadius hHM :=
    (costaUniformSequenceParameter_lt_boundaryRadius hHM (e (index n))).trans_le
      (costaWeightedHoleBoundaryRadius_le_value hHM)
  let jacobiTarget : ∀ n, CostaPhysicalHoleHolderTarget hHM (ε n) α :=
    fun n => costaWeightedHoleJacobi hHM (ε n) (hε n) (hρ n) α hα (source n)
  have hresFinal : Tendsto
      (fun n => R (e (index n)) (u (index n))) atTop (𝓝 0) := by
    exact hresidual.comp hindex
  have hjacobiBound (n : ℕ) : ‖jacobiTarget n‖ ≤
      R (e (index n)) (u (index n)) := by
    simpa [jacobiTarget, ε, hε, source, hρ, index] using hJacobiBound (index n)
  have hjacobiNorm : Tendsto (fun n => ‖jacobiTarget n‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => norm_nonneg (jacobiTarget n)) hjacobiBound
    exact hresFinal
  have hjacobiRead (n : ℕ) :
      costaPhysicalHoleHolderTargetToContinuous hHM (ε n) (hε n) α
        (jacobiTarget n) =
      costaWeightedHoleJacobiContinuousOperator hHM (ε n) (hε n) α (source n) :=
    costaWeightedHoleJacobi_read hHM (ε n) (hε n) (hρ n) α hα (source n)
  let D : CostaActualSaddleAwayDiagonalData hHM α ε hε source :=
    costa_actual_saddle_away_diagonal_data hHM α hαpos ε hε hεlimFinal
      source hsourceNorm
  have hanchorRegular : anchor ∈ costaSaddleAwayLiftDomain := by
    change costaTorusProjection anchor ≠ costaTorusProjection omega
    exact hanchor
  obtain ⟨i, hball⟩ := D.cover anchor hanchorRegular
  let zi : CostaActualLocalLiftBall (D.center i) (D.radius i) :=
    ⟨anchor, Metric.ball_subset_closedBall hball⟩
  have hclosed : IsCompact (Metric.closedBall anchor r) :=
    isCompact_closedBall _ _
  letI : CompactSpace (CostaActualLocalLiftBall anchor r) :=
    isCompact_iff_compactSpace.mp hclosed
  let center : CostaActualLocalLiftBall anchor r :=
    ⟨anchor, Metric.mem_closedBall_self hr.le⟩
  let oldFields : ℕ → CostaActualLocalLiftBall anchor r →ᵇ CostaWeightScaleJet :=
    fun n => costaActualLocalJetMap hHM α (ε n) (hε n) (source n)
      anchor r (insideOld n)
  have holdSubseq : Tendsto (fun n => oldFields (D.subsequence n)) atTop
      (𝓝 limit) := by
    simpa only [Function.comp_def, oldFields] using
      hjetFinal.comp D.subsequence_strictMono.tendsto_atTop
  have hglobalPoint : Tendsto (fun n => D.fields i (D.subsequence n) zi)
      atTop (𝓝 (D.limit i zi)) := by
    simpa [Function.comp_def] using
      ((continuous_eval_const zi).continuousAt.tendsto.comp (D.fields_tendsto i))
  have hlocalPoint : Tendsto (fun n => oldFields (D.subsequence n) center)
      atTop (𝓝 (limit center)) :=
    ((continuous_eval_const center).continuousAt.tendsto.comp holdSubseq)
  have hthreshold : ∀ᶠ n in atTop, D.threshold i ≤ D.subsequence n :=
    D.subsequence_strictMono.tendsto_atTop.eventually
      (eventually_ge_atTop (D.threshold i))
  have hsame : (fun n => D.fields i (D.subsequence n) zi) =ᶠ[atTop]
      (fun n => oldFields (D.subsequence n) center) := by
    filter_upwards [hthreshold] with n hn
    let εn := ε (D.subsequence n)
    let hεn := hε (D.subsequence n)
    let un := source (D.subsequence n)
    let inA := D.inside i (D.subsequence n) hn
    let inB := insideOld (D.subsequence n)
    dsimp [oldFields]
    rw [D.fields_actual i (D.subsequence n) hn]
    change costaActualLocalJetField hHM α εn hεn un
        (D.center i) (D.radius i) inA zi =
      costaActualLocalJetField hHM α εn hεn un anchor r inB center
    let l : squareLattice := 0
    have hpointB : anchor + (l : ℂ) ∈ Metric.closedBall anchor r := by
      rw [show anchor + (l : ℂ) = anchor by simp [l]]
      exact Metric.mem_closedBall_self hr.le
    have hfield := costa_actual_local_jet_field_add_period hHM α εn hεn un
      (D.center i) anchor (D.radius i) r l inA inB anchor zi.property hpointB
    simpa [l] using hfield
  have hlimitJet : D.limit i zi = limit center :=
    tendsto_nhds_unique (hglobalPoint.congr' hsame) hlocalPoint
  have hglobalValue : costaActualSaddleAwayLimitValue D anchor =
      (D.limit i zi).1 := by
    simpa [costaActualSaddleAwayLimitValue, zi] using
      congrArg Prod.fst (costaActualSaddleAwayLimitJet_eq_chart D i anchor hball)
  have hlocalValue : costaActualLocalJetLimitValue anchor r limit anchor =
      (limit center).1 := by
    have hmem : anchor ∈ Metric.ball anchor r := Metric.mem_ball_self hr
    simp [costaActualLocalJetLimitValue, center, hmem]
  have hnonzero : 0 < ‖costaActualSaddleAwayLimitValue D anchor‖ := by
    rw [hglobalValue, hlimitJet, ← hlocalValue]
    exact hnonzeroOld
  refine ⟨ε, hε, source, hεlimFinal, hsourceNorm, hequiv, D, anchor,
    hanchorRegular, hnonzero, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact costa_actual_saddle_away_diagonal_global_jacobi hHM α ε hε source D
      jacobiTarget hjacobiNorm hjacobiRead z hz
  · exact costaActualSaddleAwayLimitValueOnTorus_article_action hequiv D
  · exact costaActualSaddleAwayLimitValueOnTorus_contMDiffOn_regular
      hsourceNorm D
  · exact ⟨jacobiTarget, hjacobiNorm, hjacobiRead⟩

end SteklovLean.Costa
