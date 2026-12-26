module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Costa.WeightedHoleJacobiReading

@[expose] public section

/-! Compactness of selected actual hole points in the positive article-weight
regime. It is used in the proof of `prop:uniform`. -/
noncomputable section

namespace SteklovLean.Costa

open Filter Topology
open scoped NNReal

set_option maxHeartbeats 5000000

/-- If the selected actual Costa weight has a positive limit, a subsequence of
the selected torus points converges away from the saddle. The limiting point
lies in the interior of every sufficiently small actual physical-hole domain.
This provides an interior anchor away from the saddle for the compactness argument in Step 2(a) of `prop:uniform`. -/
theorem costa_positive_weight_sequence_has_away_interior_limit
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℕ → ℝ) (hεpos : ∀ n, 0 < ε n)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (q : ∀ n, CostaPhysicalHoleCarrier (ε n))
    (thetaLimit : ℝ) (htheta : 0 < thetaLimit)
    (hweight : Tendsto
      (fun n => costaPhysicalHoleWeight hHM (ε n) (q n)) atTop
        (𝓝 thetaLimit)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun n => ε (ψ n)) atTop (𝓝 0) ∧
      (∀ n, 0 < ε (ψ n)) ∧
      ∃ qLimit : CostaParameterTorus,
        Tendsto (fun n => (q (ψ n)).val) atTop (𝓝 qLimit) ∧
        qLimit ≠ costaTorusProjection omega ∧
        0 < costaInvariantTorusSaddleScale qLimit ∧
        ∀ᶠ n in atTop,
          qLimit ∈ interior (costaPhysicalHoleDomain (ε (ψ n))) := by
  have hcompact : IsCompact (Set.univ : Set CostaParameterTorus) := isCompact_univ
  have hfreq : ∃ᶠ n in atTop,
      (q n).val ∈ (Set.univ : Set CostaParameterTorus) :=
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _).frequently
  obtain ⟨qLimit, hqLimit, ψ, hψ, hqψ⟩ :=
    hcompact.tendsto_subseq' hfreq
  have hεψ : Tendsto (fun n => ε (ψ n)) atTop (𝓝 0) :=
    hεlim.comp hψ.tendsto_atTop
  have hweightψ : Tendsto
      (fun n => costaPhysicalHoleWeight hHM (ε (ψ n)) (q (ψ n))) atTop
        (𝓝 thetaLimit) := by
    simpa only [Function.comp_def] using hweight.comp hψ.tendsto_atTop
  have hweightAtLimit : Tendsto
      (fun n => costaArticleSaddleWeight hHM ((q (ψ n)).val)) atTop
        (𝓝 (costaArticleSaddleWeight hHM qLimit)) := by
    have hcontinuous := (costaArticleSaddleWeight_continuous hHM).continuousAt
      (x := qLimit)
    simpa only [Function.comp_def, costaPhysicalHoleWeight] using
      hcontinuous.tendsto.comp hqψ
  have hlimitWeight : costaArticleSaddleWeight hHM qLimit = thetaLimit :=
    tendsto_nhds_unique hweightAtLimit hweightψ
  have hqLimitNe : qLimit ≠ costaTorusProjection omega := by
    intro heq
    rw [heq, costaArticleSaddleWeight_saddle] at hlimitWeight
    linarith
  have hscalePos : 0 < costaInvariantTorusSaddleScale qLimit :=
    costaInvariantTorusSaddleScale_pos qLimit hqLimitNe
  have hinterior : ∀ᶠ n in atTop,
      qLimit ∈ interior (costaPhysicalHoleDomain (ε (ψ n))) := by
    filter_upwards [hεψ.eventually (Iio_mem_nhds hscalePos)] with n hn
    have hopen : IsOpen {p : CostaParameterTorus |
        ε (ψ n) < costaInvariantTorusSaddleScale p} :=
      isOpen_lt continuous_const costaInvariantTorusSaddleScale_continuous
    have hsubset : {p : CostaParameterTorus |
        ε (ψ n) < costaInvariantTorusSaddleScale p} ⊆
          costaPhysicalHoleDomain (ε (ψ n)) := by
      intro p hp
      change ε (ψ n) < costaInvariantTorusSaddleScale p at hp
      exact hp.le
    have hopenSubset := hopen.subset_interior_iff.mpr hsubset
    exact hopenSubset hn
  exact ⟨ψ, hψ, hεψ, (fun n => hεpos (ψ n)),
    qLimit, hqψ, hqLimitNe, hscalePos, hinterior⟩

/-- Along actual article sources, a positive limiting physical weight turns
the normalized nonvanishing reading into a nonzero reading of the source
field itself. At the same selected points, vanishing actual Jacobi-target
norm forces the unweighted Jacobi residual to tend to zero. This is the
pointwise PDE data needed before extracting a regular local `C²` limit. -/
theorem costa_positive_weight_article_readings_have_nonzero_value_and_vanishing_jacobi
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (q : ∀ n, CostaPhysicalHoleCarrier (ε n))
    (thetaLimit : ℝ) (htheta : 0 < thetaLimit)
    (hweight : Tendsto (fun n => costaPhysicalHoleWeight hHM
      (ε n) (q n)) atTop (𝓝 thetaLimit))
    (a : ℝ) (ha : 0 < a)
    (hsource : ∀ᶠ n in atTop,
      a ≤ ‖(u n).val.1 (q n)‖)
    (jacobiTarget : ∀ n, CostaPhysicalHoleHolderTarget hHM (ε n) α)
    (hjacobiNorm : Tendsto (fun n => ‖jacobiTarget n‖) atTop (𝓝 0))
    (hjacobiRead : ∀ n, costaPhysicalHoleHolderTargetToContinuous hHM
      (ε n) (hε n) α (jacobiTarget n) =
        costaWeightedHoleJacobiContinuousOperator hHM (ε n) (hε n) α (u n)) :
    ∃ valueLower : ℝ, 0 < valueLower ∧
      (∀ᶠ n in atTop, valueLower ≤ ‖costaWeightedSourceValueContinuousOperator
        hHM (ε n) (hε n) α (u n) (q n)‖) ∧
      Tendsto (fun n => costaWeightedHoleJacobiContinuousOperator hHM
        (ε n) (hε n) α (u n) (q n)) atTop (𝓝 0) := by
  let halfWeight : ℝ := thetaLimit / 2
  have hhalfWeight : 0 < halfWeight := by
    dsimp [halfWeight]
    linarith
  have hweightLower : ∀ᶠ n in atTop,
      halfWeight ≤ costaPhysicalHoleWeight hHM (ε n) (q n) := by
    filter_upwards [hweight.eventually
      (Ioi_mem_nhds (show halfWeight < thetaLimit by dsimp [halfWeight]; linarith))]
      with n hn
    exact le_of_lt hn
  let valueLower : ℝ := halfWeight * a
  have hvalueLower : 0 < valueLower := mul_pos hhalfWeight ha
  have hfieldLower : ∀ᶠ n in atTop,
      valueLower ≤ ‖costaWeightedSourceValueContinuousOperator hHM
        (ε n) (hε n) α (u n) (q n)‖ := by
    filter_upwards [hweightLower, hsource] with n hw hs
    have hwpos : 0 < costaPhysicalHoleWeight hHM (ε n) (q n) :=
      costaPhysicalHoleWeight_pos hHM (ε n) (hε n) (q n)
    have hread : costaWeightedSourceValueContinuousOperator hHM
        (ε n) (hε n) α (u n) (q n) =
        costaPhysicalHoleWeight hHM (ε n) (q n) * (u n).val.1 (q n) := by
      rw [costaWeightedSourceValueContinuousOperator_apply,
        localWeightedHolderScalarMultiplier_apply, smul_eq_mul]
    have hnorm : ‖costaWeightedSourceValueContinuousOperator hHM
        (ε n) (hε n) α (u n) (q n)‖ =
        costaPhysicalHoleWeight hHM (ε n) (q n) *
          ‖(u n).val.1 (q n)‖ := by
      rw [hread, norm_mul, Real.norm_of_nonneg hwpos.le]
    rw [hnorm]
    dsimp [valueLower]
    calc
      halfWeight * a ≤
          costaPhysicalHoleWeight hHM (ε n) (q n) * a :=
        mul_le_mul_of_nonneg_right hw (le_of_lt ha)
      _ ≤ costaPhysicalHoleWeight hHM (ε n) (q n) *
          ‖(u n).val.1 (q n)‖ :=
        mul_le_mul_of_nonneg_left hs (le_of_lt hwpos)
  have hpointwiseBound (n : ℕ) :
      costaPhysicalHoleWeight hHM (ε n) (q n) *
        ‖costaWeightedHoleJacobiContinuousOperator hHM (ε n)
          (hε n) α (u n) (q n)‖ ≤ ‖jacobiTarget n‖ := by
    have hnorm := (costaPhysicalHoleHolderTarget_norm_iff hHM (ε n)
      (hε n) α (jacobiTarget n) ‖jacobiTarget n‖
      (norm_nonneg _)).mp le_rfl
    have hread := hnorm.1 (q n)
    rw [hjacobiRead n] at hread
    exact hread
  have hjacobi : Tendsto (fun n => costaWeightedHoleJacobiContinuousOperator hHM
      (ε n) (hε n) α (u n) (q n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_iff_forall_eventually_mem.mpr
    intro s hs
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs
    have hnormTail := hjacobiNorm.eventually
      (Iio_mem_nhds (mul_pos hhalfWeight hδ))
    filter_upwards [hweightLower, hnormTail] with n hw hj
    have hpoint : ‖costaWeightedHoleJacobiContinuousOperator hHM (ε n)
        (hε n) α (u n) (q n)‖ < δ := by
      by_contra hnot
      have hδle : δ ≤ ‖costaWeightedHoleJacobiContinuousOperator hHM
          (ε n) (hε n) α (u n) (q n)‖ := le_of_not_gt hnot
      have hprod : halfWeight * δ ≤
        costaPhysicalHoleWeight hHM (ε n) (q n) *
            ‖costaWeightedHoleJacobiContinuousOperator hHM (ε n)
              (hε n) α (u n) (q n)‖ := by
        exact mul_le_mul hw hδle (le_of_lt hδ)
          (le_of_lt (costaPhysicalHoleWeight_pos hHM (ε n) (hε n) (q n)))
      exact (not_lt_of_ge (hprod.trans (hpointwiseBound n))) hj
    have hballmem : ‖costaWeightedHoleJacobiContinuousOperator hHM (ε n)
        (hε n) α (u n) (q n)‖ ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      simpa [sub_zero, Real.norm_of_nonneg (norm_nonneg _)] using hpoint
    exact hball hballmem
  exact ⟨valueLower, hvalueLower, hfieldLower, hjacobi⟩


end SteklovLean.Costa
