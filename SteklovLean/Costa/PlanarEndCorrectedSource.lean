module

public import SteklovLean.Costa.PlanarChartRegularity
public import SteklovLean.Costa.PlanarEndSlopeFactor

@[expose] public section

/-! Smoothness of the actual planar-end vertical graph correction. -/

noncomputable section
namespace SteklovLean.Costa
open Filter Metric
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1200000

/-- Vertical graph height obtained from a normal source on the actual
compactified planar-end chart. The minus sign is the article's planar-end
choice `varsigma = -1`. -/
def costaPlanarEndCorrectedGraphHeight (normalSource : ℂ → ℝ) (q : ℂ) : ℝ :=
  costaPlanarChartHeight q - normalSource q * costaPlanarEndSlopeFactor q


/-- The actual weighted source, multiplied by the article's slope factor and
with its planar-end sign, is C² on a fixed disk of the true compactified
Costa chart. The same witness map records the target physical carrier and
strict interior-domain membership used to define that source. -/
theorem costaPlanarEndWeightedSource_corrected_height_contDiffOn_chart
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε (hε : 0 < ε), ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          ∃ q : C(Metric.closedBall (0 : ℂ) ρ, CostaPhysicalHoleCarrier ε),
            (∀ x, (q x).val = costaTorusProjection
              (costaPlanarInversionChart.symm x)) ∧
            (∀ x, (q x).val ∈ interior (costaPhysicalHoleDomain ε)) ∧
            (∀ (x : Metric.closedBall (0 : ℂ) ρ),
              |openLiftReading (costaPhysicalHoleInteriorLift ε)
              (costaPhysicalHoleInteriorReading ε)
              (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
                u.val.1) (costaPlanarInversionChart.symm x)| ≤
                (3 * costaArticleScaleRadius hHM) * ‖u‖) ∧
            ContDiffOn ℝ 2
              (costaPlanarEndCorrectedGraphHeight
                (fun z => openLiftReading (costaPhysicalHoleInteriorLift ε)
                  (costaPhysicalHoleInteriorReading ε)
                  (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
                    u.val.1) (costaPlanarInversionChart.symm z)))
              (Metric.closedBall (0 : ℂ) ρ) := by
  obtain ⟨ρsource, ε₀, hρsource, hε₀, hSourceData⟩ :=
    costaPlanarEndWeightedSource_contDiffOn_chart hHM
  obtain ⟨ρfactor, hρfactor, hFactorData⟩ :=
    exists_costaPlanarEndSlopeFactor_C2_disk
  let ρ : ℝ := min ρsource ρfactor
  have hρ : 0 < ρ := by dsimp [ρ]; exact lt_min hρsource hρfactor
  have hsourceLe : ρ ≤ ρsource := by dsimp [ρ]; exact min_le_left _ _
  have hfactorLe : ρ ≤ ρfactor := by dsimp [ρ]; exact min_le_right _ _
  have hsourceSubset : Metric.closedBall (0 : ℂ) ρ ⊆
      Metric.closedBall (0 : ℂ) ρsource := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    exact hz.trans hsourceLe
  have hfactorSubset : Metric.closedBall (0 : ℂ) ρ ⊆
      Metric.closedBall (0 : ℂ) ρfactor := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    exact hz.trans hfactorLe
  have hFactorOn : ContDiffOn ℝ 2 costaPlanarEndSlopeFactor
      (Metric.closedBall (0 : ℂ) ρ) := hFactorData.mono hfactorSubset
  refine ⟨ρ, ε₀, hρ, hε₀, ?_⟩
  intro ε hε hεsmall α u
  obtain ⟨qsource, hqsource, hinterior, hsourceOn, _⟩ :=
    hSourceData.2.2 ε hε hεsmall α u
  let D := Metric.closedBall (0 : ℂ) ρ
  let Ds := Metric.closedBall (0 : ℂ) ρsource
  let inc : D → Ds := fun x => ⟨x, hsourceSubset x.property⟩
  have hinc : Continuous inc :=
    continuous_subtype_val.subtype_mk (fun x => hsourceSubset x.property)
  let incMap : C(D, Ds) := ⟨inc, hinc⟩
  let q : C(D, CostaPhysicalHoleCarrier ε) := qsource.comp incMap
  have hq (x : D) : (q x).val =
      costaTorusProjection (costaPlanarInversionChart.symm x) := by
    simpa [q, incMap, inc] using hqsource (inc x)
  have hinterior' (x : D) : (q x).val ∈ interior (costaPhysicalHoleDomain ε) := by
    simpa [q, incMap, inc] using hinterior (inc x)
  let normalSource (z : ℂ) : ℝ :=
    openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
      (costaPlanarInversionChart.symm z)
  have hnormalOn : ContDiffOn ℝ 2 normalSource D := by
    simpa [normalSource] using hsourceOn.mono hsourceSubset
  have hheightOn : ContDiffOn ℝ 2 costaPlanarChartHeight D := by
    exact hSourceData.2.1.mono hsourceSubset
  have hcorrected : ContDiffOn ℝ 2 (costaPlanarEndCorrectedGraphHeight normalSource) D := by
    change ContDiffOn ℝ 2
      (fun z => costaPlanarChartHeight z - normalSource z * costaPlanarEndSlopeFactor z) D
    exact hheightOn.sub (hnormalOn.mul hFactorOn)
  refine ⟨q, hq, hinterior', ?_, ?_⟩
  · intro x
    have hx : costaPlanarInversionChart.symm x ∈ costaPhysicalHoleInteriorLift ε := by
      change costaTorusProjection (costaPlanarInversionChart.symm x) ∈
        interior (costaPhysicalHoleDomain ε)
      rw [← hq x]
      exact hinterior' x
    let z : costaPhysicalHoleInteriorLift ε :=
      ⟨costaPlanarInversionChart.symm x, hx⟩
    have hcarrier : costaPhysicalHoleInteriorReading ε z = q x := by
      apply Subtype.ext
      change costaTorusProjection (costaPlanarInversionChart.symm x) = (q x).val
      exact (hq x).symm
    have hread := openLiftReading_mem (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1) z
    rw [hcarrier] at hread
    have hread' : openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε)
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
        (costaPlanarInversionChart.symm x) =
        localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1 (q x) := by
      simpa [z] using hread
    have hvalue := costaPhysicalHoleWeightedSource_value_abs_le hHM ε hε α u (q x)
    have hweight := costaPhysicalHoleWeight_upper_bound hHM ε (q x)
    have hscale : 0 < costaArticleScaleRadius hHM := costaArticleScaleRadius_pos hHM
    have hAbs : |openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε)
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
        (costaPlanarInversionChart.symm x)| =
        costaPhysicalHoleWeight hHM ε (q x) * |u.val.1 (q x)| := by
      calc
        _ = |localWeightedHolderScalarMultiplier
            (costaPhysicalHoleWeight hHM ε) u.val.1 (q x)| := congrArg abs hread'
        _ = costaPhysicalHoleWeight hHM ε (q x) * |u.val.1 (q x)| := by
          rw [localWeightedHolderScalarMultiplier_apply, smul_eq_mul, abs_mul,
            abs_of_nonneg (costaPhysicalHoleWeight_pos hHM ε hε (q x)).le]
    exact hAbs.trans_le (mul_le_mul hweight hvalue (abs_nonneg _) (by positivity))
  · simpa [D, normalSource] using hcorrected


end SteklovLean.Costa
