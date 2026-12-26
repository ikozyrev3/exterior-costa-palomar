module

public import SteklovLean.Costa.CatenoidalEndInversionAdapter
public import SteklovLean.Costa.CatenoidalEndSourceHolder
public import SteklovLean.Costa.EndInversionLogJetTaylor
public import SteklovLean.Costa.WeightedSourceRegularity

@[expose] public section

/-! The actual article normal-to-vertical multiplier on Costa's catenoidal
ends, expressed through the inverted logarithmic graph jet. -/

noncomputable section
namespace SteklovLean.Costa

open Filter Metric Set
open scoped Topology ContDiff NNReal

theorem endInversionLogGraphJet_contDiffAt
    {h : ℂ → ℝ} {x : ℂ} (hh : ContDiffAt ℝ ∞ h x) :
    ContDiffAt ℝ ∞ (fun y => endInversionLogGraphJet h y) x := by
  have hD1 : ContDiffAt ℝ ∞ (fderiv ℝ h) x :=
    hh.fderiv_right (m := ∞) (by simp)
  have hD2 : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ h)) x :=
    hD1.fderiv_right (m := ∞) (by simp)
  have hgrad1 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ h y 1) x :=
    hD1.clm_apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℂ => (1 : ℂ)) x)
  have hgradI : ContDiffAt ℝ ∞ (fun y => fderiv ℝ h y Complex.I) x :=
    hD1.clm_apply (contDiffAt_const :
      ContDiffAt ℝ ∞ (fun _ : ℂ => Complex.I) x)
  have hH1 : ContDiffAt ℝ ∞
      (fun y => fderiv ℝ (fderiv ℝ h) y 1) x :=
    hD2.clm_apply (contDiffAt_const :
      ContDiffAt ℝ ∞ (fun _ : ℂ => (1 : ℂ)) x)
  have hHI : ContDiffAt ℝ ∞
      (fun y => fderiv ℝ (fderiv ℝ h) y Complex.I) x :=
    hD2.clm_apply (contDiffAt_const :
      ContDiffAt ℝ ∞ (fun _ : ℂ => Complex.I) x)
  have hH11 : ContDiffAt ℝ ∞
      (fun y => fderiv ℝ (fderiv ℝ h) y 1 1) x :=
    hH1.clm_apply (contDiffAt_const :
      ContDiffAt ℝ ∞ (fun _ : ℂ => (1 : ℂ)) x)
  have hH1I : ContDiffAt ℝ ∞
      (fun y => fderiv ℝ (fderiv ℝ h) y 1 Complex.I) x :=
    hH1.clm_apply (contDiffAt_const :
      ContDiffAt ℝ ∞ (fun _ : ℂ => Complex.I) x)
  have hHII : ContDiffAt ℝ ∞
      (fun y => fderiv ℝ (fderiv ℝ h) y Complex.I Complex.I) x :=
    hHI.clm_apply (contDiffAt_const :
      ContDiffAt ℝ ∞ (fun _ : ℂ => Complex.I) x)
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · change ContDiffAt ℝ ∞ (fun y : ℂ => y.re) x
    exact Complex.reCLM.contDiff.contDiffAt
  · change ContDiffAt ℝ ∞ (fun y : ℂ => y.im) x
    exact Complex.imCLM.contDiff.contDiffAt
  · exact hgrad1
  · exact hgradI
  · exact hH11
  · exact hH1I
  · exact hHII

/-- The catenoidal normal-to-vertical multiplier is exactly the positive
denominator root of the article's inverted-end operator on the actual graph
jet. -/
def costaCatenoidalEndSlopeFactor (a : ℝ) (h : ℂ → ℝ) (y : ℂ) : ℝ :=
  endInversionLogDenominatorRoot a (endInversionLogGraphJet h y)

theorem costaCatenoidalEndSlopeFactor_contDiffAt
    (a : ℝ) {h : ℂ → ℝ} {y : ℂ} (hh : ContDiffAt ℝ ∞ h y) :
    ContDiffAt ℝ ∞ (costaCatenoidalEndSlopeFactor a h) y := by
  have hjet := endInversionLogGraphJet_contDiffAt hh
  have hrootTop := endInversionLogDenominatorRoot_contDiffAt a
    (endInversionLogGraphJet h y)
  have hroot : ContDiffAt ℝ ∞ (endInversionLogDenominatorRoot a)
      (endInversionLogGraphJet h y) := hrootTop.of_le (by simp)
  change ContDiffAt ℝ ∞
    (endInversionLogDenominatorRoot a ∘
      (fun z => endInversionLogGraphJet h z)) y
  simpa only [costaCatenoidalEndSlopeFactor, Function.comp_apply] using
    ContDiffAt.comp (f := fun z => endInversionLogGraphJet h z)
      (g := endInversionLogDenominatorRoot a) y hroot hjet


/-- The article's actual catenoidal correction is `f + N sqrt(1+sB)` on
both catenoidal ends (`varsigma = +1`). The lower and upper base germs and
their signed logarithmic coefficients are kept as separate arguments. -/
def costaCatenoidalEndCorrectedGraphHeight
    (base normalSource : ℂ → ℝ) (a : ℝ) (y : ℂ) : ℝ :=
  base y + normalSource y * costaCatenoidalEndSlopeFactor a base y


set_option maxHeartbeats 5000000 in
theorem costaCatenoidalEndWeightedSource_corrected_height_contDiffOn_chart
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a : ℝ)
    (endParameter : ℂ → ℂ) (base : ℂ → ℝ)
    (hparameter : ContDiffAt ℝ ∞ endParameter 0)
    (hbase : ContDiffAt ℝ ∞ base 0)
    (hchart : ∃ (ρsource ε₀ : ℝ), 0 < ρsource ∧ 0 < ε₀ ∧
      ∀ ε (hε : 0 < ε), ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          ∃ q : C(Metric.closedBall (0 : ℂ) ρsource,
              CostaPhysicalHoleCarrier ε),
            (∀ x, (q x).val = costaTorusProjection (endParameter x)) ∧
            (∀ x, (q x).val ∈ interior (costaPhysicalHoleDomain ε))) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε (hε : 0 < ε), ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          ∃ q : C(Metric.closedBall (0 : ℂ) ρ, CostaPhysicalHoleCarrier ε),
            (∀ x, (q x).val = costaTorusProjection (endParameter x)) ∧
            (∀ x, (q x).val ∈ interior (costaPhysicalHoleDomain ε)) ∧
            ContDiffOn ℝ 2
              (costaCatenoidalEndCorrectedGraphHeight base
                (fun y => openLiftReading (costaPhysicalHoleInteriorLift ε)
                  (costaPhysicalHoleInteriorReading ε)
                  (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
                    u.val.1) (endParameter y)) a)
              (Metric.closedBall (0 : ℂ) ρ) := by
  obtain ⟨ρsource, εsource, hρsource, hεsource, hSourceData⟩ := hchart
  have hslope : ContDiffAt ℝ ∞
      (costaCatenoidalEndSlopeFactor a base) 0 :=
    costaCatenoidalEndSlopeFactor_contDiffAt a hbase
  have hparameter2 : ContDiffAt ℝ 2 endParameter 0 :=
    hparameter.of_le (by norm_num)
  have hbase2 : ContDiffAt ℝ 2 base 0 := hbase.of_le (by norm_num)
  have hslope2 : ContDiffAt ℝ 2 (costaCatenoidalEndSlopeFactor a base) 0 :=
    hslope.of_le (by norm_num)
  obtain ⟨Uparameter, hUparameter, hparameterU⟩ :=
    hparameter2.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨rparameter, hrparameter, hparameterBall⟩ :=
    Metric.mem_nhds_iff.mp hUparameter
  obtain ⟨Ubase, hUbase, hbaseU⟩ :=
    hbase2.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨rbase, hrbase, hbaseBall⟩ := Metric.mem_nhds_iff.mp hUbase
  obtain ⟨Uslope, hUslope, hslopeU⟩ :=
    hslope2.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨rslope, hrslope, hslopeBall⟩ := Metric.mem_nhds_iff.mp hUslope
  let r : ℝ := min ρsource (min rparameter (min rbase rslope))
  let ρ : ℝ := r / 2
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min hρsource (lt_min hrparameter (lt_min hrbase hrslope))
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hrsource : r ≤ ρsource := by dsimp [r]; exact min_le_left _ _
  have hrparameter' : r ≤ rparameter := by
    dsimp [r]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hrbase' : r ≤ rbase := by
    dsimp [r]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrslope' : r ≤ rslope := by
    dsimp [r]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hparameterSub : Metric.ball (0 : ℂ) r ⊆ Uparameter := by
    exact (Metric.ball_subset_ball hrparameter').trans hparameterBall
  have hbaseSub : Metric.ball (0 : ℂ) r ⊆ Ubase := by
    exact (Metric.ball_subset_ball hrbase').trans hbaseBall
  have hslopeSub : Metric.ball (0 : ℂ) r ⊆ Uslope := by
    exact (Metric.ball_subset_ball hrslope').trans hslopeBall
  have hparameterOn : ContDiffOn ℝ 2 endParameter (Metric.ball (0 : ℂ) r) :=
    hparameterU.mono hparameterSub
  have hbaseOn : ContDiffOn ℝ 2 base (Metric.ball (0 : ℂ) r) :=
    hbaseU.mono hbaseSub
  have hslopeOn : ContDiffOn ℝ 2 (costaCatenoidalEndSlopeFactor a base)
      (Metric.ball (0 : ℂ) r) :=
    hslopeU.mono hslopeSub
  refine ⟨ρ, εsource, hρ, hεsource, ?_⟩
  intro ε hε hεsmall α u
  obtain ⟨qsource, hqsource, hinterior⟩ :=
    hSourceData ε hε hεsmall α u
  let Dsource := Metric.closedBall (0 : ℂ) ρsource
  let D := Metric.closedBall (0 : ℂ) ρ
  have hρsource' : ρ ≤ ρsource := by
    dsimp [ρ, r]
    have hmin : min ρsource (min rparameter (min rbase rslope)) ≤ ρsource :=
      min_le_left _ _
    linarith
  have hsubset : D ⊆ Dsource := by
    intro x hx
    rw [Metric.mem_closedBall] at hx ⊢
    exact hx.trans hρsource'
  let inc : D → Dsource := fun x => ⟨x, hsubset x.property⟩
  have hinc : Continuous inc :=
    continuous_subtype_val.subtype_mk (fun x => hsubset x.property)
  let incMap : C(D, Dsource) := ⟨inc, hinc⟩
  let q : C(D, CostaPhysicalHoleCarrier ε) := qsource.comp incMap
  have hq (x : D) : (q x).val = costaTorusProjection (endParameter x) := by
    simpa [q, incMap, inc] using hqsource (inc x)
  have hinterior' (x : D) :
      (q x).val ∈ interior (costaPhysicalHoleDomain ε) := by
    simpa [q, incMap, inc] using hinterior (inc x)
  have hsourceMaps : Set.MapsTo endParameter (Metric.ball (0 : ℂ) r)
      (costaPhysicalHoleInteriorLift ε) := by
    intro y hy
    let x : Dsource := ⟨y, by
      change dist y 0 ≤ ρsource
      have hyr : dist y 0 < r := Metric.mem_ball.mp hy
      exact hyr.le.trans hrsource⟩
    change costaTorusProjection (endParameter y) ∈
      interior (costaPhysicalHoleDomain ε)
    have hi := hinterior x
    rw [hqsource x] at hi
    simpa [x] using hi
  have hsourceOn : ContDiffOn ℝ 2
      (fun y => openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε)
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
        (endParameter y)) (Metric.ball (0 : ℂ) r) := by
    let F := openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
    have hF : ContDiffOn ℝ 2 F (costaPhysicalHoleInteriorLift ε) := by
      simpa only [F] using costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u
    change ContDiffOn ℝ 2 (F ∘ endParameter) (Metric.ball (0 : ℂ) r)
    exact hF.comp hparameterOn hsourceMaps
  have hcorrectedOn : ContDiffOn ℝ 2
      (costaCatenoidalEndCorrectedGraphHeight base
        (fun y => openLiftReading (costaPhysicalHoleInteriorLift ε)
          (costaPhysicalHoleInteriorReading ε)
          (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
          (endParameter y)) a) (Metric.ball (0 : ℂ) r) := by
    change ContDiffOn ℝ 2
      (fun y => base y +
        openLiftReading (costaPhysicalHoleInteriorLift ε)
          (costaPhysicalHoleInteriorReading ε)
          (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
          (endParameter y) * costaCatenoidalEndSlopeFactor a base y)
      (Metric.ball (0 : ℂ) r)
    exact hbaseOn.add (hsourceOn.mul hslopeOn)
  have hρr : ρ < r := by dsimp [ρ]; linarith
  have hclosed : D ⊆ Metric.ball (0 : ℂ) r := by
    intro x hx
    exact Metric.closedBall_subset_ball hρr hx
  refine ⟨q, hq, hinterior', hcorrectedOn.mono hclosed⟩

/-- Actual C² corrected graph at Costa's lower catenoidal end, with the
physical carrier, strict-hole interior, and lower signed coefficient explicit. -/
theorem costaLowerCatenoidalEndWeightedSource_corrected_height_contDiffOn_chart
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε (hε : 0 < ε), ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          ∃ q : C(Metric.closedBall (0 : ℂ) ρ, CostaPhysicalHoleCarrier ε),
            (∀ x, (q x).val = costaTorusProjection
              (costaLowerCatenoidalEndParameter x)) ∧
            (∀ x, (q x).val ∈ interior (costaPhysicalHoleDomain ε)) ∧
            ContDiffOn ℝ 2
              (costaCatenoidalEndCorrectedGraphHeight
                costaHalfInvertedGraphCorrection
                (fun y => openLiftReading (costaPhysicalHoleInteriorLift ε)
                  (costaPhysicalHoleInteriorReading ε)
                  (localWeightedHolderScalarMultiplier
                    (costaPhysicalHoleWeight hHM ε) u.val.1)
                  (costaLowerCatenoidalEndParameter y))
                (-costaCatenoidLogCoefficient))
              (Metric.closedBall (0 : ℂ) ρ) := by
  obtain ⟨ρsource, εsource, c, K, hρsource, hεsource, hc, hK, hSourceData⟩ :=
    costaLowerCatenoidalEndWeightedSource_hessian_holder hHM
  have hchart : ∃ (ρsource ε₀ : ℝ), 0 < ρsource ∧ 0 < ε₀ ∧
      ∀ ε (hε : 0 < ε), ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          ∃ q : C(Metric.closedBall (0 : ℂ) ρsource,
              CostaPhysicalHoleCarrier ε),
            (∀ x, (q x).val = costaTorusProjection
              (costaLowerCatenoidalEndParameter x)) ∧
            (∀ x, (q x).val ∈ interior (costaPhysicalHoleDomain ε)) := by
    refine ⟨ρsource, εsource, hρsource, hεsource, ?_⟩
    intro ε hε hεsmall α u
    obtain ⟨q, _, hinterior, hq, _⟩ := hSourceData ε hε hεsmall α u
    exact ⟨q, hq, hinterior⟩
  exact costaCatenoidalEndWeightedSource_corrected_height_contDiffOn_chart
    hHM (-costaCatenoidLogCoefficient) costaLowerCatenoidalEndParameter
    costaHalfInvertedGraphCorrection
    costaLowerCatenoidalEndParameter_contDiffAt_zero
    contDiffAt_costaHalfInvertedGraphCorrection hchart

/-- Actual C² corrected graph at Costa's upper catenoidal end, with the
physical carrier, strict-hole interior, and upper signed coefficient explicit. -/
theorem costaUpperCatenoidalEndWeightedSource_corrected_height_contDiffOn_chart
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε (hε : 0 < ε), ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          ∃ q : C(Metric.closedBall (0 : ℂ) ρ, CostaPhysicalHoleCarrier ε),
            (∀ x, (q x).val = costaTorusProjection
              (costaUpperCatenoidalEndParameter x)) ∧
            (∀ x, (q x).val ∈ interior (costaPhysicalHoleDomain ε)) ∧
            ContDiffOn ℝ 2
              (costaCatenoidalEndCorrectedGraphHeight
                costaUpperInvertedGraphCorrection
                (fun y => openLiftReading (costaPhysicalHoleInteriorLift ε)
                  (costaPhysicalHoleInteriorReading ε)
                  (localWeightedHolderScalarMultiplier
                    (costaPhysicalHoleWeight hHM ε) u.val.1)
                  (costaUpperCatenoidalEndParameter y))
                costaCatenoidLogCoefficient)
              (Metric.closedBall (0 : ℂ) ρ) := by
  obtain ⟨ρsource, εsource, c, K, hρsource, hεsource, hc, hK, hSourceData⟩ :=
    costaUpperCatenoidalEndWeightedSource_hessian_holder hHM
  have hchart : ∃ (ρsource ε₀ : ℝ), 0 < ρsource ∧ 0 < ε₀ ∧
      ∀ ε (hε : 0 < ε), ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          ∃ q : C(Metric.closedBall (0 : ℂ) ρsource,
              CostaPhysicalHoleCarrier ε),
            (∀ x, (q x).val = costaTorusProjection
              (costaUpperCatenoidalEndParameter x)) ∧
            (∀ x, (q x).val ∈ interior (costaPhysicalHoleDomain ε)) := by
    refine ⟨ρsource, εsource, hρsource, hεsource, ?_⟩
    intro ε hε hεsmall α u
    obtain ⟨q, _, hinterior, hq, _⟩ := hSourceData ε hε hεsmall α u
    exact ⟨q, hq, hinterior⟩
  exact costaCatenoidalEndWeightedSource_corrected_height_contDiffOn_chart
    hHM costaCatenoidLogCoefficient costaUpperCatenoidalEndParameter
    costaUpperInvertedGraphCorrection
    costaUpperCatenoidalEndParameter_contDiffAt_zero
    contDiffAt_costaUpperInvertedGraphCorrection hchart

end SteklovLean.Costa
