module

public import SteklovLean.Costa.RescaledWeightScalePuncturedClassification
public import SteklovLean.Costa.UniformIntermediateCoordinates

@[expose] public section

/-! The actual weight-scale unit-circle nonvanishing contradicts the
classified punctured-plane diagonal in the intermediate regime. -/
noncomputable section

namespace SteklovLean.Costa

open Filter Topology
open scoped NNReal BoundedContinuousFunction

set_option maxHeartbeats 5000000

local instance intermediateGradientNormedAddCommGroup :
    NormedAddCommGroup (ℂ →L[ℝ] ℝ) := inferInstance
local instance intermediateGradientNormedSpace :
    NormedSpace ℝ (ℂ →L[ℝ] ℝ) := inferInstance
local instance intermediateHessianNormedAddCommGroup :
    NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := inferInstance
local instance intermediateHessianNormedSpace :
    NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := inferInstance

/-- In the intermediate regime, an actual normalized equivariant Costa
sequence cannot retain a positive value at a reading whose weight is the
observation scale. The unit-scale coordinates lie in one fixed compact ring;
uniform jet convergence there forces their actual readouts to zero, while the
actual source value forces them to stay away from zero. -/
theorem costa_actual_hole_intermediate_scale_contradicts_punctured_diagonal
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (q : ∀ n, CostaPhysicalHoleCarrier (ε n))
    (α : ℝ≥0) (hα : 0 < (α : ℝ)) (hαle : α ≤ 1)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (hequiv : ∀ n, u n ∈ costaPhysicalHoleArticleWeightedSource hHM
      (ε n) (hε n) α)
    (hinterior : ∀ᶠ n in atTop,
      (q n).val ∈ interior (costaPhysicalHoleDomain (ε n)))
    (hweight : Tendsto (fun n => costaPhysicalHoleWeight hHM (ε n) (q n))
      atTop (𝓝 0))
    (hratio : Tendsto (fun n => ε n /
      costaPhysicalHoleWeight hHM (ε n) (q n)) atTop (𝓝 0))
    (c : ℝ) (hc : 0 < c)
    (hsource : ∀ᶠ n in atTop, c ≤ ‖(u n).val.1 (q n)‖)
    (hερ : ∀ n, ε n < costaWeightedSourceValueHolderRadius hHM)
    (hY : Tendsto (fun n =>
      ‖costaWeightedHoleJacobi hHM (ε n) (hε n) (hερ n) α hαle (u n)‖)
      atTop (𝓝 0)) :
    False := by
  let scale : ℕ → ℝ := fun n => costaPhysicalHoleWeight hHM (ε n) (q n)
  have hscalePos (n : ℕ) : 0 < scale n :=
    costaPhysicalHoleWeight_pos hHM (ε n) (hε n) (q n)
  have hscale : Tendsto scale atTop (𝓝 0) := by
    simpa [scale] using hweight
  have hratio' : Tendsto (fun n => ε n / scale n) atTop (𝓝 0) := by
    simpa [scale] using hratio
  obtain ⟨z, hzInterior, hproject, hcoordinates, hratioUnit,
    hnonvanishing, hscaledResidual⟩ :=
    costa_actual_hole_intermediate_regime_has_nonvanishing_unit_scale_data
      hHM ε hε q α u hinterior hweight hratio c hc hsource hερ hαle hY
  obtain ⟨φ, hφ, F, L, hlim, hactual, hcompat, _, _, _, hzero⟩ :=
    costaWeightScalePuncturedJet_exists_classified_diagonal hHM α hα hαle
      ε scale hε hscalePos hερ hscale hratio' u hu hequiv hY
  let x : ℕ → ℂ := fun n =>
    (Real.pi / scale n) • (z n - omega)
  have hcoordinates' : Tendsto (fun n => ‖x (φ n)‖) atTop (𝓝 1) := by
    change Tendsto (fun n =>
      ‖(Real.pi / scale (φ n)) • (z (φ n) - omega)‖) atTop (𝓝 1)
    exact hcoordinates.comp hφ.tendsto_atTop
  let a := costaRescaledPuncturedAnnulusInner 0
  let b := costaRescaledPuncturedAnnulusOuter 0
  have ha : 0 < a := by simpa [a] using costaRescaledPuncturedAnnulusInner_pos 0
  have hmem : a < (1 : ℝ) ∧ (1 : ℝ) < b := by
    constructor
    · norm_num [a, costaRescaledPuncturedAnnulusInner]
    · norm_num [b, costaRescaledPuncturedAnnulusOuter]
  have hring : ∀ᶠ n in atTop, a < ‖x (φ n)‖ ∧ ‖x (φ n)‖ < b := by
    filter_upwards [hcoordinates'.eventually (Ioo_mem_nhds hmem.1 hmem.2)] with n hn
    exact hn
  obtain ⟨Nnonvanishing, hNnonvanishing⟩ :=
    Filter.eventually_atTop.mp hnonvanishing
  have hφtail : ∀ᶠ n in atTop, Nnonvanishing ≤ φ n :=
    hφ.tendsto_atTop.eventually (eventually_ge_atTop Nnonvanishing)
  have hnonvanishing' : ∀ᶠ n in atTop,
      c ≤ ‖costaPhysicalHoleWeightScaleJacobiReadout hHM (ε (φ n))
        (hε (φ n)) α (u (φ n)) (scale (φ n)) (x (φ n))‖ := by
    filter_upwards [hφtail] with n hn
    exact hNnonvanishing (φ n) hn
  have hnormDifference : Tendsto (fun n => ‖F 0 (φ n) - L 0‖)
      atTop (𝓝 0) := by
    have hdifference : Tendsto (fun n => F 0 (φ n) - L 0)
        atTop (𝓝 0) := by
      simpa using (hlim 0).sub_const (L 0)
    simpa only [Function.comp_def, norm_zero] using
      continuous_norm.continuousAt.tendsto.comp hdifference
  have hreadBound : ∀ᶠ n in atTop,
      ‖costaPhysicalHoleWeightScaleJacobiReadout hHM (ε (φ n))
        (hε (φ n)) α (u (φ n)) (scale (φ n)) (x (φ n))‖ ≤
          ‖F 0 (φ n) - L 0‖ := by
    filter_upwards [hring, hactual 0] with n hnring hnactual
    let y : CostaRescaledAnnulus a b :=
      ⟨x (φ n), ⟨le_of_lt hnring.1, le_of_lt hnring.2⟩⟩
    have hyne : y.1 ≠ 0 := norm_pos_iff.mp (lt_trans ha hnring.1)
    have hglue := costaWeightScalePuncturedLimitValue_eq_on_annulus
      L hcompat 0 ⟨y.1, hyne⟩ hnring.1 hnring.2
    have hlocalZero : (L 0 y).1 = 0 := by
      have hzero' := hzero ⟨y.1, hyne⟩
      rw [hglue] at hzero'
      simpa [y] using hzero'
    have hjet := hnactual y
    have hvalue : (F 0 (φ n) y).1 =
        costaPhysicalHoleWeightScaleJacobiReadout hHM (ε (φ n))
          (hε (φ n)) α (u (φ n)) (scale (φ n)) (x (φ n)) := by
      simpa [y, costaWeightScaleActualJetField, x] using
        congrArg Prod.fst hjet
    calc
      ‖costaPhysicalHoleWeightScaleJacobiReadout hHM (ε (φ n))
          (hε (φ n)) α (u (φ n)) (scale (φ n)) (x (φ n))‖ =
          ‖(F 0 (φ n) y).1 - (L 0 y).1‖ := by
            rw [hvalue, hlocalZero]
            simp
      _ ≤ ‖F 0 (φ n) y - L 0 y‖ := by
            change ‖(F 0 (φ n) y - L 0 y).1‖ ≤ _
            exact norm_fst_le _
      _ ≤ ‖F 0 (φ n) - L 0‖ := (F 0 (φ n) - L 0).norm_coe_le_norm y
  have hsmall : ∀ᶠ n in atTop,
      ‖costaPhysicalHoleWeightScaleJacobiReadout hHM (ε (φ n))
        (hε (φ n)) α (u (φ n)) (scale (φ n)) (x (φ n))‖ < c := by
    filter_upwards [hreadBound,
      hnormDifference.eventually (Iio_mem_nhds hc)] with n hbound hsmall
    exact lt_of_le_of_lt hbound hsmall
  obtain ⟨n, hn⟩ := (hsmall.and hnonvanishing').exists
  exact (not_lt_of_ge hn.2) hn.1

end SteklovLean.Costa
