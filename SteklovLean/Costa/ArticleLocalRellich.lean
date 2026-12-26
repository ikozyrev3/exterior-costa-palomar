module

public import SteklovLean.CompactSupportFourierOperator
public import SteklovLean.CompactSupportH2Rellich
public import SteklovLean.FourierL1L2Compatibility
public import SteklovLean.FrequencyBallH1Measure
public import SteklovLean.GlobalH1FrequencyMeasure
public import SteklovLean.LpMeasureSplit
public import SteklovLean.TotallyBoundedByRestrictions

@[expose] public section

/-! # Local Rellich compactness from first-order Sobolev control

On a fixed bounded spatial support, a bounded family of Fourier-side Bessel
`H¹` classes has a totally bounded image in ordinary `L²`. Low frequencies
are compact by the common-support Fourier operator. High frequencies are
uniformly small by the first-order Bessel weight. This is the local
`H¹ → L²` Rellich step used later for the reflected Costa chart cutoffs.
-/

noncomputable section

open MeasureTheory Metric Set Filter FourierTransform
open scoped ENNReal

namespace SteklovLean.Costa.ArticleLocalRellich

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Read the inverse Fourier transform of a Bessel `H¹` class on a fixed
measurable spatial support. -/
def spatialRestriction {K : Set V} (_hK : MeasurableSet K)
    (F : Lp ℂ 2 (GlobalH1FrequencyMeasure.measure V)) :
    Lp ℂ 2 (volume.restrict K) :=
  LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
    (Measure.restrict_le_self : volume.restrict K ≤ (volume : Measure V))
    (GlobalH1FrequencyMeasure.toSpatialL2 V F)

/-- Zero extension after restriction to the fixed spatial support. -/
def spatialProjection {K : Set V} (hK : MeasurableSet K) :
    Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  (RestrictedLpZeroExtension.zeroExtension (𝕜 := ℂ) (p := 2) volume hK).toContinuousLinearMap.comp
    (LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
      (Measure.restrict_le_self : volume.restrict K ≤ (volume : Measure V)))

/-- If an `L²` class vanishes off `K`, restriction followed by zero extension
recovers it. -/
theorem spatialProjection_eq_self_of_ae_zero {K : Set V} (hK : MeasurableSet K)
    (u : Lp ℂ 2 (volume : Measure V))
    (hz : ∀ᵐ x ∂(volume : Measure V), x ∉ K → u x = 0) :
    spatialProjection hK u = u := by
  let r : Lp ℂ 2 (volume.restrict K) :=
    LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
      (Measure.restrict_le_self : volume.restrict K ≤ (volume : Measure V)) u
  have hr : (r : V → ℂ) =ᵐ[volume.restrict K] (u : V → ℂ) := by
    exact LpMeasureRestriction.continuous_coe_ae (𝕜 := ℂ)
      (E := ℂ) (p := 2) (μ := (volume : Measure V))
      (ν := volume.restrict K) Measure.restrict_le_self u
  have hext := RestrictedLpZeroExtension.zeroExtension_coe_ae
    (𝕜 := ℂ) (p := 2) volume hK r hr
  apply Lp.ext
  have hind : K.indicator (u : V → ℂ) =ᵐ[volume] (u : V → ℂ) := by
    filter_upwards [hz] with x hx
    by_cases hxK : x ∈ K
    · simp [hxK]
    · simp [hxK, hx hxK]
  have hp :
      ((spatialProjection hK u : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume]
        K.indicator (u : V → ℂ) := by
    simpa [spatialProjection, r, ContinuousLinearMap.comp_apply] using hext
  exact hp.trans hind

/-- A supported physical value is exactly the inverse Fourier transform of
the zero extension of its restriction to `K`. -/
theorem toSpatialL2_eq_zeroExtension {K : Set V} (hK : MeasurableSet K)
    (F : Lp ℂ 2 (GlobalH1FrequencyMeasure.measure V))
    (hz : ∀ᵐ x ∂(volume : Measure V), x ∉ K →
      GlobalH1FrequencyMeasure.toSpatialL2 V F x = 0) :
    GlobalH1FrequencyMeasure.toSpatialL2 V F =
      RestrictedLpZeroExtension.zeroExtension (𝕜 := ℂ) (p := 2) volume hK
        (spatialRestriction hK F) := by
  have hp := spatialProjection_eq_self_of_ae_zero hK
    (GlobalH1FrequencyMeasure.toSpatialL2 V F) hz
  change (RestrictedLpZeroExtension.zeroExtension (𝕜 := ℂ) (p := 2) volume hK).toContinuousLinearMap
      ((LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
        (Measure.restrict_le_self : volume.restrict K ≤ (volume : Measure V)))
        (GlobalH1FrequencyMeasure.toSpatialL2 V F)) = _ at hp
  exact hp.symm

/-- Fourier representatives of a supported `H¹` class agree almost
everywhere with the classical Fourier integral of its restriction to `K`. -/
theorem frequency_coe_ae_eq_classical {K : Set V} (hK : MeasurableSet K)
    [IsFiniteMeasure (volume.restrict K)]
    (F : Lp ℂ 2 (GlobalH1FrequencyMeasure.measure V))
    (hz : ∀ᵐ x ∂(volume : Measure V), x ∉ K →
      GlobalH1FrequencyMeasure.toSpatialL2 V F x = 0) :
    (F : V → ℂ) =ᵐ[volume]
      (Real.Lp.fourierTransform
        (CompactSupportL2ToL1.compactSupport (𝕜 := ℂ) volume hK
          (spatialRestriction hK F)) : V → ℂ) := by
  let u : Lp ℂ 2 (volume.restrict K) := spatialRestriction hK F
  let z : Lp ℂ 2 (volume : Measure V) :=
    RestrictedLpZeroExtension.zeroExtension (𝕜 := ℂ) (p := 2) volume hK u
  let z₁ : Lp ℂ 1 (volume : Measure V) :=
    CompactSupportL2ToL1.compactSupport (𝕜 := ℂ) volume hK u
  have hspace : GlobalH1FrequencyMeasure.toSpatialL2 V F = z :=
    toSpatialL2_eq_zeroExtension hK F hz
  have hfreq : GlobalH1FrequencyMeasure.toFrequencyL2 V F = 𝓕 z := by
    calc
      GlobalH1FrequencyMeasure.toFrequencyL2 V F =
          𝓕 (GlobalH1FrequencyMeasure.toSpatialL2 V F) := by
        exact (fourier_fourierInv_eq
          (GlobalH1FrequencyMeasure.toFrequencyL2 V F)).symm
      _ = 𝓕 z := by rw [hspace]
  have hfread :
      (GlobalH1FrequencyMeasure.toFrequencyL2 V F : V → ℂ) =ᵐ[volume] (F : V → ℂ) :=
    LpMeasureRestriction.continuous_coe_ae (𝕜 := ℂ)
      (GlobalH1FrequencyMeasure.volume_le V) F
  have hfreq_ae :
      (GlobalH1FrequencyMeasure.toFrequencyL2 V F : V → ℂ) =ᵐ[volume]
        ((𝓕 z : Lp ℂ 2 (volume : Measure V)) : V → ℂ) := by
    rw [hfreq]
  have hzFourier := FourierL1L2Compatibility.fourier_ae_eq_of_coe_ae_eq z₁ z
    (CompactSupportH2Rellich.compactSupport_coe_ae_zeroExtension hK u)
  exact hfread.symm.trans (hfreq_ae.trans hzFourier)

/-- Restrict an ordinary frequency `L²` class to a closed frequency ball,
then read it on the compact ball subtype. -/
def ballRestriction (R : ℝ) :
    Lp ℂ 2 (volume : Measure V) →L[ℂ]
      Lp ℂ 2 (FrequencyBallH1Measure.ballVolume V R) :=
  (Lp.compMeasurePreservingₗᵢ ℂ Subtype.val
      (measurePreserving_subtype_coe (μa := (volume : Measure V))
        (measurableSet_closedBall : MeasurableSet (closedBall (0 : V) R)))).toContinuousLinearMap.comp
    (LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
      (Measure.restrict_le_self :
        (volume : Measure V).restrict (closedBall (0 : V) R) ≤ volume))

/-- The ball-subtype reading is almost everywhere the original frequency
representative. -/
theorem ballRestriction_coe_ae (R : ℝ) (f : Lp ℂ 2 (volume : Measure V)) :
    (ballRestriction (V := V) R f : FrequencyBallH1Measure.Ball V R → ℂ) =ᵐ[
      FrequencyBallH1Measure.ballVolume V R] fun ξ ↦ (f : V → ℂ) ξ := by
  let hmp := measurePreserving_subtype_coe (μa := (volume : Measure V))
    (measurableSet_closedBall : MeasurableSet (closedBall (0 : V) R))
  have hr := LpMeasureRestriction.continuous_coe_ae (𝕜 := ℂ) (E := ℂ) (p := 2)
    (Measure.restrict_le_self :
      (volume : Measure V).restrict (closedBall (0 : V) R) ≤ volume) f
  exact (Lp.coeFn_compMeasurePreserving _ hmp).trans
    (hmp.quasiMeasurePreserving.ae_eq_comp hr)

/-- The ball-subtype operator has the same norm as restricting to the ambient
closed ball. -/
theorem norm_ballRestriction (R : ℝ) (f : Lp ℂ 2 (volume : Measure V)) :
    ‖ballRestriction (V := V) R f‖ =
      ‖LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
        (Measure.restrict_le_self :
          (volume : Measure V).restrict (closedBall (0 : V) R) ≤ volume) f‖ :=
  Lp.norm_compMeasurePreserving _ _

/-- On every frequency ball, restriction of a supported `H¹` class's
unweighted Fourier reading is exactly the compact-support Fourier operator. -/
theorem ballRestriction_supported_eq {K : Set V} (hK : MeasurableSet K)
    [IsFiniteMeasure (volume.restrict K)]
    (R : ℝ) (F : Lp ℂ 2 (GlobalH1FrequencyMeasure.measure V))
    (hz : ∀ᵐ x ∂(volume : Measure V), x ∉ K →
      GlobalH1FrequencyMeasure.toSpatialL2 V F x = 0) :
    ballRestriction (V := V) R (GlobalH1FrequencyMeasure.toFrequencyL2 V F) =
      CompactSupportFourierOperator.lowFrequencyLpOperator hK
        (FrequencyBallH1Measure.ballVolume V R)
        (FrequencyBallH1Measure.inclusion V R)
        (spatialRestriction hK F) := by
  let hmp := measurePreserving_subtype_coe
    (μa := (volume : Measure V))
    (measurableSet_closedBall : MeasurableSet (closedBall (0 : V) R))
  have hleft := ballRestriction_coe_ae (V := V) R
    (GlobalH1FrequencyMeasure.toFrequencyL2 V F)
  have hclass := frequency_coe_ae_eq_classical hK F hz
  have hclassBall := hmp.quasiMeasurePreserving.ae_eq_comp
    (hclass.filter_mono (ae_mono Measure.restrict_le_self))
  have hFread := LpMeasureRestriction.continuous_coe_ae
    (𝕜 := ℂ) (E := ℂ) (p := 2)
    (GlobalH1FrequencyMeasure.volume_le V) F
  have hFreadBall := hmp.quasiMeasurePreserving.ae_eq_comp
    (hFread.filter_mono (ae_mono Measure.restrict_le_self))
  have hright := BoundedContinuousFunction.coeFn_toLp 2
    (FrequencyBallH1Measure.ballVolume V R) ℂ
    (CompactSupportFourierOperator.lowFrequencyOperator hK
      (FrequencyBallH1Measure.inclusion V R)
      (spatialRestriction hK F))
  apply Lp.ext
  filter_upwards [hleft, hclassBall, hFreadBall, hright]
    with ξ hleftξ hclassξ hFreadξ hrightξ
  change
    ((ballRestriction (V := V) R (GlobalH1FrequencyMeasure.toFrequencyL2 V F) :
      Lp ℂ 2 (FrequencyBallH1Measure.ballVolume V R)) : _ → ℂ) ξ =
    ((CompactSupportFourierOperator.lowFrequencyLpOperator hK
      (FrequencyBallH1Measure.ballVolume V R)
      (FrequencyBallH1Measure.inclusion V R)
      (spatialRestriction hK F) :
        Lp ℂ 2 (FrequencyBallH1Measure.ballVolume V R)) : _ → ℂ) ξ
  rw [hleftξ]
  change ((GlobalH1FrequencyMeasure.toFrequencyL2 V F : _ ) : V → ℂ) ξ =
    (((BoundedContinuousFunction.toLp 2
      (FrequencyBallH1Measure.ballVolume V R) ℂ)
      (CompactSupportFourierOperator.lowFrequencyOperator hK
        (FrequencyBallH1Measure.inclusion V R)
        (spatialRestriction hK F)) :
          Lp ℂ 2 (FrequencyBallH1Measure.ballVolume V R)) : _ → ℂ) ξ
  rw [hrightξ]
  calc
    ((GlobalH1FrequencyMeasure.toFrequencyL2 V F : V → ℂ) ξ) =
        (F : V → ℂ) ξ := hFreadξ
    _ = (Real.Lp.fourierTransform
        (CompactSupportL2ToL1.compactSupport (𝕜 := ℂ) volume hK
          (spatialRestriction hK F)) : V → ℂ) ξ := hclassξ
    _ = (CompactSupportFourierOperator.lowFrequencyOperator hK
        (FrequencyBallH1Measure.inclusion V R)
        (spatialRestriction hK F)) ξ := by
      rw [CompactSupportFourierOperator.lowFrequencyOperator_apply]
      rfl

/-- The unweighted `L²` mass of an `H¹` Fourier class outside radius `R` is
bounded by `R⁻¹` times its Bessel `H¹` norm. -/
theorem norm_tailRestriction_toFrequencyL2_le_inv {R : ℝ} (hR : 1 ≤ R)
    (F : Lp ℂ 2 (GlobalH1FrequencyMeasure.measure V)) :
    ‖LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
      (Measure.restrict_le_self :
        (volume : Measure V).restrict (closedBall (0 : V) R)ᶜ ≤ volume)
      (GlobalH1FrequencyMeasure.toFrequencyL2 V F)‖ ≤ R⁻¹ * ‖F‖ := by
  let T : Set V := (closedBall (0 : V) R)ᶜ
  let ν := (volume : Measure V).restrict T
  let c : ℝ≥0∞ := ENNReal.ofReal (R⁻¹ ^ 2)
  let w : V → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (1 + ‖ξ‖ ^ 2)
  have hT : MeasurableSet T := measurableSet_closedBall.compl
  have hw : Measurable w := by fun_prop
  have hmeasure : ν ≤ c • GlobalH1FrequencyMeasure.measure V := by
    have hpoint : 1 ≤ᵐ[ν] c • w := by
      filter_upwards [ae_restrict_mem hT] with ξ hξ
      have hnorm : R ≤ ‖ξ‖ := by
        have hnle : ¬ ‖ξ‖ ≤ R := by
          intro h
          exact hξ (by simpa [T, mem_closedBall, dist_zero_right] using h)
        exact (lt_of_not_ge hnle).le
      have hA : R ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
        nlinarith [norm_nonneg ξ]
      have hB : (1 : ℝ) ≤ R⁻¹ ^ 2 * (1 + ‖ξ‖ ^ 2) := by
        have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
        have hRne : R ≠ 0 := ne_of_gt hRpos
        have hcancel : R⁻¹ ^ 2 * R ^ 2 = 1 := by
          field_simp
        calc
          1 = R⁻¹ ^ 2 * R ^ 2 := hcancel.symm
          _ ≤ R⁻¹ ^ 2 * (1 + ‖ξ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hA (sq_nonneg R⁻¹)
      change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (R⁻¹ ^ 2) *
        ENNReal.ofReal (1 + ‖ξ‖ ^ 2)
      rw [← ENNReal.ofReal_mul (sq_nonneg R⁻¹)]
      rw [ENNReal.one_le_ofReal]
      exact hB
    calc
      ν = ν.withDensity 1 := by rw [withDensity_one]
      _ ≤ ν.withDensity (c • w) := withDensity_mono hpoint
      _ = c • ν.withDensity w := withDensity_smul c hw
      _ = c • (GlobalH1FrequencyMeasure.measure V).restrict T := by
        rw [GlobalH1FrequencyMeasure.measure, restrict_withDensity hT]
      _ ≤ c • GlobalH1FrequencyMeasure.measure V :=
        smul_le_smul_left c Measure.restrict_le_self
  have hF :
      (GlobalH1FrequencyMeasure.toFrequencyL2 V F : V → ℂ) =ᵐ[volume] (F : V → ℂ) :=
    LpMeasureRestriction.continuous_coe_ae
      (GlobalH1FrequencyMeasure.volume_le V) F
  have ht :
      (LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
        (Measure.restrict_le_self : ν ≤ volume)
        (GlobalH1FrequencyMeasure.toFrequencyL2 V F) : V → ℂ) =ᵐ[ν]
        (GlobalH1FrequencyMeasure.toFrequencyL2 V F : V → ℂ) :=
    LpMeasureRestriction.continuous_coe_ae
      (Measure.restrict_le_self : ν ≤ volume)
      (GlobalH1FrequencyMeasure.toFrequencyL2 V F)
  have hae :
      (LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
        (Measure.restrict_le_self : ν ≤ volume)
        (GlobalH1FrequencyMeasure.toFrequencyL2 V F) : V → ℂ) =ᵐ[ν] (F : V → ℂ) :=
    ht.trans (hF.filter_mono (ae_mono Measure.restrict_le_self))
  have hroot :
      (c ^ (1 / (2 : ℝ≥0∞)).toReal).toReal = R⁻¹ := by
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sq_nonneg R⁻¹)]
    norm_num
    rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, Real.sqrt_sq (le_trans zero_le_one hR)]
  have hLp := eLpNorm_le_of_measure_le_smul (p := 2)
    hmeasure (f := (F : V → ℂ))
  rw [Lp.norm_def, eLpNorm_congr_ae hae, Lp.norm_def, ← hroot]
  rw [← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono
  · finiteness
  simpa [ν, c, GlobalH1FrequencyMeasure.toFrequencyL2] using hLp

/-- A unit-bounded family of Bessel `H¹` classes whose inverse Fourier
transforms share one bounded measurable spatial support has a totally bounded
unweighted frequency `L²` image. By Plancherel this is the local Rellich
compactness of the corresponding physical values. -/
theorem totallyBounded_toFrequencyL2_of_supportedUnit
    {K : Set V} (hK : MeasurableSet K)
    [IsFiniteMeasure (volume.restrict K)]
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hKR₀ : ∀ x ∈ K, ‖x‖ ≤ R₀) :
    TotallyBounded (GlobalH1FrequencyMeasure.toFrequencyL2 V ''
      {F : Lp ℂ 2 (GlobalH1FrequencyMeasure.measure V) |
        ‖F‖ < 1 ∧ ∀ᵐ x ∂(volume : Measure V), x ∉ K →
          GlobalH1FrequencyMeasure.toSpatialL2 V F x = 0}) := by
  let S : Set (Lp ℂ 2 (GlobalH1FrequencyMeasure.measure V)) :=
    {F | ‖F‖ < 1 ∧ ∀ᵐ x ∂(volume : Measure V), x ∉ K →
      GlobalH1FrequencyMeasure.toSpatialL2 V F x = 0}
  let U : Set (Lp ℂ 2 (volume : Measure V)) :=
    GlobalH1FrequencyMeasure.toFrequencyL2 V '' S
  let B : (n : ℕ) → Type _ := fun n ↦
    Lp ℂ 2 (FrequencyBallH1Measure.ballVolume V ((n : ℝ) + 1))
  let r : (n : ℕ) → Lp ℂ 2 (volume : Measure V) →
      Lp ℂ 2 (FrequencyBallH1Measure.ballVolume V ((n : ℝ) + 1)) :=
    fun n ↦ ballRestriction (V := V) ((n : ℝ) + 1)
  have htail : ∀ ε > 0, ∃ n : ℕ, ∀ f ∈ U,
      ‖LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
        (Measure.restrict_le_self : (volume : Measure V).restrict
          (closedBall (0 : V) (n + 1 : ℝ))ᶜ ≤ volume) f‖ < ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (ε⁻¹)
    refine ⟨n, ?_⟩
    intro f hf
    rcases hf with ⟨F, hF, rfl⟩
    have hR : 1 ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
    have hRpos : 0 < (n + 1 : ℝ) := by positivity
    have hinv : ((n + 1 : ℝ)⁻¹) < ε := by
      have hnR : ε⁻¹ < (n + 1 : ℝ) := hn.trans (by norm_num)
      apply (inv_lt_iff_one_lt_mul₀ hRpos).2
      have hm := mul_lt_mul_of_pos_left hnR hε
      simpa [mul_comm, hε.ne'] using hm
    calc
      _ ≤ (n + 1 : ℝ)⁻¹ * ‖F‖ := norm_tailRestriction_toFrequencyL2_le_inv hR F
      _ < (n + 1 : ℝ)⁻¹ := by
        exact (mul_lt_mul_of_pos_left hF.1 (inv_pos.mpr hRpos)).trans_eq (by ring)
      _ < ε := hinv
  have hrestricted : ∀ n : ℕ, TotallyBounded (r n '' U) := by
    intro n
    let R := ((n : ℝ) + 1)
    let ν := FrequencyBallH1Measure.ballVolume V R
    let j := FrequencyBallH1Measure.inclusion V R
    let low := CompactSupportFourierOperator.lowFrequencyLpOperator hK ν j
    let spatial := spatialRestriction hK
    have hlow : IsCompactOperator low :=
      CompactSupportFourierOperator.isCompactOperator_lowFrequencyLp
        hK ν j (FrequencyBallH1Measure.inclusion_lipschitz V R)
        hR₀ hKR₀
    have hcompact := hlow.isCompact_closure_image_ball 1
    have hbase : TotallyBounded (low '' Metric.ball (0 : Lp ℂ 2 (volume.restrict K)) 1) :=
      hcompact.totallyBounded.subset subset_closure
    have hsub : r n '' U ⊆ low '' Metric.ball (0 : Lp ℂ 2 (volume.restrict K)) 1 := by
      rintro g ⟨f, hf, rfl⟩
      rcases hf with ⟨F, hF, rfl⟩
      change ballRestriction (V := V) R
          (GlobalH1FrequencyMeasure.toFrequencyL2 V F) ∈
        low '' Metric.ball (0 : Lp ℂ 2 (volume.restrict K)) 1
      rw [ballRestriction_supported_eq hK R F hF.2]
      refine ⟨spatial F, ?_, rfl⟩
      have hnorm : ‖spatial F‖ ≤ ‖F‖ := by
        calc
          ‖spatial F‖ ≤ ‖GlobalH1FrequencyMeasure.toSpatialL2 V F‖ :=
            LpMeasureRestriction.norm_linear_le
              (Measure.restrict_le_self : volume.restrict K ≤ volume)
              (GlobalH1FrequencyMeasure.toSpatialL2 V F)
          _ ≤ ‖F‖ := GlobalH1FrequencyMeasure.norm_toSpatialL2_le V F
      have hlt : ‖spatial F‖ < 1 := hnorm.trans_lt hF.1
      simpa [Metric.mem_ball, dist_zero_right] using hlt
    exact hbase.subset hsub
  have hTB : TotallyBounded U := by
    apply TotallyBoundedByRestrictions.of_restrictions B U r
    · intro ε hε
      obtain ⟨n, hn⟩ := htail (ε / 2) (half_pos hε)
      refine ⟨n, ?_⟩
      intro f hf g hg
      rw [dist_eq_norm, dist_eq_norm]
      have hsplit := LpMeasureSplit.norm_le_restriction_add_compl
        (𝕜 := ℂ) (volume : Measure V)
        (measurableSet_closedBall : MeasurableSet (closedBall (0 : V) (n + 1 : ℝ))) (f - g)
      have htailSum :
          ‖LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
              (Measure.restrict_le_self : (volume : Measure V).restrict
                (closedBall (0 : V) (n + 1 : ℝ))ᶜ ≤ volume) f‖ +
            ‖LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
              (Measure.restrict_le_self : (volume : Measure V).restrict
                (closedBall (0 : V) (n + 1 : ℝ))ᶜ ≤ volume) g‖ ≤ ε / 2 + ε / 2 :=
        le_of_lt (add_lt_add (hn f hf) (hn g hg))
      calc
        ‖f - g‖ ≤
            ‖LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
                (Measure.restrict_le_self : (volume : Measure V).restrict
                  (closedBall (0 : V) (n + 1 : ℝ)) ≤ volume) (f - g)‖ +
              ‖LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
                (Measure.restrict_le_self : (volume : Measure V).restrict
                  (closedBall (0 : V) (n + 1 : ℝ))ᶜ ≤ volume) (f - g)‖ := hsplit
        _ = ‖r n f - r n g‖ +
            ‖LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
                (Measure.restrict_le_self : (volume : Measure V).restrict
                  (closedBall (0 : V) (n + 1 : ℝ))ᶜ ≤ volume) (f - g)‖ := by
            rw [← map_sub, norm_ballRestriction, map_sub]
        _ ≤ ‖r n f - r n g‖ +
            (‖LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
                (Measure.restrict_le_self : (volume : Measure V).restrict
                  (closedBall (0 : V) (n + 1 : ℝ))ᶜ ≤ volume) f‖ +
              ‖LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
                (Measure.restrict_le_self : (volume : Measure V).restrict
                  (closedBall (0 : V) (n + 1 : ℝ))ᶜ ≤ volume) g‖) := by
            gcongr
            rw [map_sub]
            exact norm_sub_le _ _
        _ ≤ ‖r n f - r n g‖ + ε := by
            calc
              _ ≤ ‖r n f - r n g‖ + (ε / 2 + ε / 2) :=
                calc
                  _ = (‖LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
                        (Measure.restrict_le_self : (volume : Measure V).restrict
                          (closedBall (0 : V) (n + 1 : ℝ))ᶜ ≤ volume) f‖ +
                      ‖LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
                        (Measure.restrict_le_self : (volume : Measure V).restrict
                          (closedBall (0 : V) (n + 1 : ℝ))ᶜ ≤ volume) g‖) +
                        ‖r n f - r n g‖ := by ring
                  _ ≤ (ε / 2 + ε / 2) + ‖r n f - r n g‖ :=
                    by nlinarith [htailSum]
                  _ = _ := by ring
              _ = _ := by ring
    · exact hrestricted
  simpa [U, S] using hTB

/-- The physical value image of a unit-bounded supported Fourier-side H¹
family is totally bounded in ordinary L². This is the Plancherel transport
of the frequency-side Rellich theorem above. -/
theorem totallyBounded_toSpatialL2_of_supportedUnit
    {K : Set V} (hK : MeasurableSet K)
    [IsFiniteMeasure (volume.restrict K)]
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hKR₀ : ∀ x ∈ K, ‖x‖ ≤ R₀) :
    TotallyBounded (GlobalH1FrequencyMeasure.toSpatialL2 V ''
      {F : Lp ℂ 2 (GlobalH1FrequencyMeasure.measure V) |
        ‖F‖ < 1 ∧ ∀ᵐ x ∂(volume : Measure V), x ∉ K →
          GlobalH1FrequencyMeasure.toSpatialL2 V F x = 0}) := by
  let S : Set (Lp ℂ 2 (GlobalH1FrequencyMeasure.measure V)) :=
    {F | ‖F‖ < 1 ∧ ∀ᵐ x ∂(volume : Measure V), x ∉ K →
      GlobalH1FrequencyMeasure.toSpatialL2 V F x = 0}
  let U : Set (Lp ℂ 2 (volume : Measure V)) :=
    GlobalH1FrequencyMeasure.toFrequencyL2 V '' S
  have hfrequency := totallyBounded_toFrequencyL2_of_supportedUnit
    hK hR₀ hKR₀
  have htransform : Isometry
      (fun f : Lp ℂ 2 (volume : Measure V) ↦
        (Lp.fourierTransformₗᵢ V ℂ).symm f) :=
    (Lp.fourierTransformₗᵢ V ℂ).symm.isometry
  have himage :
      GlobalH1FrequencyMeasure.toSpatialL2 V '' S =
        (fun f : Lp ℂ 2 (volume : Measure V) ↦
          (Lp.fourierTransformₗᵢ V ℂ).symm f) '' U := by
    ext u
    constructor
    · rintro ⟨F, hF, rfl⟩
      refine ⟨GlobalH1FrequencyMeasure.toFrequencyL2 V F, ⟨F, hF, rfl⟩, rfl⟩
    · rintro ⟨f, ⟨F, hF, rfl⟩, rfl⟩
      exact ⟨F, hF, rfl⟩
  rw [himage]
  exact hfrequency.image htransform.uniformContinuous

/-- A norm-bounded family of Bessel H¹ classes with one bounded common
spatial support has a totally bounded physical L² image. Scaling reduces the
family to the unit estimate while preserving support. -/
theorem totallyBounded_toSpatialL2_of_supportedBounded
    {K : Set V} (hK : MeasurableSet K)
    [IsFiniteMeasure (volume.restrict K)]
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hKR₀ : ∀ x ∈ K, ‖x‖ ≤ R₀)
    (s : Set (Lp ℂ 2 (GlobalH1FrequencyMeasure.measure V)))
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ F ∈ s, ‖F‖ ≤ B)
    (hsupport : ∀ F ∈ s, ∀ᵐ x ∂(volume : Measure V), x ∉ K →
      GlobalH1FrequencyMeasure.toSpatialL2 V F x = 0) :
    TotallyBounded (GlobalH1FrequencyMeasure.toSpatialL2 V '' s) := by
  let C := B + 1
  have hC : 0 < C := by dsimp [C]; linarith
  let normalized : Set (Lp ℂ 2 (GlobalH1FrequencyMeasure.measure V)) :=
    {G | ∃ F ∈ s, G = C⁻¹ • F}
  let unit : Set (Lp ℂ 2 (GlobalH1FrequencyMeasure.measure V)) :=
    {G | ‖G‖ < 1 ∧ ∀ᵐ x ∂(volume : Measure V), x ∉ K →
      GlobalH1FrequencyMeasure.toSpatialL2 V G x = 0}
  have hnormalized : normalized ⊆ unit := by
    rintro G ⟨F, hF, rfl⟩
    constructor
    · have hscaled : C⁻¹ * ‖F‖ < 1 := by
        calc
          C⁻¹ * ‖F‖ ≤ C⁻¹ * B := mul_le_mul_of_nonneg_left
            (hbound F hF) (inv_nonneg.mpr hC.le)
          _ < C⁻¹ * C := mul_lt_mul_of_pos_left (by dsimp [C]; linarith) (inv_pos.mpr hC)
          _ = 1 := inv_mul_cancel₀ hC.ne'
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hC.le)]
      exact hscaled
    · have hlinear : GlobalH1FrequencyMeasure.toSpatialL2 V (C⁻¹ • F) =
          C⁻¹ • GlobalH1FrequencyMeasure.toSpatialL2 V F :=
        ContinuousLinearMap.map_smul_of_tower
          (GlobalH1FrequencyMeasure.toSpatialL2 V) C⁻¹ F
      have hread :
          (GlobalH1FrequencyMeasure.toSpatialL2 V (C⁻¹ • F) : V → ℂ) =ᵐ[volume]
            fun x ↦ C⁻¹ • (GlobalH1FrequencyMeasure.toSpatialL2 V F : V → ℂ) x := by
        calc
          _ =ᵐ[volume] (C⁻¹ • GlobalH1FrequencyMeasure.toSpatialL2 V F :
              Lp ℂ 2 (volume : Measure V)) := Lp.ext_iff.mp hlinear
          _ =ᵐ[volume] _ := Lp.coeFn_smul C⁻¹
            (GlobalH1FrequencyMeasure.toSpatialL2 V F)
      filter_upwards [hread, hsupport F hF] with x hx hs hxK
      rw [hx]
      simp [hs hxK]
  have hunit := totallyBounded_toSpatialL2_of_supportedUnit
    hK hR₀ hKR₀
  have hnormalizedTB : TotallyBounded
      (GlobalH1FrequencyMeasure.toSpatialL2 V '' normalized) :=
    hunit.subset (by
      rintro u ⟨G, hG, rfl⟩
      exact ⟨G, hnormalized hG, rfl⟩)
  let dilate : Lp ℂ 2 (volume : Measure V) → Lp ℂ 2 (volume : Measure V) :=
    fun f ↦ C • f
  have hDilate : LipschitzWith (Real.toNNReal C) dilate := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : C • f - C • g = C • (f - g) := (smul_sub C f g).symm
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC.le,
      Real.coe_toNNReal C hC.le]
  have hscale (F : Lp ℂ 2 (GlobalH1FrequencyMeasure.measure V)) :
      dilate (GlobalH1FrequencyMeasure.toSpatialL2 V (C⁻¹ • F)) =
        GlobalH1FrequencyMeasure.toSpatialL2 V F := by
    change C • GlobalH1FrequencyMeasure.toSpatialL2 V (C⁻¹ • F) =
      GlobalH1FrequencyMeasure.toSpatialL2 V F
    have hlinear : GlobalH1FrequencyMeasure.toSpatialL2 V (C⁻¹ • F) =
        C⁻¹ • GlobalH1FrequencyMeasure.toSpatialL2 V F :=
      ContinuousLinearMap.map_smul_of_tower
        (GlobalH1FrequencyMeasure.toSpatialL2 V) C⁻¹ F
    rw [hlinear, smul_smul, mul_inv_cancel₀ hC.ne', one_smul]
  have himage : GlobalH1FrequencyMeasure.toSpatialL2 V '' s =
      dilate '' (GlobalH1FrequencyMeasure.toSpatialL2 V '' normalized) := by
    ext f
    constructor
    · rintro ⟨F, hF, rfl⟩
      refine ⟨GlobalH1FrequencyMeasure.toSpatialL2 V (C⁻¹ • F),
        ⟨C⁻¹ • F, ⟨F, hF, rfl⟩, rfl⟩, ?_⟩
      exact hscale F
    · rintro ⟨g, ⟨G, ⟨F, hF, rfl⟩, rfl⟩, rfl⟩
      refine ⟨F, hF, ?_⟩
      exact (hscale F).symm
  rw [himage]
  exact hnormalizedTB.image hDilate.uniformContinuous

end SteklovLean.Costa.ArticleLocalRellich

section AxiomCheck


end AxiomCheck
