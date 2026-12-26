module

public import SteklovLean.CompactWeakSchwartz
public import SteklovLean.GlobalH1FrequencyMeasure

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

@[expose] public section

/-!
# Sobolev multipliers as Bessel H¹ measure classes

Mathlib presents `MemSobolev 1 2` by requiring the Fourier transform multiplied by
`(1 + ‖ξ‖²)^(1/2)` to lie in ordinary `L²`.  The local Rellich argument uses the equivalent
realization as `L²` for the measure with density `1 + ‖ξ‖²`.  This file constructs that exact
isometry, so the Sobolev multiplier carries no loss in the weighted frequency norm.
-/

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter
open scoped ENNReal SchwartzMap Topology

namespace SteklovLean.Costa.ArticleBesselH1MeasureSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The square-root Bessel weight of order one. -/
def weight (ξ : E) : ℝ := Real.sqrt (1 + ‖ξ‖ ^ 2)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weight_sq (ξ : E) : weight ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := by
  simp [weight, Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2)]

/-- The weighted frequency seminorm is ordinary `L²` after multiplying by the square-root
Bessel weight. -/
theorem eLpNorm_measure_eq_weighted (F : E → ℂ)
    (hF : AEStronglyMeasurable F (volume : Measure E)) :
    eLpNorm F 2 (GlobalH1FrequencyMeasure.measure E) =
      eLpNorm (fun ξ ↦ weight ξ • F ξ) 2 (volume : Measure E) := by
  have hm : AEStronglyMeasurable F (GlobalH1FrequencyMeasure.measure E) :=
    hF.mono_ac (withDensity_absolutelyContinuous _ _)
  have hwgt : AEStronglyMeasurable (fun ξ => weight ξ • F ξ) volume :=
    (show Continuous (weight : E → ℝ) by unfold weight; fun_prop).aestronglyMeasurable.smul hF
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hwgt]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  change (∫⁻ ξ, ‖F ξ‖ₑ ^ (2 : ℝ) ∂(volume : Measure E).withDensity
      (fun ξ : E ↦ ENNReal.ofReal (1 + ‖ξ‖ ^ 2))) = _
  rw [lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop)
    (hF.enorm.pow_const _)]
  apply lintegral_congr_ae
  filter_upwards with ξ
  have hw : 0 ≤ weight ξ := Real.sqrt_nonneg _
  change ENNReal.ofReal (1 + ‖ξ‖ ^ 2) * ‖F ξ‖ₑ ^ (2 : ℝ) =
    ‖weight ξ • F ξ‖ₑ ^ (2 : ℝ)
  rw [← weight_sq ξ, enorm_smul, ENNReal.rpow_two, ENNReal.rpow_two,
    ENNReal.ofReal_pow hw]
  have he : ‖weight ξ‖ₑ = ENNReal.ofReal (weight ξ) := by
    rw [← ofReal_norm]
    simp only [Real.norm_eq_abs, abs_of_nonneg hw]
  rw [he]
  ring

/-- Ordinary `L²` after square-root multiplication is the same integrability statement as
membership for the Bessel H¹ measure. -/
theorem memLp_measure_of_memLp_weighted {F : E → ℂ}
    (hF : AEStronglyMeasurable F (volume : Measure E))
    (hweighted : MemLp (fun ξ ↦ weight ξ • F ξ) 2 (volume : Measure E)) :
    MemLp F 2 (GlobalH1FrequencyMeasure.measure E) := by
  change MemLp F 2 ((volume : Measure E).withDensity
    (fun ξ : E ↦ ENNReal.ofReal (1 + ‖ξ‖ ^ 2)))
  apply (memLp_two_iff_integrable_sq_norm
    (hF.mono_ac (withDensity_absolutelyContinuous _ _))).2
  rw [integrable_withDensity_iff (by fun_prop) (by simp)]
  have hi := (memLp_two_iff_integrable_sq_norm hweighted.aestronglyMeasurable).1 hweighted
  apply hi.congr
  filter_upwards with ξ
  have hw : 0 ≤ weight ξ := Real.sqrt_nonneg _
  have hbase : 0 ≤ (1 + ‖ξ‖ ^ 2 : ℝ) := by positivity
  rw [ENNReal.toReal_ofReal hbase, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hw, ← weight_sq ξ]
  ring

/-- Division by the square-root Bessel weight turns ordinary `L²` into the weighted H¹
frequency space. -/
def inverseWeightFunction (u : Lp ℂ 2 (volume : Measure E)) : E → ℂ :=
  fun ξ ↦ (weight ξ)⁻¹ • u ξ

theorem inverseWeightFunction_weighted_ae (u : Lp ℂ 2 (volume : Measure E)) :
    (fun ξ ↦ weight ξ • inverseWeightFunction u ξ) =ᵐ[volume] (u : E → ℂ) := by
  filter_upwards with ξ
  simp only [inverseWeightFunction, smul_smul]
  have hw : weight ξ ≠ 0 := by
    simp only [weight, ne_eq]
    positivity
  rw [mul_inv_cancel₀ hw, one_smul]

theorem inverseWeightFunction_memLp (u : Lp ℂ 2 (volume : Measure E)) :
    MemLp (inverseWeightFunction u) 2 (GlobalH1FrequencyMeasure.measure E) := by
  have hwinv : AEStronglyMeasurable (fun ξ : E ↦ (weight ξ)⁻¹) volume := by
    apply Continuous.aestronglyMeasurable
    apply Continuous.inv₀
    · change Continuous (fun ξ : E ↦ Real.sqrt (1 + ‖ξ‖ ^ 2))
      fun_prop
    · intro ξ
      have : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
      exact ne_of_gt (Real.sqrt_pos.2 this)
  apply memLp_measure_of_memLp_weighted
  · exact hwinv.smul (Lp.aestronglyMeasurable u)
  · exact (Lp.memLp u).ae_eq (inverseWeightFunction_weighted_ae u).symm

theorem norm_inverseWeightFunction_toLp (u : Lp ℂ 2 (volume : Measure E)) :
    ‖(inverseWeightFunction_memLp u).toLp (inverseWeightFunction u)‖ = ‖u‖ := by
  have hwinv : AEStronglyMeasurable (fun ξ : E ↦ (weight ξ)⁻¹) volume := by
    apply Continuous.aestronglyMeasurable
    apply Continuous.inv₀
    · change Continuous (fun ξ : E ↦ Real.sqrt (1 + ‖ξ‖ ^ 2))
      fun_prop
    · intro ξ
      have : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
      exact ne_of_gt (Real.sqrt_pos.2 this)
  rw [Lp.norm_toLp, Lp.norm_def,
    eLpNorm_measure_eq_weighted (F := inverseWeightFunction u)
      (hwinv.smul (Lp.aestronglyMeasurable u))]
  rw [eLpNorm_congr_ae (inverseWeightFunction_weighted_ae u)]

/-- The canonical linear isometry from the multiplier realization of H¹ to its weighted-measure
realization. -/
def fromMultiplier :
    Lp ℂ 2 (volume : Measure E) →ₗᵢ[ℂ]
      Lp ℂ 2 (GlobalH1FrequencyMeasure.measure E) := by
  let T : Lp ℂ 2 (volume : Measure E) →ₗ[ℂ]
      Lp ℂ 2 (GlobalH1FrequencyMeasure.measure E) :=
    { toFun := fun u ↦ (inverseWeightFunction_memLp u).toLp (inverseWeightFunction u)
      map_add' := by
        intro u v
        apply Lp.ext
        have hleft := (inverseWeightFunction_memLp (u + v)).coeFn_toLp
        have hu := (inverseWeightFunction_memLp u).coeFn_toLp
        have hv := (inverseWeightFunction_memLp v).coeFn_toLp
        have huv := (withDensity_absolutelyContinuous (volume : Measure E)
          (fun ξ : E ↦ ENNReal.ofReal (1 + ‖ξ‖ ^ 2))).ae_eq (Lp.coeFn_add u v)
        have hout := Lp.coeFn_add
          ((inverseWeightFunction_memLp u).toLp (inverseWeightFunction u))
          ((inverseWeightFunction_memLp v).toLp (inverseWeightFunction v))
        filter_upwards [hleft, hu, hv, huv, hout] with ξ hl hui hvi huvi ho
        rw [hl, ho]
        change inverseWeightFunction (u + v) ξ =
          ((inverseWeightFunction_memLp u).toLp (inverseWeightFunction u) : E → ℂ) ξ +
          ((inverseWeightFunction_memLp v).toLp (inverseWeightFunction v) : E → ℂ) ξ
        rw [hui, hvi]
        simp only [inverseWeightFunction, Pi.add_apply] at huvi ⊢
        rw [huvi, smul_add]
      map_smul' := by
        intro c u
        apply Lp.ext
        have hleft := (inverseWeightFunction_memLp (c • u)).coeFn_toLp
        have hu := (inverseWeightFunction_memLp u).coeFn_toLp
        have hcu := (withDensity_absolutelyContinuous (volume : Measure E)
          (fun ξ : E ↦ ENNReal.ofReal (1 + ‖ξ‖ ^ 2))).ae_eq (Lp.coeFn_smul c u)
        have hout := Lp.coeFn_smul c
          ((inverseWeightFunction_memLp u).toLp (inverseWeightFunction u))
        filter_upwards [hleft, hu, hcu, hout] with ξ hl hui hcui ho
        simp only [RingHom.id_apply]
        rw [hl, ho]
        change inverseWeightFunction (c • u) ξ =
          c • ((inverseWeightFunction_memLp u).toLp (inverseWeightFunction u) : E → ℂ) ξ
        rw [hui]
        simp only [inverseWeightFunction, Pi.smul_apply] at hcui ⊢
        rw [hcui, smul_comm] }
  exact ⟨T, norm_inverseWeightFunction_toLp⟩

/-- The isometry has the expected representative in the weighted measure. -/
theorem fromMultiplier_coe_ae (u : Lp ℂ 2 (volume : Measure E)) :
    (fromMultiplier u : E → ℂ) =ᵐ[GlobalH1FrequencyMeasure.measure E]
      inverseWeightFunction u :=
  (inverseWeightFunction_memLp u).coeFn_toLp


/-- Mathlib's `MemSobolev 1 2` witness is exactly an ordinary L² representative of the
square-root weighted Fourier transform. -/
theorem memSobolev_one_multiplier_iff {f : 𝓢'(E, ℂ)} :
    MemSobolev 1 2 f ↔ ∃ u : Lp ℂ 2 (volume : Measure E),
      smulLeftCLM ℂ (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ)) (𝓕 f) = u :=
  memSobolev_iff_exists_smulLeftCLM_fourier

/-- A physical L² representative with Bessel H¹ regularity determines a weighted-frequency L²
class whose inverse Plancherel transform is that same physical representative. -/
theorem exists_frequencyClass_of_memSobolev_one
    (f : Lp ℂ 2 (volume : Measure E))
    (hf : MemSobolev 1 2 (f : 𝓢'(E, ℂ))) :
    ∃ F : Lp ℂ 2 (GlobalH1FrequencyMeasure.measure E),
      GlobalH1FrequencyMeasure.toSpatialL2 E F = f := by
  obtain ⟨u, hu⟩ := memSobolev_one_multiplier_iff.mp hf
  let w : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)
  let wInv : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)
  have hwInvEq (ξ : E) : wInv ξ = ((weight ξ)⁻¹ : ℂ) := by
    dsimp [wInv, weight]
    have hpow : (1 + ‖ξ‖ ^ 2) ^ (-(1 : ℝ) / 2) =
        ((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2))⁻¹ := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
        Real.rpow_neg (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2) ((1 : ℝ) / 2)]
    rw [hpow, ← Real.sqrt_eq_rpow, Complex.ofReal_inv]
  have hbaseCont : Continuous (fun ξ : E ↦ 1 + ‖ξ‖ ^ 2) := by fun_prop
  have hbaseNe : ∀ ξ : E, (1 + ‖ξ‖ ^ 2 : ℝ) ≠ 0 := by
    intro ξ
    positivity
  have hwInvCont : Continuous wInv := by
    change Continuous (Complex.ofReal ∘ fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-(1 : ℝ) / 2))
    exact Complex.ofRealCLM.continuous.comp
      (hbaseCont.rpow_const fun ξ ↦ Or.inl (hbaseNe ξ))
  have hwInvGrowth : wInv.HasTemperateGrowth := by
    dsimp [wInv]
    fun_prop
  have hwInvBound : MemLp wInv ⊤ (volume : Measure E) := by
    have hweight (ξ : E) : 1 ≤ weight ξ := by
      apply Real.one_le_sqrt.2
      nlinarith [sq_nonneg ‖ξ‖]
    have hnorm (ξ : E) : ‖(weight ξ : ℂ)‖ = weight ξ := by
      calc
        ‖(weight ξ : ℂ)‖ = |weight ξ| := RCLike.norm_ofReal _
        _ = weight ξ := abs_of_nonneg (Real.sqrt_nonneg _)
    apply memLp_top_of_bound hwInvCont.aestronglyMeasurable 1
    filter_upwards with ξ
    rw [hwInvEq, norm_inv]
    rw [hnorm]
    exact inv_le_one_of_one_le₀ (hweight ξ)
  let v : Lp ℂ 2 (volume : Measure E) := (hwInvBound.toLp wInv) • u
  have hvDist : (v : 𝓢'(E, ℂ)) = smulLeftCLM ℂ wInv (u : 𝓢'(E, ℂ)) := by
    simpa only [v] using Lp.toTemperedDistribution_smul_eq
      (p := ⊤) (q := 2) (r := 2) hwInvGrowth hwInvBound u
  have hmultLeft := congrArg (smulLeftCLM ℂ wInv) hu
  have hmulOne : w * wInv = fun _ ↦ (1 : ℂ) := by
    funext ξ
    dsimp [w, wInv]
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : 0 < 1 + ‖ξ‖ ^ 2)]
    norm_num
  rw [smulLeftCLM_smulLeftCLM_apply (by fun_prop) hwInvGrowth] at hmultLeft
  change smulLeftCLM ℂ (w * wInv) (𝓕 (f : 𝓢'(E, ℂ))) = _ at hmultLeft
  rw [hmulOne] at hmultLeft
  rw [smulLeftCLM_const] at hmultLeft
  have hmultLeft' : 𝓕 (f : 𝓢'(E, ℂ)) = smulLeftCLM ℂ wInv (u : 𝓢'(E, ℂ)) := by
    simpa only [one_smul] using hmultLeft
  have hfourier : 𝓕 (f : 𝓢'(E, ℂ)) = (v : 𝓢'(E, ℂ)) :=
    hmultLeft'.trans hvDist.symm
  have hker := LinearMap.ker_eq_bot'.mp
    (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure E)) (p := 2))
  have hinjective : Function.Injective
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) (2 : ℝ≥0∞)) := by
    intro a b hab
    apply sub_eq_zero.mp
    apply hker
    calc
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) (2 : ℝ≥0∞)) (a - b) =
          (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) (2 : ℝ≥0∞)) a -
            (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) (2 : ℝ≥0∞)) b := map_sub _ _ _
      _ = 0 := by rw [hab, sub_self]
  have hLpFourier : Lp.fourierTransformₗᵢ E ℂ f = v := by
    apply hinjective
    calc
      (Lp.fourierTransformₗᵢ E ℂ f : 𝓢'(E, ℂ)) = 𝓕 (f : 𝓢'(E, ℂ)) :=
        (Lp.fourier_toTemperedDistribution_eq f).symm
      _ = (v : 𝓢'(E, ℂ)) := hfourier
  let F := fromMultiplier u
  have hFco :
      (GlobalH1FrequencyMeasure.toFrequencyL2 E F : E → ℂ) =ᵐ[volume]
        inverseWeightFunction u := by
    have hrestrict := LpMeasureRestriction.continuous_coe_ae (𝕜 := ℂ)
      (E := ℂ) (p := 2) (μ := GlobalH1FrequencyMeasure.measure E)
      (ν := (volume : Measure E)) (GlobalH1FrequencyMeasure.volume_le E) F
    have hrestrict' :
        (GlobalH1FrequencyMeasure.toFrequencyL2 E F : E → ℂ) =ᵐ[volume]
          (F : E → ℂ) := by
      simpa only [GlobalH1FrequencyMeasure.toFrequencyL2] using hrestrict
    have hF := (fromMultiplier_coe_ae u).filter_mono
      (ae_mono (GlobalH1FrequencyMeasure.volume_le E))
    filter_upwards [hrestrict', hF] with ξ hξ hFξ
    rw [hξ, hFξ]
  have hvco : (v : E → ℂ) =ᵐ[volume] inverseWeightFunction u := by
    have hprod := Lp.coeFn_lpSMul (r := 2) (hwInvBound.toLp wInv) u
    have hinv := hwInvBound.coeFn_toLp
    filter_upwards [hprod, hinv] with ξ hp hi
    rw [hp]
    change ((hwInvBound.toLp wInv : E → ℂ) ξ) • (u : E → ℂ) ξ = _
    rw [hi, hwInvEq]
    simp [inverseWeightFunction]
  have hfrequency : GlobalH1FrequencyMeasure.toFrequencyL2 E F =
      Lp.fourierTransformₗᵢ E ℂ f := by
    apply Lp.ext
    have hLpFourierAE : (Lp.fourierTransformₗᵢ E ℂ f : E → ℂ) =ᵐ[volume]
        (v : E → ℂ) := by rw [hLpFourier]
    exact hFco.trans hvco.symm |>.trans hLpFourierAE.symm
  refine ⟨F, ?_⟩
  change (Lp.fourierTransformₗᵢ E ℂ).symm
      (GlobalH1FrequencyMeasure.toFrequencyL2 E F) = f
  rw [hfrequency]
  exact (Lp.fourierTransformₗᵢ E ℂ).symm_apply_apply f

/-- The inverse Fourier map from weighted frequency classes to physical `L²` is injective.
The density defining the weighted measure is absolutely continuous with respect to volume, so
ordinary-frequency equality identifies the weighted-measure classes as well. -/
theorem toSpatialL2_injective :
    Function.Injective (GlobalH1FrequencyMeasure.toSpatialL2 E) := by
  intro F G hFG
  apply Lp.ext
  have hfrequency : GlobalH1FrequencyMeasure.toFrequencyL2 E F =
      GlobalH1FrequencyMeasure.toFrequencyL2 E G := by
    change (Lp.fourierTransformₗᵢ E ℂ).symm
        (GlobalH1FrequencyMeasure.toFrequencyL2 E F) =
      (Lp.fourierTransformₗᵢ E ℂ).symm
        (GlobalH1FrequencyMeasure.toFrequencyL2 E G) at hFG
    exact (Lp.fourierTransformₗᵢ E ℂ).symm.injective hFG
  have hfrequencyAE :
      (GlobalH1FrequencyMeasure.toFrequencyL2 E F : E → ℂ) =ᵐ[volume]
        (GlobalH1FrequencyMeasure.toFrequencyL2 E G : E → ℂ) :=
    Lp.ext_iff.mp hfrequency
  have hF := LpMeasureRestriction.continuous_coe_ae (𝕜 := ℂ)
    (GlobalH1FrequencyMeasure.volume_le E) F
  have hG := LpMeasureRestriction.continuous_coe_ae (𝕜 := ℂ)
    (GlobalH1FrequencyMeasure.volume_le E) G
  have hvolume : (F : E → ℂ) =ᵐ[volume] (G : E → ℂ) :=
    hF.symm.trans (hfrequencyAE.trans hG)
  have hdensity :
      (GlobalH1FrequencyMeasure.measure E).AbsolutelyContinuous volume := by
    exact withDensity_absolutelyContinuous volume _
  simpa only [GlobalH1FrequencyMeasure.measure] using hdensity.ae_eq hvolume

/-- The canonical complexification of a real `L²` class. -/
def realToComplexLp (f : Lp ℝ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E) :=
  (@RCLike.ofRealCLM ℂ _).compLpL 2 (volume : Measure E) f

/-- The canonical complexification agrees with the real `MemLp` witness used by the
article's weak-distribution interface. -/
theorem realToComplexLp_eq_toLp (f : Lp ℝ 2 (volume : Measure E))
    (hf : MemLp (f : E → ℝ) 2 (volume : Measure E)) :
    realToComplexLp f = hf.ofReal.toLp (fun x ↦ (f x : ℂ)) := by
  apply Lp.ext
  dsimp [realToComplexLp]
  have hcomp := ContinuousLinearMap.coeFn_compLpL (@RCLike.ofRealCLM ℂ _) f
  have hto :
      (hf.ofReal.toLp (fun x : E ↦ (f x : ℂ)) : E → ℂ) =ᵐ[volume]
        fun x ↦ (f x : ℂ) := hf.ofReal.coeFn_toLp
  filter_upwards [hcomp, hto] with x hcomp hto
  rw [hcomp, hto]
  rfl

/-- In `𝓢'`, canonical `L²` complexification is exactly the complex distribution of the
real weak representative. -/
theorem realToComplexLp_toTemperedDistribution_eq_complexDistribution
    (f : Lp ℝ 2 (volume : Measure E)) (hf : MemLp (f : E → ℝ) 2 (volume : Measure E)) :
    (realToComplexLp f : 𝓢'(E, ℂ)) = CompactWeakSchwartz.complexDistribution hf := by
  rw [realToComplexLp_eq_toLp f hf]
  rfl

/-- A real physical `L²` representative whose complex weak distribution is in Bessel `H¹`
determines the matching weighted-frequency class. -/
theorem exists_frequencyClass_of_real_memSobolev_one
    (f : Lp ℝ 2 (volume : Measure E))
    (hf : MemLp (f : E → ℝ) 2 (volume : Measure E))
    (hSob : MemSobolev 1 2 (CompactWeakSchwartz.complexDistribution hf)) :
    ∃ F : Lp ℂ 2 (GlobalH1FrequencyMeasure.measure E),
      GlobalH1FrequencyMeasure.toSpatialL2 E F = realToComplexLp f := by
  apply exists_frequencyClass_of_memSobolev_one (realToComplexLp f)
  rw [realToComplexLp_toTemperedDistribution_eq_complexDistribution f hf]
  exact hSob

/-- A pointwise family of physical representatives in Bessel H¹ over a Banach source has a
continuous linear lift into the weighted frequency space. The closed graph argument uses
uniqueness of the inverse Fourier representative; it does not assume an H¹ bound. -/
theorem exists_continuous_frequencyLift
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (A : X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (hA : ∀ x : X, MemSobolev 1 2
      (CompactWeakSchwartz.complexDistribution (Lp.memLp (A x)))) :
    ∃ T : X →L[ℝ] Lp ℂ 2 (GlobalH1FrequencyMeasure.measure E),
      ∀ x : X, GlobalH1FrequencyMeasure.toSpatialL2 E (T x) =
        realToComplexLp (A x) := by
  let B : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    (@RCLike.ofRealCLM ℂ _).compLpL 2 (volume : Measure E)
  have hB (f : Lp ℝ 2 (volume : Measure E)) : B f = realToComplexLp f := rfl
  have hclass (x : X) : ∃ F : Lp ℂ 2 (GlobalH1FrequencyMeasure.measure E),
      GlobalH1FrequencyMeasure.toSpatialL2 E F = B (A x) := by
    simpa only [hB] using exists_frequencyClass_of_real_memSobolev_one
      (A x) (Lp.memLp (A x)) (hA x)
  let lift : X →ₗ[ℝ] Lp ℂ 2 (GlobalH1FrequencyMeasure.measure E) :=
    { toFun := fun x ↦ Classical.choose (hclass x)
      map_add' := by
        intro x y
        apply toSpatialL2_injective (E := E)
        calc
          GlobalH1FrequencyMeasure.toSpatialL2 E (Classical.choose (hclass (x + y))) =
              B (A (x + y)) := Classical.choose_spec (hclass (x + y))
          _ = B (A x) + B (A y) := by rw [map_add A, B.map_add]
          _ = GlobalH1FrequencyMeasure.toSpatialL2 E (Classical.choose (hclass x)) +
              GlobalH1FrequencyMeasure.toSpatialL2 E (Classical.choose (hclass y)) := by
                rw [Classical.choose_spec (hclass x), Classical.choose_spec (hclass y)]
          _ = GlobalH1FrequencyMeasure.toSpatialL2 E
              (Classical.choose (hclass x) + Classical.choose (hclass y)) := by
                rw [map_add (GlobalH1FrequencyMeasure.toSpatialL2 E)]
      map_smul' := by
        intro c x
        apply toSpatialL2_injective (E := E)
        calc
          GlobalH1FrequencyMeasure.toSpatialL2 E (Classical.choose (hclass (c • x))) =
              B (A (c • x)) := Classical.choose_spec (hclass (c • x))
          _ = c • B (A x) := by rw [map_smul A, B.map_smul]
          _ = c • GlobalH1FrequencyMeasure.toSpatialL2 E (Classical.choose (hclass x)) := by
                rw [Classical.choose_spec (hclass x)]
          _ = GlobalH1FrequencyMeasure.toSpatialL2 E
              (c • Classical.choose (hclass x)) := by
                exact (ContinuousLinearMap.map_smul_of_tower
                  (GlobalH1FrequencyMeasure.toSpatialL2 E) c
                  (Classical.choose (hclass x))).symm }
  have hlift (x : X) : GlobalH1FrequencyMeasure.toSpatialL2 E (lift x) = B (A x) :=
    Classical.choose_spec (hclass x)
  let closedGraphProof := fun (u : ℕ → X) (x : X)
      (y : Lp ℂ 2 (GlobalH1FrequencyMeasure.measure E))
      (hux : Tendsto u atTop (𝓝 x))
      (hTy : Tendsto (lift ∘ u) atTop (𝓝 y)) => by
    have hleft : Tendsto (fun n ↦ GlobalH1FrequencyMeasure.toSpatialL2 E (lift (u n)))
        atTop (𝓝 (GlobalH1FrequencyMeasure.toSpatialL2 E y)) :=
      (GlobalH1FrequencyMeasure.toSpatialL2 E).continuous.tendsto y |>.comp hTy
    have hright : Tendsto (fun n ↦ B (A (u n))) atTop (𝓝 (B (A x))) :=
      (B.comp A).continuous.tendsto x |>.comp hux
    have heq : Tendsto (fun n ↦ GlobalH1FrequencyMeasure.toSpatialL2 E (lift (u n)))
        atTop (𝓝 (B (A x))) :=
      hright.congr' (Eventually.of_forall fun n ↦ (hlift (u n)).symm)
    have hlimit := tendsto_nhds_unique hleft heq
    have hcompare : GlobalH1FrequencyMeasure.toSpatialL2 E y =
        GlobalH1FrequencyMeasure.toSpatialL2 E (lift x) :=
      hlimit.trans (hlift x).symm
    exact toSpatialL2_injective (E := E) hcompare
  let hclosed : ∀ (u : ℕ → X) (x : X)
      (y : Lp ℂ 2 (GlobalH1FrequencyMeasure.measure E)),
      Tendsto u atTop (𝓝 x) → Tendsto (lift ∘ u) atTop (𝓝 y) → y = lift x :=
    closedGraphProof
  refine ⟨ContinuousLinearMap.ofSeqClosedGraph hclosed, ?_⟩
  intro x
  exact hlift x

end SteklovLean.Costa.ArticleBesselH1MeasureSobolev

section AxiomCheck


end AxiomCheck
