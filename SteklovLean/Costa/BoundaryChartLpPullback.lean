module

public import SteklovLean.Costa.BoundaryChartJacobianBounds

@[expose] public section

/-! The positive Jacobian lower bound transports scalar L² data into an
actual Costa boundary half-box. -/

noncomputable section
namespace SteklovLean.Costa

open MeasureTheory
open scoped NNReal


/-- A positive lower density also makes the coordinate pullback map
quasi-measure-preserving. This supplies the strong measurability transport
for arbitrary L² classes. -/
theorem quasiMeasurePreserving_of_weighted_lintegral
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    (Ω : Set X) (U : Set Y) (J : X → ENNReal) (τ : X → Y)
    (hΩ : MeasurableSet Ω)
    (c : ℝ) (hc : 0 < c)
    (hJ : ∀ x ∈ Ω, ENNReal.ofReal c ≤ J x)
    (hchange : ∀ (G : Y → ENNReal),
      AEMeasurable G (ν.restrict U) →
      ∫⁻ y in U, G y ∂ν = ∫⁻ x in Ω, J x * G (τ x) ∂μ)
    (hτ : Measurable τ) :
    Measure.QuasiMeasurePreserving τ (μ.restrict Ω) (ν.restrict U) := by
  refine ⟨hτ, ?_⟩
  intro S hSnull
  let T := toMeasurable (ν.restrict U) S
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hTnull : (ν.restrict U) T = 0 := by
    rw [measure_toMeasurable]
    exact hSnull
  have hST : S ⊆ T := subset_toMeasurable _ _
  let G : Y → ENNReal := T.indicator (fun _ => 1)
  have hG : AEMeasurable G (ν.restrict U) :=
    (measurable_const.indicator hT).aemeasurable
  have hformula := hchange G hG
  have hleft : ∫⁻ y in U, G y ∂ν = (ν.restrict U) T := by
    exact lintegral_indicator_one hT
  have hsourceZero : ∫⁻ x in Ω, J x * G (τ x) ∂μ = 0 := by
    calc
      _ = ∫⁻ y in U, G y ∂ν := hformula.symm
      _ = 0 := hleft.trans hTnull
  have hmono :
      ∫⁻ x in Ω, ENNReal.ofReal c * G (τ x) ∂μ ≤
        ∫⁻ x in Ω, J x * G (τ x) ∂μ := by
    apply setLIntegral_mono' hΩ
    intro x hx
    by_cases hxT : τ x ∈ T
    · simp [G, hxT]
      exact hJ x hx
    · simp [G, hxT]
  have hmapIntegral :
      ∫⁻ x in Ω, ENNReal.ofReal c * G (τ x) ∂μ =
        ENNReal.ofReal c * (μ.restrict Ω).map τ T := by
    calc
      _ = ∫⁻ x, T.indicator (fun _ => ENNReal.ofReal c) (τ x)
          ∂(μ.restrict Ω) := by
        apply lintegral_congr
        intro x
        by_cases hx : τ x ∈ T <;> simp [G, hx]
      _ = ENNReal.ofReal c * (μ.restrict Ω).map τ T := by
        rw [lintegral_indicator_const_comp hτ hT,
          ← Measure.map_apply_of_aemeasurable hτ.aemeasurable hT]
  have hcENN0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hmapTZero : (μ.restrict Ω).map τ T = 0 := by
    have hmul : ENNReal.ofReal c * (μ.restrict Ω).map τ T = 0 := by
      apply le_antisymm
      · calc
          _ = ∫⁻ x in Ω, ENNReal.ofReal c * G (τ x) ∂μ := hmapIntegral.symm
          _ ≤ ∫⁻ x in Ω, J x * G (τ x) ∂μ := hmono
          _ = 0 := hsourceZero
      · exact bot_le
    rcases mul_eq_zero.mp hmul with hc0 | hSmap
    · exact (hcENN0 hc0).elim
    · exact hSmap
  apply le_antisymm
  · exact (measure_mono hST).trans (le_of_eq hmapTZero)
  · exact bot_le

/-- The same weighted identity gives a quantitative comparison between the
pushforward source measure and the target measure. -/
theorem map_le_smul_of_weighted_lintegral
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    (Ω : Set X) (U : Set Y) (J : X → ENNReal) (τ : X → Y)
    (hΩ : MeasurableSet Ω)
    (c : ℝ) (hc : 0 < c)
    (hJ : ∀ x ∈ Ω, ENNReal.ofReal c ≤ J x)
    (hchange : ∀ (G : Y → ENNReal),
      AEMeasurable G (ν.restrict U) →
      ∫⁻ y in U, G y ∂ν = ∫⁻ x in Ω, J x * G (τ x) ∂μ)
    (hτ : Measurable τ) :
    Measure.map τ (μ.restrict Ω) ≤
      ENNReal.ofReal c⁻¹ • (ν.restrict U) := by
  apply Measure.le_iff.mpr
  intro S hS
  let G : Y → ENNReal := S.indicator (fun _ => 1)
  have hG : AEMeasurable G (ν.restrict U) :=
    (measurable_const.indicator hS).aemeasurable
  have hformula := hchange G hG
  have hleft : ∫⁻ y in U, G y ∂ν = (ν.restrict U) S := by
    exact lintegral_indicator_one hS
  have hmono :
      ∫⁻ x in Ω, ENNReal.ofReal c * G (τ x) ∂μ ≤
        ∫⁻ x in Ω, J x * G (τ x) ∂μ := by
    apply setLIntegral_mono' hΩ
    intro x hx
    by_cases hxS : τ x ∈ S
    · simp [G, hxS]
      exact hJ x hx
    · simp [G, hxS]
  have hmapIntegral :
      ∫⁻ x in Ω, ENNReal.ofReal c * G (τ x) ∂μ =
        ENNReal.ofReal c * (μ.restrict Ω).map τ S := by
    calc
      _ = ∫⁻ x, S.indicator (fun _ => ENNReal.ofReal c) (τ x)
          ∂(μ.restrict Ω) := by
        apply lintegral_congr
        intro x
        by_cases hx : τ x ∈ S <;> simp [G, hx]
      _ = ENNReal.ofReal c * (μ.restrict Ω).map τ S := by
        rw [lintegral_indicator_const_comp hτ hS,
          ← Measure.map_apply_of_aemeasurable hτ.aemeasurable hS]
  have hbound :
      ENNReal.ofReal c * (μ.restrict Ω).map τ S ≤ (ν.restrict U) S := by
    calc
      _ = ∫⁻ x in Ω, ENNReal.ofReal c * G (τ x) ∂μ := hmapIntegral.symm
      _ ≤ ∫⁻ x in Ω, J x * G (τ x) ∂μ := hmono
      _ = ∫⁻ y in U, G y ∂ν := hformula.symm
      _ = (ν.restrict U) S := hleft
  have hcENN0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  change (μ.restrict Ω).map τ S ≤
    ENNReal.ofReal c⁻¹ * (ν.restrict U) S
  calc
    _ = (ENNReal.ofReal c)⁻¹ *
        (ENNReal.ofReal c * (μ.restrict Ω).map τ S) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hcENN0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal c)⁻¹ * (ν.restrict U) S := by gcongr
    _ = ENNReal.ofReal c⁻¹ * (ν.restrict U) S := by
      rw [ENNReal.ofReal_inv_of_pos hc]

/-- A weighted chart change with an upper Jacobian bound controls the
pushforward of the target measure by the source measure. This is the reverse
measure comparison needed to transport compact coordinate outputs back to
the physical carrier. -/
theorem map_le_smul_of_weighted_lintegral_upper
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    (Ω : Set X) (U : Set Y) (J : X → ENNReal) (τ : X → Y) (σ : Y → X)
    (hΩ : MeasurableSet Ω)
    (c : ℝ)
    (hJ : ∀ x ∈ Ω, J x ≤ ENNReal.ofReal c)
    (hchange : ∀ (G : Y → ENNReal),
      AEMeasurable G (ν.restrict U) →
      ∫⁻ y in U, G y ∂ν = ∫⁻ x in Ω, J x * G (τ x) ∂μ)
    (hστ : ∀ x ∈ Ω, σ (τ x) = x)
    (hσ : Measurable σ) :
    Measure.map σ (ν.restrict U) ≤
      ENNReal.ofReal c • (μ.restrict Ω) := by
  apply Measure.le_iff.mpr
  intro S hS
  let G : Y → ENNReal := (σ ⁻¹' S).indicator (fun _ => 1)
  have hpre : MeasurableSet (σ ⁻¹' S) := hS.preimage hσ
  have hG : AEMeasurable G (ν.restrict U) :=
    (measurable_const.indicator hpre).aemeasurable
  have hformula := hchange G hG
  have hleft : ∫⁻ y in U, G y ∂ν = (ν.restrict U) (σ ⁻¹' S) :=
    lintegral_indicator_one hpre
  have hmono :
      ∫⁻ x in Ω, J x * G (τ x) ∂μ ≤
        ∫⁻ x in Ω, ENNReal.ofReal c * G (τ x) ∂μ := by
    apply setLIntegral_mono' hΩ
    intro x hx
    gcongr
    exact hJ x hx
  have hconst :
      ∫⁻ x in Ω, ENNReal.ofReal c * G (τ x) ∂μ =
        ENNReal.ofReal c * (μ.restrict Ω) S := by
    calc
      _ = ∫⁻ x, S.indicator (fun _ => ENNReal.ofReal c) x
            ∂(μ.restrict Ω) := by
        apply setLIntegral_congr_fun hΩ
        intro x hx
        have hmem : τ x ∈ σ ⁻¹' S ↔ x ∈ S := by
          change σ (τ x) ∈ S ↔ x ∈ S
          rw [hστ x hx]
        change ENNReal.ofReal c *
          (σ ⁻¹' S).indicator (fun _ => 1) (τ x) = _
        by_cases hxS : x ∈ S
        · rw [Set.indicator_of_mem (hmem.mpr hxS)]
          simp [hxS]
        · rw [Set.indicator_of_notMem (hmem.not.mpr hxS)]
          simp [hxS]
      _ = ENNReal.ofReal c * (μ.restrict Ω) S := by
        rw [lintegral_indicator_const hS]
  change (Measure.map σ (ν.restrict U)) S ≤
    ENNReal.ofReal c * (μ.restrict Ω) S
  calc
    _ = (ν.restrict U) (σ ⁻¹' S) := Measure.map_apply hσ hS
    _ = ∫⁻ y in U, G y ∂ν := hleft.symm
    _ = ∫⁻ x in Ω, J x * G (τ x) ∂μ := hformula
    _ ≤ ∫⁻ x in Ω, ENNReal.ofReal c * G (τ x) ∂μ := hmono
    _ = ENNReal.ofReal c * (μ.restrict Ω) S := hconst

/-- The actual Costa boundary chart pushes restricted torus area to a measure
bounded by the maximum Jacobian times coordinate area. -/
theorem costaBoundaryCoordinateBox_torusMap_le_smul
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (ε r : ℝ) (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (c : ℝ) (hc : 0 < c)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hVopen : IsOpen V) (hVtarget : V ⊆ d.target)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ V)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y)
    (hbilip : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      ∀ z ∈ costaBoundaryCoordinateBox ε r,
        (c / 2) * ‖y - z‖ ≤ ‖ψ y - ψ z‖)
    (hψball : Set.MapsTo ψ (costaBoundaryCoordinateBox ε r)
      (Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ)))
    (j₁ : ℝ)
    (hjacUpper : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      |(fderiv ℝ
        (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det| ≤ j₁) :
    Measure.map d
      (costaTorusHaarProbability.restrict
        (d.symm '' costaBoundaryCoordinateBox ε r)) ≤
      ENNReal.ofReal j₁ •
        ((volume : Measure (ℝ × ℝ)).restrict
          (costaBoundaryCoordinateBox ε r)) := by
  classical
  let B := costaBoundaryCoordinateBox ε r
  let U := d.symm '' B
  let σ : CostaParameterTorus → (ℝ × ℝ) := U.piecewise d (fun _ => 0)
  let J : (ℝ × ℝ) → ENNReal := fun y => ENNReal.ofReal |(fderiv ℝ
    (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
    (Complex.equivRealProdCLM.symm y)).det|
  have hJ : ∀ y ∈ B, J y ≤ ENNReal.ofReal j₁ := by
    intro y hy
    exact ENNReal.ofReal_le_ofReal (hjacUpper y hy)
  have hchange : ∀ (G : CostaParameterTorus → ENNReal),
      AEMeasurable G
        (costaTorusHaarProbability.restrict U) →
      ∫⁻ q in U, G q ∂costaTorusHaarProbability =
        ∫⁻ y in B, J y * G (d.symm y) ∂(volume : Measure (ℝ × ℝ)) := by
    intro G hG
    simpa [B, U, J] using
      (costaBoundaryCoordinateBox_torus_lintegral_eq_jacobian
        d ε r V ψ c hc hboxV hVopen hVtarget hψ hprojection hbilip hψball G hG)
  have hστ : ∀ y ∈ B, d (d.symm y) = y := by
    intro y hy
    exact d.right_inv (hVtarget (hboxV hy))
  have hUopen : IsOpen U := by
    dsimp [U, B]
    exact d.isOpen_image_symm_of_subset_target
      (costaBoundaryCoordinateBox_isOpen ε r) (hboxV.trans hVtarget)
  have hUmeas : MeasurableSet U := hUopen.measurableSet
  have hUsource : U ⊆ d.source := by
    rintro q ⟨y, hy, rfl⟩
    exact d.map_target (hVtarget (hboxV hy))
  have hdOn : ContinuousOn d U := d.continuousOn.mono hUsource
  have hσ : Measurable σ :=
    ContinuousOn.measurable_piecewise hdOn continuousOn_const hUmeas
  have hσeq : Measure.map σ
      (costaTorusHaarProbability.restrict U) =
      Measure.map d (costaTorusHaarProbability.restrict U) := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem hUmeas] with q hq
    simp [σ, hq]
  have hστ' : ∀ y ∈ B, σ (d.symm y) = y := by
    intro y hy
    have hysource : d.symm y ∈ U := ⟨y, hy, rfl⟩
    simp [σ, hysource, hστ y hy]
  have hB : MeasurableSet B := by
    dsimp [B]
    exact costaBoundaryCoordinateBox_isOpen ε r |>.measurableSet
  calc
    Measure.map d (costaTorusHaarProbability.restrict U) =
        Measure.map σ (costaTorusHaarProbability.restrict U) := hσeq.symm
    _ ≤ ENNReal.ofReal j₁ •
        ((volume : Measure (ℝ × ℝ)).restrict B) := by
      exact map_le_smul_of_weighted_lintegral_upper
        (volume : Measure (ℝ × ℝ)) costaTorusHaarProbability B U J d.symm σ
        hB j₁ hJ hchange hστ' hσ

/-- A measurable section of the actual physical-carrier projection, chosen
to be the identity on an open torus region and a fixed carrier point outside. -/
noncomputable def costaPhysicalHoleFlatAreaMeasure_chartSection
    (ε : ℝ) (U : Set CostaParameterTorus) (_hUopen : IsOpen U)
    (hUD : U ⊆ costaPhysicalHoleDomain ε)
    (q₀ : CostaParameterTorus) (hq₀ : q₀ ∈ costaPhysicalHoleDomain ε) :
    CostaParameterTorus → CostaPhysicalHoleCarrier ε := by
  classical
  exact fun q => ⟨U.piecewise id (fun _ => q₀) q, by
    by_cases hq : q ∈ U
    · simpa [hq] using hUD hq
    · simpa [hq] using hq₀⟩

/-- The actual chart section preserves Haar measure on its torus image and
the flat-area measure on the corresponding restricted carrier. -/
theorem costaPhysicalHoleFlatAreaMeasure_chartSection_measurePreserving
    (ε : ℝ) (U : Set CostaParameterTorus) (hUopen : IsOpen U)
    (hUD : U ⊆ costaPhysicalHoleDomain ε)
    (q₀ : CostaParameterTorus) (hq₀ : q₀ ∈ costaPhysicalHoleDomain ε) :
    MeasurePreserving
      (costaPhysicalHoleFlatAreaMeasure_chartSection ε U hUopen hUD q₀ hq₀)
      (costaTorusHaarProbability.restrict U)
      ((costaPhysicalHoleFlatAreaMeasure ε).restrict
        (Subtype.val ⁻¹' U)) := by
  classical
  let D := costaPhysicalHoleDomain ε
  let C : Set (CostaPhysicalHoleCarrier ε) := Subtype.val ⁻¹' U
  let val : CostaPhysicalHoleCarrier ε → CostaParameterTorus := Subtype.val
  have hD : MeasurableSet D := (costaPhysicalHoleDomain_isClosed ε).measurableSet
  have hU : MeasurableSet U := hUopen.measurableSet
  have hval : MeasurableEmbedding val := MeasurableEmbedding.subtype_coe hD
  have hflat : MeasurePreserving val
      (costaPhysicalHoleFlatAreaMeasure ε)
      (costaTorusHaarProbability.restrict D) := by
    exact ⟨hval.measurable, costaPhysicalHoleFlatAreaMeasure_map_subtypeVal ε⟩
  have hflatC := hflat.restrict_preimage hU
  have htarget : (costaTorusHaarProbability.restrict D).restrict U =
      costaTorusHaarProbability.restrict U := by
    rw [Measure.restrict_restrict hU]
    congr 1
    exact Set.inter_eq_left.mpr hUD
  have hflatC' : MeasurePreserving val
      ((costaPhysicalHoleFlatAreaMeasure ε).restrict C)
      (costaTorusHaarProbability.restrict U) := by
    refine ⟨hflat.measurable, ?_⟩
    exact hflatC.map_eq.trans htarget
  let s := costaPhysicalHoleFlatAreaMeasure_chartSection ε U hUopen hUD q₀ hq₀
  have hs : Measurable s := by
    have hv : Measurable (U.piecewise id (fun _ => q₀)) :=
      continuousOn_id.measurable_piecewise continuousOn_const hU
    exact hv.subtype_mk (h := fun q => by
      change U.piecewise id (fun _ => q₀) q ∈ D
      by_cases hq : q ∈ U
      · simpa [hq] using hUD hq
      · simpa [hq] using hq₀)
  have hcomp : (val ∘ s) =ᵐ[costaTorusHaarProbability.restrict U] id := by
    filter_upwards [ae_restrict_mem hU] with q hq
    simp [s, costaPhysicalHoleFlatAreaMeasure_chartSection, val, hq]
  refine ⟨hs, ?_⟩
  apply hval.map_injective
  rw [Measure.map_map hval.measurable hs, Measure.map_congr hcomp,
    Measure.map_id]
  exact hflatC'.map_eq.symm


/-- The global measurable reading associated to a partial inverse chart.
On the coordinate box it is exactly `d.symm`; outside, it is given a fixed
torus value so the map is measurable on the whole coordinate plane. -/
noncomputable def costaBoundaryCoordinateBoxTorusReading
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (ε r : ℝ) : (ℝ × ℝ) → CostaParameterTorus := by
  classical
  exact (costaBoundaryCoordinateBox ε r).piecewise d.symm
    (fun _ => costaTorusProjection 0)

/-- On a genuine Costa boundary chart, the weighted change-of-variables
formula and its positive Jacobian lower bound make the inverse chart
quasi-measure-preserving from Euclidean box measure to Haar measure on the
actual chart image. -/
theorem costaBoundaryCoordinateBox_quasiMeasurePreserving
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (ε r : ℝ) (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hVopen : IsOpen V)
    (hVtarget : V ⊆ d.target)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ V)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y)
    (hbilip : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      ∀ z ∈ costaBoundaryCoordinateBox ε r,
        (c / 2) * ‖y - z‖ ≤ ‖ψ y - ψ z‖)
    (hψball : Set.MapsTo ψ (costaBoundaryCoordinateBox ε r)
      (Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ)))
    (hjac : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      j₀ ≤ |(fderiv ℝ
        (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det|) :
    Measure.QuasiMeasurePreserving (costaBoundaryCoordinateBoxTorusReading d ε r)
      ((volume : Measure (ℝ × ℝ)).restrict (costaBoundaryCoordinateBox ε r))
      (costaTorusHaarProbability.restrict
        (d.symm '' costaBoundaryCoordinateBox ε r)) := by
  classical
  let J : (ℝ × ℝ) → ENNReal := fun y => ENNReal.ofReal |(fderiv ℝ
    (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
    (Complex.equivRealProdCLM.symm y)).det|
  have hbox : IsOpen (costaBoundaryCoordinateBox ε r) :=
    costaBoundaryCoordinateBox_isOpen ε r
  have hboxMeas : MeasurableSet (costaBoundaryCoordinateBox ε r) := hbox.measurableSet
  have htarget : costaBoundaryCoordinateBox ε r ⊆ d.target := hboxV.trans hVtarget
  have hτcont : ContinuousOn d.symm (costaBoundaryCoordinateBox ε r) :=
    d.continuousOn_symm.mono htarget
  have hτ : Measurable (costaBoundaryCoordinateBoxTorusReading d ε r) := by
    exact ContinuousOn.measurable_piecewise hτcont continuousOn_const hboxMeas
  have hchangeτ : ∀ (G : CostaParameterTorus → ENNReal),
      AEMeasurable G (costaTorusHaarProbability.restrict
        (d.symm '' costaBoundaryCoordinateBox ε r)) →
      ∫⁻ q in d.symm '' costaBoundaryCoordinateBox ε r, G q
          ∂costaTorusHaarProbability =
        ∫⁻ y in costaBoundaryCoordinateBox ε r,
          J y * G (costaBoundaryCoordinateBoxTorusReading d ε r y)
          ∂(volume : Measure (ℝ × ℝ)) := by
    intro G hG
    rw [costaBoundaryCoordinateBox_torus_lintegral_eq_jacobian
      d ε r V ψ c hc hboxV hVopen hVtarget hψ hprojection hbilip hψball G hG]
    apply setLIntegral_congr_fun hboxMeas
    intro y hy
    simp [costaBoundaryCoordinateBoxTorusReading, hy, J]
  exact quasiMeasurePreserving_of_weighted_lintegral
    (μ := volume) (ν := costaTorusHaarProbability)
    (Ω := costaBoundaryCoordinateBox ε r)
    (U := d.symm '' costaBoundaryCoordinateBox ε r)
    (J := J) (τ := costaBoundaryCoordinateBoxTorusReading d ε r)
    hboxMeas j₀ hj₀
    (fun y hy => ENNReal.ofReal_le_ofReal (hjac y hy)) hchangeτ hτ

/-- The actual half-box inverse chart has a quantitative pushforward-measure
bound, with constant determined by the positive Jacobian lower bound. -/
theorem costaBoundaryCoordinateBox_map_le_smul
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (ε r : ℝ) (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hVopen : IsOpen V)
    (hVtarget : V ⊆ d.target)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ V)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y)
    (hbilip : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      ∀ z ∈ costaBoundaryCoordinateBox ε r,
        (c / 2) * ‖y - z‖ ≤ ‖ψ y - ψ z‖)
    (hψball : Set.MapsTo ψ (costaBoundaryCoordinateBox ε r)
      (Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ)))
    (hjac : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      j₀ ≤ |(fderiv ℝ
        (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det|) :
    Measure.map (costaBoundaryCoordinateBoxTorusReading d ε r)
      ((volume : Measure (ℝ × ℝ)).restrict (costaBoundaryCoordinateBox ε r)) ≤
      ENNReal.ofReal j₀⁻¹ • costaTorusHaarProbability.restrict
        (d.symm '' costaBoundaryCoordinateBox ε r) := by
  classical
  let J : (ℝ × ℝ) → ENNReal := fun y => ENNReal.ofReal |(fderiv ℝ
    (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
    (Complex.equivRealProdCLM.symm y)).det|
  have hboxMeas : MeasurableSet (costaBoundaryCoordinateBox ε r) :=
    (costaBoundaryCoordinateBox_isOpen ε r).measurableSet
  have hτ : Measurable (costaBoundaryCoordinateBoxTorusReading d ε r) :=
    Measure.QuasiMeasurePreserving.measurable (costaBoundaryCoordinateBox_quasiMeasurePreserving
      d ε r V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ hprojection hbilip hψball hjac)
  have hchangeτ : ∀ (G : CostaParameterTorus → ENNReal),
      AEMeasurable G (costaTorusHaarProbability.restrict
        (d.symm '' costaBoundaryCoordinateBox ε r)) →
      ∫⁻ q in d.symm '' costaBoundaryCoordinateBox ε r, G q
          ∂costaTorusHaarProbability =
        ∫⁻ y in costaBoundaryCoordinateBox ε r,
          J y * G (costaBoundaryCoordinateBoxTorusReading d ε r y)
          ∂(volume : Measure (ℝ × ℝ)) := by
    intro G hG
    rw [costaBoundaryCoordinateBox_torus_lintegral_eq_jacobian
      d ε r V ψ c hc hboxV hVopen hVtarget hψ hprojection hbilip hψball G hG]
    apply setLIntegral_congr_fun hboxMeas
    intro y hy
    simp [costaBoundaryCoordinateBoxTorusReading, hy, J]
  exact map_le_smul_of_weighted_lintegral
    (μ := (volume : Measure (ℝ × ℝ))) (ν := costaTorusHaarProbability)
    (Ω := costaBoundaryCoordinateBox ε r)
    (U := d.symm '' costaBoundaryCoordinateBox ε r)
    (J := J) (τ := costaBoundaryCoordinateBoxTorusReading d ε r)
    hboxMeas j₀ hj₀
    (fun y hy => ENNReal.ofReal_le_ofReal (hjac y hy)) hchangeτ hτ


/-- The scalar L² pullback by an actual Costa half-box chart is a bounded
linear map. Its measure comparison is derived from the chart Jacobian lower
bound, and its representative is the literal inverse-chart composition. -/
noncomputable def costaBoundaryCoordinateBoxLpPullback
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (ε r : ℝ) (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hVopen : IsOpen V)
    (hVtarget : V ⊆ d.target)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ V)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y)
    (hbilip : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      ∀ z ∈ costaBoundaryCoordinateBox ε r,
        (c / 2) * ‖y - z‖ ≤ ‖ψ y - ψ z‖)
    (hψball : Set.MapsTo ψ (costaBoundaryCoordinateBox ε r)
      (Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ)))
    (hjac : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      j₀ ≤ |(fderiv ℝ
        (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det|) :
    Lp ℝ 2 (costaTorusHaarProbability.restrict
      (d.symm '' costaBoundaryCoordinateBox ε r)) →L[ℝ]
      Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict
        (costaBoundaryCoordinateBox ε r)) := by
  classical
  let τ := costaBoundaryCoordinateBoxTorusReading d ε r
  let μB := (volume : Measure (ℝ × ℝ)).restrict (costaBoundaryCoordinateBox ε r)
  let νU := costaTorusHaarProbability.restrict
    (d.symm '' costaBoundaryCoordinateBox ε r)
  have hmap : Measure.map τ μB ≤ ENNReal.ofReal j₀⁻¹ • νU := by
    simpa only [τ, μB, νU] using costaBoundaryCoordinateBox_map_le_smul
      d ε r V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ hprojection
      hbilip hψball hjac
  let P : Lp ℝ 2 νU →L[ℝ] Lp ℝ 2 (Measure.map τ μB) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hmap
  have hqmp := costaBoundaryCoordinateBox_quasiMeasurePreserving
    d ε r V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ hprojection hbilip hψball hjac
  have hMP : MeasurePreserving τ μB (Measure.map τ μB) := ⟨Measure.QuasiMeasurePreserving.measurable hqmp, rfl⟩
  exact (Lp.compMeasurePreservingₗᵢ ℝ τ hMP).toContinuousLinearMap.comp P

/-- The bounded chart pullback agrees almost everywhere with literal
composition by the partial inverse on the open half-box. -/
theorem costaBoundaryCoordinateBoxLpPullback_coe_ae
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (ε r : ℝ) (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hVopen : IsOpen V)
    (hVtarget : V ⊆ d.target)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ V)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y)
    (hbilip : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      ∀ z ∈ costaBoundaryCoordinateBox ε r,
        (c / 2) * ‖y - z‖ ≤ ‖ψ y - ψ z‖)
    (hψball : Set.MapsTo ψ (costaBoundaryCoordinateBox ε r)
      (Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ)))
    (hjac : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      j₀ ≤ |(fderiv ℝ
        (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det|)
    (f : Lp ℝ 2 (costaTorusHaarProbability.restrict
      (d.symm '' costaBoundaryCoordinateBox ε r))) :
    (costaBoundaryCoordinateBoxLpPullback d ε r V ψ c j₀ hc hj₀
      hboxV hVopen hVtarget hψ hprojection hbilip hψball hjac f :
      (ℝ × ℝ) → ℝ) =ᵐ[
        (volume : Measure (ℝ × ℝ)).restrict (costaBoundaryCoordinateBox ε r)]
      (fun y => f (d.symm y)) := by
  classical
  let τ := costaBoundaryCoordinateBoxTorusReading d ε r
  let μB := (volume : Measure (ℝ × ℝ)).restrict (costaBoundaryCoordinateBox ε r)
  let νU := costaTorusHaarProbability.restrict
    (d.symm '' costaBoundaryCoordinateBox ε r)
  have hmap : Measure.map τ μB ≤ ENNReal.ofReal j₀⁻¹ • νU := by
    simpa only [τ, μB, νU] using costaBoundaryCoordinateBox_map_le_smul
      d ε r V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ hprojection
      hbilip hψball hjac
  let P : Lp ℝ 2 νU →L[ℝ] Lp ℝ 2 (Measure.map τ μB) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hmap
  have hqmp := costaBoundaryCoordinateBox_quasiMeasurePreserving
    d ε r V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ hprojection hbilip hψball hjac
  have hMP : MeasurePreserving τ μB (Measure.map τ μB) := ⟨Measure.QuasiMeasurePreserving.measurable hqmp, rfl⟩
  have hP := hMP.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hmap f)
  have hT := Lp.coeFn_compMeasurePreserving (P f) hMP
  change (Lp.compMeasurePreserving τ hMP (P f) : (ℝ × ℝ) → ℝ) =ᵐ[μB]
    fun y => f (d.symm y)
  have hboxMeas : MeasurableSet (costaBoundaryCoordinateBox ε r) :=
    (costaBoundaryCoordinateBox_isOpen ε r).measurableSet
  filter_upwards [hT, hP, ae_restrict_mem hboxMeas] with y hTy hPy hy
  exact hTy.trans (hPy.trans (by simp [τ, costaBoundaryCoordinateBoxTorusReading, hy]))

/-- A measurable representative on the coordinate plane of the completed
carrier reading induced by a boundary chart. -/
noncomputable def costaBoundaryCoordinateBoxCarrierReading
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (ε r : ℝ)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε)
    (f : Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε)) :
    (ℝ × ℝ) → ℝ := by
  classical
  exact fun y => if hy : y ∈ costaBoundaryCoordinateBox ε r then
    f ⟨d.symm y, hchartDomain ⟨y, hy, rfl⟩⟩ else 0


/-- The actual Costa boundary-chart pullback is a bounded linear map from
physical flat-area L² to coordinate-plane L². Its definition factors through
the measure-preserving carrier section and the Jacobian-controlled chart map. -/
noncomputable def costaBoundaryCoordinateBoxCarrierLpPullback
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (ε r : ℝ) (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hVopen : IsOpen V)
    (hVtarget : V ⊆ d.target)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ V)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y)
    (hbilip : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      ∀ z ∈ costaBoundaryCoordinateBox ε r,
        (c / 2) * ‖y - z‖ ≤ ‖ψ y - ψ z‖)
    (hψball : Set.MapsTo ψ (costaBoundaryCoordinateBox ε r)
      (Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ)))
    (hjac : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      j₀ ≤ |(fderiv ℝ
        (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det|)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε)
    (q₀ : CostaParameterTorus) (hq₀ : q₀ ∈ costaPhysicalHoleDomain ε) :
    Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε) →L[ℝ]
      Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict
        (costaBoundaryCoordinateBox ε r)) := by
  classical
  let U := d.symm '' costaBoundaryCoordinateBox ε r
  have hUopen : IsOpen U := by
    apply d.isOpen_image_symm_of_subset_target
      (costaBoundaryCoordinateBox_isOpen ε r) (hboxV.trans hVtarget)
  let C : Set (CostaPhysicalHoleCarrier ε) := Subtype.val ⁻¹' U
  let μC := (costaPhysicalHoleFlatAreaMeasure ε).restrict C
  let νU := costaTorusHaarProbability.restrict U
  let s := costaPhysicalHoleFlatAreaMeasure_chartSection ε U
    hUopen hchartDomain q₀ hq₀
  have hsection := costaPhysicalHoleFlatAreaMeasure_chartSection_measurePreserving
    ε U hUopen hchartDomain q₀ hq₀
  have hrestrict : μC ≤ ENNReal.ofReal 1 • costaPhysicalHoleFlatAreaMeasure ε := by
    calc
      μC ≤ costaPhysicalHoleFlatAreaMeasure ε := Measure.restrict_le_self
      _ = ENNReal.ofReal 1 • costaPhysicalHoleFlatAreaMeasure ε := by simp
  let P : Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε) →L[ℝ] Lp ℝ 2 μC :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hrestrict
  let Q : Lp ℝ 2 μC →L[ℝ] Lp ℝ 2 νU :=
    (Lp.compMeasurePreservingₗᵢ ℝ s hsection).toContinuousLinearMap
  let R := costaBoundaryCoordinateBoxLpPullback
    d ε r V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ hprojection
    hbilip hψball hjac
  exact R.comp (Q.comp P)

/-- The bounded carrier pullback agrees almost everywhere with the exact
pointwise physical-carrier reading on the Costa coordinate box. -/
theorem costaBoundaryCoordinateBoxCarrierLpPullback_coe_ae
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (ε r : ℝ) (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hVopen : IsOpen V)
    (hVtarget : V ⊆ d.target)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ V)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y)
    (hbilip : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      ∀ z ∈ costaBoundaryCoordinateBox ε r,
        (c / 2) * ‖y - z‖ ≤ ‖ψ y - ψ z‖)
    (hψball : Set.MapsTo ψ (costaBoundaryCoordinateBox ε r)
      (Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ)))
    (hjac : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      j₀ ≤ |(fderiv ℝ
        (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det|)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε)
    (q₀ : CostaParameterTorus) (hq₀ : q₀ ∈ costaPhysicalHoleDomain ε)
    (f : Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε)) :
    (costaBoundaryCoordinateBoxCarrierLpPullback
      d ε r V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ hprojection
      hbilip hψball hjac hchartDomain q₀ hq₀ f : (ℝ × ℝ) → ℝ) =ᵐ[
        (volume : Measure (ℝ × ℝ)).restrict (costaBoundaryCoordinateBox ε r)]
      costaBoundaryCoordinateBoxCarrierReading d ε r hchartDomain f := by
  classical
  let U := d.symm '' costaBoundaryCoordinateBox ε r
  have hUopen : IsOpen U := by
    apply d.isOpen_image_symm_of_subset_target
      (costaBoundaryCoordinateBox_isOpen ε r) (hboxV.trans hVtarget)
  have hUmeas : MeasurableSet U := hUopen.measurableSet
  let C : Set (CostaPhysicalHoleCarrier ε) := Subtype.val ⁻¹' U
  let μC := (costaPhysicalHoleFlatAreaMeasure ε).restrict C
  let νU := costaTorusHaarProbability.restrict U
  let s := costaPhysicalHoleFlatAreaMeasure_chartSection ε U
    hUopen hchartDomain q₀ hq₀
  have hsection := costaPhysicalHoleFlatAreaMeasure_chartSection_measurePreserving
    ε U hUopen hchartDomain q₀ hq₀
  have hrestrict : μC ≤ ENNReal.ofReal 1 • costaPhysicalHoleFlatAreaMeasure ε := by
    calc
      μC ≤ costaPhysicalHoleFlatAreaMeasure ε := Measure.restrict_le_self
      _ = ENNReal.ofReal 1 • costaPhysicalHoleFlatAreaMeasure ε := by simp
  let P : Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε) →L[ℝ] Lp ℝ 2 μC :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hrestrict
  let Q : Lp ℝ 2 μC →L[ℝ] Lp ℝ 2 νU :=
    (Lp.compMeasurePreservingₗᵢ ℝ s hsection).toContinuousLinearMap
  let R := costaBoundaryCoordinateBoxLpPullback
    d ε r V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ hprojection
    hbilip hψball hjac
  have hP := hsection.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hrestrict f)
  have hQ := Lp.coeFn_compMeasurePreserving (P f) hsection
  let g : CostaParameterTorus → ℝ := fun q =>
    if hq : q ∈ U then f ⟨q, hchartDomain hq⟩ else 0
  have hQread : (Q (P f) : CostaParameterTorus → ℝ) =ᵐ[νU] g := by
    filter_upwards [hQ, hP, ae_restrict_mem hUmeas] with q hqQ hqP hqU
    have hsec : s q = ⟨q, hchartDomain hqU⟩ := by
      simp [s, costaPhysicalHoleFlatAreaMeasure_chartSection, hqU]
    calc
      Q (P f) q = P f (s q) := hqQ
      _ = f (s q) := hqP
      _ = g q := by simp [g, hqU, hsec]
  have hR := costaBoundaryCoordinateBoxLpPullback_coe_ae
    d ε r V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ hprojection
    hbilip hψball hjac (Q (P f))
  have hqmp := costaBoundaryCoordinateBox_quasiMeasurePreserving
    d ε r V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ hprojection hbilip hψball hjac
  have hQcomp := Measure.QuasiMeasurePreserving.ae_eq_comp hqmp hQread
  have hboxMeas : MeasurableSet (costaBoundaryCoordinateBox ε r) :=
    (costaBoundaryCoordinateBox_isOpen ε r).measurableSet
  change (R (Q (P f)) : (ℝ × ℝ) → ℝ) =ᵐ[
      (volume : Measure (ℝ × ℝ)).restrict (costaBoundaryCoordinateBox ε r)]
      costaBoundaryCoordinateBoxCarrierReading d ε r hchartDomain f
  filter_upwards [hR, hQcomp, ae_restrict_mem hboxMeas] with y hRy hQy hy
  have hyU : d.symm y ∈ U := ⟨y, hy, rfl⟩
  have hQy' : Q (P f) (d.symm y) = g (d.symm y) := by
    simpa [costaBoundaryCoordinateBoxTorusReading, hy] using hQy
  have hread : g (d.symm y) =
      costaBoundaryCoordinateBoxCarrierReading d ε r hchartDomain f y := by
    simp [g, costaBoundaryCoordinateBoxCarrierReading, hy, hyU]
  exact hRy.trans (hQy'.trans hread)


/-- The completed energy value followed by the physical-area boundary-chart
pullback is a continuous linear map into ordinary coordinate L². This keeps
the completion limit and the chart measure comparison in one operator. -/
noncomputable def costaArticlePhysicalHoleCompletedValueL2_boundaryChart_operator
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (r : ℝ)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hVopen : IsOpen V)
    (hVtarget : V ⊆ d.target)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ V)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y)
    (hbilip : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      ∀ z ∈ costaBoundaryCoordinateBox ε r,
        (c / 2) * ‖y - z‖ ≤ ‖ψ y - ψ z‖)
    (hψball : Set.MapsTo ψ (costaBoundaryCoordinateBox ε r)
      (Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ)))
    (hjac : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      j₀ ≤ |(fderiv ℝ
        (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det|)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε)
    (q₀ : CostaParameterTorus) (hq₀ : q₀ ∈ costaPhysicalHoleDomain ε) :
    costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α →L[ℝ]
      Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict
        (costaBoundaryCoordinateBox ε r)) :=
  (costaBoundaryCoordinateBoxCarrierLpPullback
    d ε r V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ hprojection hbilip hψball hjac
    hchartDomain q₀ hq₀).comp
      (costaArticlePhysicalHoleCompletedValueL2 hHM ε hε ha hn α)

/-- Its L² class is the completed article value read literally through the
partial inverse on the coordinate half-box. -/
theorem costaArticlePhysicalHoleCompletedValueL2_boundaryChart_operator_coe_ae
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (r : ℝ)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hVopen : IsOpen V)
    (hVtarget : V ⊆ d.target)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ V)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y)
    (hbilip : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      ∀ z ∈ costaBoundaryCoordinateBox ε r,
        (c / 2) * ‖y - z‖ ≤ ‖ψ y - ψ z‖)
    (hψball : Set.MapsTo ψ (costaBoundaryCoordinateBox ε r)
      (Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ)))
    (hjac : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      j₀ ≤ |(fderiv ℝ
        (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det|)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε)
    (q₀ : CostaParameterTorus) (hq₀ : q₀ ∈ costaPhysicalHoleDomain ε)
    (U₀ : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) :
    (costaArticlePhysicalHoleCompletedValueL2_boundaryChart_operator
      hHM ε hε ha hn α r d V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ
      hprojection hbilip hψball hjac hchartDomain q₀ hq₀ U₀ :
      (ℝ × ℝ) → ℝ) =ᵐ[
        (volume : Measure (ℝ × ℝ)).restrict
          (costaBoundaryCoordinateBox ε r)]
      costaBoundaryCoordinateBoxCarrierReading d ε r hchartDomain
        (costaArticlePhysicalHoleCompletedValueL2 hHM ε hε ha hn α U₀) := by
  exact costaBoundaryCoordinateBoxCarrierLpPullback_coe_ae
    d ε r V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ hprojection hbilip
    hψball hjac hchartDomain q₀ hq₀
    (costaArticlePhysicalHoleCompletedValueL2 hHM ε hε ha hn α U₀)

/-- The completed unit-direction derivative has the same bounded boundary
chart pullback. -/
noncomputable def costaArticlePhysicalHoleCompletedGradientL2_boundaryChart_operator
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (z : ℂ) (hz : ‖z‖ = 1)
    (r : ℝ)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hVopen : IsOpen V)
    (hVtarget : V ⊆ d.target)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ V)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y)
    (hbilip : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      ∀ w ∈ costaBoundaryCoordinateBox ε r,
        (c / 2) * ‖y - w‖ ≤ ‖ψ y - ψ w‖)
    (hψball : Set.MapsTo ψ (costaBoundaryCoordinateBox ε r)
      (Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ)))
    (hjac : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      j₀ ≤ |(fderiv ℝ
        (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det|)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε)
    (q₀ : CostaParameterTorus) (hq₀ : q₀ ∈ costaPhysicalHoleDomain ε) :
    costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α →L[ℝ]
      Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict
        (costaBoundaryCoordinateBox ε r)) :=
  (costaBoundaryCoordinateBoxCarrierLpPullback
    d ε r V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ hprojection hbilip hψball hjac
    hchartDomain q₀ hq₀).comp
      (costaArticlePhysicalHoleCompletedGradientDirectionL2
        hHM ε hε ha hn α z hz)


end SteklovLean.Costa
