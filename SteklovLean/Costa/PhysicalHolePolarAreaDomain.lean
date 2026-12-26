module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.PhysicalHolePolarSmoothProfile
public import SteklovLean.Costa.PhysicalHoleSquareSectorDensity
public import SteklovLean.Costa.SquareSectorAreaIntegral

@[expose] public section

/-! The exact polar preimage of the physical-hole domain agrees almost
 everywhere with the radial strip above the actual smooth Costa frontier. The
 only removed points are the angular seams and the half-open square boundary. -/

noncomputable section
namespace SteklovLean.Costa

open MeasureTheory Set
open Classical
open scoped ContDiff NNReal symmDiff

/-- Any continuous datum on the compact physical-hole carrier has an
integrable zero extension in its saddle-centered square radial chart. The
profile is only used to keep the chart inside the fixed rectangle
`[0,1] × [-π,π]`; no source equation or frontier regularity is involved. -/
theorem costaPhysicalHoleCarrier_continuousDatum_radialGraph_integrable
    (ε : ℝ) (f : CostaPhysicalHoleCarrier ε → ℝ) (hf : Continuous f)
    (radius : ℝ → ℝ) (hradius : Continuous radius)
    (hprofileNonneg : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ radius θ) :
    Integrable
      ((costaPolarRadialGraphRegion radius costaSquarePolarRadius
        (-Real.pi) Real.pi).indicator (fun p => p.1 *
          (if hq : costaTorusProjection
              (Complex.polarCoord.symm p + omega) ∈ costaPhysicalHoleDomain ε
            then f ⟨costaTorusProjection
              (Complex.polarCoord.symm p + omega), hq⟩
            else 0)))
      (volume.prod volume) := by
  let F : CostaParameterTorus → ℝ := Function.extend Subtype.val f (fun _ => 0)
  let S := costaPolarRadialGraphRegion radius costaSquarePolarRadius
    (-Real.pi) Real.pi
  have hFmeas : Measurable F := by
    dsimp [F]
    exact (MeasurableEmbedding.subtype_coe
      (costaPhysicalHoleDomain_isClosed ε).measurableSet).measurable_extend
        hf.measurable measurable_const
  have hFmem (q : CostaPhysicalHoleCarrier ε) : F q.val = f q := by
    dsimp [F]
    have h := congrFun
      (Function.extend_comp Subtype.val_injective f (fun _ => 0)) q
    simpa only [Function.comp_apply] using h
  have hFout (q : CostaParameterTorus)
      (hq : q ∉ costaPhysicalHoleDomain ε) : F q = 0 := by
    dsimp [F]
    apply Function.extend_apply'
    rintro ⟨x, hx⟩
    exact hq (hx ▸ x.property)
  have hnormContinuous : Continuous (fun q : CostaPhysicalHoleCarrier ε => ‖f q‖) :=
    continuous_norm.comp hf
  have hbounded : BddAbove (Set.range fun q : CostaPhysicalHoleCarrier ε => ‖f q‖) := by
    have hcompact : IsCompact (Set.univ : Set (CostaPhysicalHoleCarrier ε)) := isCompact_univ
    have himage := hcompact.bddAbove_image hnormContinuous.continuousOn
    simpa only [Set.image_univ] using himage
  obtain ⟨M₀, hM₀⟩ := hbounded
  let M : ℝ := max M₀ 0
  have hMnonneg : 0 ≤ M := le_max_right _ _
  have hFnorm (q : CostaParameterTorus) : ‖F q‖ ≤ M := by
    by_cases hq : q ∈ costaPhysicalHoleDomain ε
    · let x : CostaPhysicalHoleCarrier ε := ⟨q, hq⟩
      have hx : x.val = q := rfl
      rw [← hx, hFmem]
      exact (hM₀ ⟨x, rfl⟩).trans (le_max_left _ _)
    · rw [hFout q hq]
      simp [M]
  have hmax : Continuous costaSquarePolarMax := by
    exact (Real.continuous_cos.abs).max (Real.continuous_sin.abs)
  have hcap : Continuous costaSquarePolarRadius := by
    apply continuous_const.div (continuous_const.mul hmax)
    intro θ
    have hMθ : 0 < costaSquarePolarMax θ := by
      linarith [costaSquarePolarMax_ge_half θ]
    exact ne_of_gt (mul_pos (by norm_num) hMθ)
  have hcap_le_one : ∀ θ, costaSquarePolarRadius θ ≤ 1 := by
    intro θ
    have hhalf := costaSquarePolarMax_ge_half θ
    have hden : 1 ≤ 2 * costaSquarePolarMax θ := by linarith
    rw [costaSquarePolarRadius]
    simpa using one_div_le_one_div_of_le (by norm_num) hden
  have hS : MeasurableSet S := by
    simpa [S] using costaPolarRadialGraphRegion_measurable radius
      costaSquarePolarRadius (-Real.pi) Real.pi hradius hcap
  have hSbox : S ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-Real.pi) Real.pi := by
    intro p hp
    rcases hp with ⟨hθ, hlow, hupp⟩
    rcases hprofileNonneg p.2 hθ with hr0
    have hp0 : 0 ≤ p.1 := hr0.trans hlow
    have hpcap : p.1 ≤ 1 := hupp.trans (hcap_le_one p.2)
    exact ⟨⟨hp0, hpcap⟩, hθ⟩
  have hboxCompact : IsCompact
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-Real.pi) Real.pi) :=
    isCompact_Icc.prod isCompact_Icc
  have hSfinite : (volume.prod volume) S ≠ ⊤ := by
    apply ne_of_lt
    exact lt_of_le_of_lt (measure_mono hSbox) hboxCompact.measure_lt_top
  have hpolarContinuous : Continuous
      (fun p : ℝ × ℝ => costaTorusProjection
        (Complex.polarCoord.symm p + omega)) := by
    have hpolarSymm : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
      have hformula : Continuous (fun p : ℝ × ℝ =>
          p.1 * (Real.cos p.2 + Real.sin p.2 * Complex.I)) := by fun_prop
      simpa only [Complex.polarCoord_symm_apply] using hformula
    have hshift : Continuous
        (fun p : ℝ × ℝ => Complex.polarCoord.symm p + omega) := by
      exact hpolarSymm.add_const omega
    exact (QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuous.comp
      hshift
  let g : ℝ × ℝ → ℝ := fun p => p.1 * F
    (costaTorusProjection (Complex.polarCoord.symm p + omega))
  have hgmeas : Measurable g := by
    exact measurable_fst.mul (hFmeas.comp hpolarContinuous.measurable)
  have hgIntOn : IntegrableOn g S (volume.prod volume) := by
    apply Measure.integrableOn_of_bounded hSfinite hgmeas.aestronglyMeasurable
      (M := M)
    filter_upwards [ae_restrict_mem hS] with p hp
    rcases hp with ⟨hθ, hlow, hupp⟩
    have hr0 : 0 ≤ radius p.2 := hprofileNonneg p.2 hθ
    have hr : 0 ≤ p.1 := hr0.trans hlow
    have hrle : p.1 ≤ 1 := hupp.trans (hcap_le_one p.2)
    have habs : |p.1| ≤ 1 := abs_le.mpr ⟨by linarith, hrle⟩
    change ‖p.1 * F (costaTorusProjection (Complex.polarCoord.symm p + omega))‖ ≤ M
    rw [norm_mul, Real.norm_eq_abs]
    calc
      |p.1| * ‖F (costaTorusProjection (Complex.polarCoord.symm p + omega))‖ ≤
          1 * M := mul_le_mul habs (hFnorm _) (norm_nonneg _) (by norm_num)
      _ = M := one_mul M
  have hgIndicator : Integrable (S.indicator g) (volume.prod volume) :=
    hgIntOn.integrable_indicator hS
  have heq : S.indicator g = (costaPolarRadialGraphRegion radius
      costaSquarePolarRadius (-Real.pi) Real.pi).indicator (fun p => p.1 *
        (if hq : costaTorusProjection
            (Complex.polarCoord.symm p + omega) ∈ costaPhysicalHoleDomain ε
          then f ⟨costaTorusProjection (Complex.polarCoord.symm p + omega), hq⟩
          else 0)) := by
    funext p
    by_cases hp' : p ∈ costaPolarRadialGraphRegion radius
        costaSquarePolarRadius (-Real.pi) Real.pi
    · have hp : p ∈ S := by simpa [S] using hp'
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp']
      dsimp [g]
      by_cases hq : costaTorusProjection (Complex.polarCoord.symm p + omega) ∈
          costaPhysicalHoleDomain ε
      · have hext := hFmem ⟨costaTorusProjection
          (Complex.polarCoord.symm p + omega), hq⟩
        calc
          p.1 * F (costaTorusProjection (Complex.polarCoord.symm p + omega)) =
              p.1 * f ⟨costaTorusProjection
                (Complex.polarCoord.symm p + omega), hq⟩ :=
            congrArg (fun x : ℝ => p.1 * x) hext
          _ = p.1 * (if h : costaTorusProjection
                (Complex.polarCoord.symm p + omega) ∈ costaPhysicalHoleDomain ε
              then f ⟨costaTorusProjection
                (Complex.polarCoord.symm p + omega), h⟩ else 0) := by
            rw [dite_eq_left hq]
      · have hext := hFout _ hq
        calc
          p.1 * F (costaTorusProjection (Complex.polarCoord.symm p + omega)) =
              p.1 * 0 := congrArg (fun x : ℝ => p.1 * x) hext
          _ = p.1 * (if h : costaTorusProjection
                (Complex.polarCoord.symm p + omega) ∈ costaPhysicalHoleDomain ε
              then f ⟨costaTorusProjection
                (Complex.polarCoord.symm p + omega), h⟩ else 0) := by
            rw [dite_eq_right hq]
    · have hp : p ∉ S := by simpa [S] using hp'
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']
  rw [← heq]
  exact hgIndicator


/-- The two angular seams omitted when the closed interval `[-π, π]` is used
in a radial graph instead of Mathlib's open polar chart. -/
def costaPolarAngleSeams : Set (ℝ × ℝ) :=
  {p | p.2 = -Real.pi ∨ p.2 = Real.pi}

/-- The angular seams have zero planar polar-coordinate area. -/
theorem costaPolarAngleSeams_null :
    (volume.prod volume) costaPolarAngleSeams = 0 := by
  have hS : MeasurableSet costaPolarAngleSeams := by
    exact
      (measurableSet_eq_fun continuous_snd.measurable measurable_const).union
        (measurableSet_eq_fun continuous_snd.measurable measurable_const)
  rw [MeasureTheory.Measure.measure_prod_null hS]
  apply Filter.Eventually.of_forall
  intro r
  change volume {a : ℝ | a = -Real.pi ∨ a = Real.pi} = 0
  apply le_antisymm
  · calc
      volume {a : ℝ | a = -Real.pi ∨ a = Real.pi} ≤
          volume {a : ℝ | a = -Real.pi} + volume {a : ℝ | a = Real.pi} :=
        measure_union_le _ _
      _ = 0 := by simp
  · exact bot_le

/-- The exact physical-hole polar preimage agrees almost everywhere with the
closed radial graph between the actual smooth frontier radius and the square
cell cap. Its hypotheses expose the actual geometric embeddedness input,
the positive hole scale, and the common small-scale regime. -/
theorem costaPhysicalHoleSaddlePolar_eq_smoothRadialGraph_ae
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (ε : ℝ), 0 < ε → ε < ε₀ →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ θ, radius (θ + 2 * Real.pi) = radius θ) ∧
          (∀ θ, radius θ ∈ Set.Ioo 0 costaEuclideanPositionSqRadialRadius ∧
            costaInvariantTorusSaddleScale
              (costaTorusProjection
                (omega + radius θ • costaPolarUnitDirection θ)) = ε ∧
            ‖costaEuclideanCover
              (omega + radius θ • costaPolarUnitDirection θ)‖ = ε) ∧
          (∀ (θ r : ℝ), θ ∈ Set.Ioo (-Real.pi) Real.pi → 0 < r →
            (r, θ) ∈ costaPolarPreimage
              (costaPlaneFundamentalCell (-(1 / 2 : ℝ))) →
            ((r, θ) ∈ costaPolarPreimage
                (costaSaddleCenteredTorusRegion
                  (costaPhysicalHoleDomain ε)) ↔ radius θ ≤ r)) ∧
          costaPolarPreimage
              (costaSaddleCenteredTorusRegion (costaPhysicalHoleDomain ε)) =ᵐ[volume.prod volume]
            costaPolarRadialGraphRegion radius costaSquarePolarRadius
              (-Real.pi) Real.pi := by
  obtain ⟨Rprofile, Rcell, ε₀, hRprofile, hRcell, hε₀, hRprofileRad,
      hRcellRad, hRprofileQuarter, hRcellQuarter, hprofile⟩ :=
    costaPhysicalHoleSaddlePolar_radialThreshold_eq_smoothProfile hHM
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall
  obtain ⟨radius, hradius, hradiusPeriod, hprofileData, hthreshold⟩ :=
    hprofile ε hε hεsmall
  let S : Set (ℝ × ℝ) := costaPolarPreimage
    (costaSaddleCenteredTorusRegion (costaPhysicalHoleDomain ε))
  let T : Set (ℝ × ℝ) := costaPolarRadialGraphRegion radius
    costaSquarePolarRadius (-Real.pi) Real.pi
  let A : Set (ℝ × ℝ) := costaPolarAngleSeams
  let G : Set (ℝ × ℝ) :=
    {p | p.1 = costaSquarePolarRadius p.2}
  have hmax : Continuous costaSquarePolarMax := by
    exact (Real.continuous_cos.abs).max (Real.continuous_sin.abs)
  have hcap : Continuous costaSquarePolarRadius := by
    apply continuous_const.div (continuous_const.mul hmax)
    intro θ
    have hM : 0 < costaSquarePolarMax θ := by
      linarith [costaSquarePolarMax_ge_half θ]
    exact ne_of_gt (mul_pos (by norm_num) hM)
  have hGnull : (volume.prod volume) G = 0 := by
    simpa [G] using costaPolarRadialGraph_functionGraph_null
      costaSquarePolarRadius hcap
  have hAnull : (volume.prod volume) A = 0 := by
    simpa [A] using costaPolarAngleSeams_null
  have hBadnull : (volume.prod volume) (A ∪ G) = 0 := by
    apply le_antisymm
    · calc
        _ ≤ (volume.prod volume) A + (volume.prod volume) G := measure_union_le _ _
        _ = 0 := by rw [hAnull, hGnull]; simp
    · exact bot_le
  have hDiff : {p | ¬ (p ∈ S ↔ p ∈ T)} ⊆ A ∪ G := by
    intro p hp
    by_contra hnotBad
    have hnotA : p ∉ A := fun h => hnotBad (Or.inl h)
    have hnotG : p ∉ G := fun h => hnotBad (Or.inr h)
    have hiff : p ∈ S ↔ p ∈ T := by
      constructor
      · intro hpS
        have hθ : p.2 ∈ Set.Ioo (-Real.pi) Real.pi := by
          have ht := hpS.1
          simpa only [Complex.polarCoord_target, Set.mem_prod] using ht.2
        have hr : 0 < p.1 := by
          have ht := hpS.1
          exact Set.mem_Ioi.mp
            ((show p.1 ∈ Set.Ioi (0 : ℝ) ∧
                p.2 ∈ Set.Ioo (-Real.pi) Real.pi by
              simpa only [Complex.polarCoord_target, Set.mem_prod] using ht).1)
        have hPolar := (costaPhysicalHoleSaddlePolar_mem_iff
          ε p.1 p.2 hr hθ).mp hpS
        have hCell : p ∈ costaPolarPreimage
            (costaPlaneFundamentalCell (-(1 / 2 : ℝ))) := by
          refine ⟨hpS.1, ?_⟩
          exact hpS.2.1
        have hrad := (hthreshold p.2 p.1 hθ hr hCell).mp hpS
        exact ⟨⟨hθ.1.le, hθ.2.le⟩, hrad, hPolar.1⟩
      · intro hpT
        rcases hpT with ⟨hθcc, hradLower, hradUpper⟩
        have hθ : p.2 ∈ Set.Ioo (-Real.pi) Real.pi := by
          constructor
          · by_contra hnot
            have heq : p.2 = -Real.pi := le_antisymm (le_of_not_gt hnot)
              hθcc.1
            exact hnotA (Or.inl heq)
          · by_contra hnot
            have heq : p.2 = Real.pi := le_antisymm hθcc.2
              (le_of_not_gt hnot)
            exact hnotA (Or.inr heq)
        have hrpos : 0 < p.1 :=
          lt_of_lt_of_le ((hprofileData p.2).1.1) hradLower
        have hradStrict : p.1 < costaSquarePolarRadius p.2 := by
          by_contra hnot
          have heq : p.1 = costaSquarePolarRadius p.2 :=
            le_antisymm hradUpper (le_of_not_gt hnot)
          exact hnotG heq
        have hMhalf : (1 / 2 : ℝ) ≤ costaSquarePolarMax p.2 :=
          costaSquarePolarMax_ge_half p.2
        have hMpos : 0 < costaSquarePolarMax p.2 := by linarith
        have hcapMul : costaSquarePolarRadius p.2 * costaSquarePolarMax p.2 =
            (1 / 2 : ℝ) := by
          rw [costaSquarePolarRadius]
          field_simp [ne_of_gt hMpos]
        have hcosAbs : |Real.cos p.2| ≤ costaSquarePolarMax p.2 := by
          exact le_max_left _ _
        have hsinAbs : |Real.sin p.2| ≤ costaSquarePolarMax p.2 := by
          exact le_max_right _ _
        have hcosBound : |p.1 * Real.cos p.2| < (1 / 2 : ℝ) := by
          rw [abs_mul, abs_of_pos hrpos]
          calc
            p.1 * |Real.cos p.2| ≤ p.1 * costaSquarePolarMax p.2 :=
              mul_le_mul_of_nonneg_left hcosAbs hrpos.le
            _ < costaSquarePolarRadius p.2 * costaSquarePolarMax p.2 :=
              mul_lt_mul_of_pos_right hradStrict hMpos
            _ = 1 / 2 := hcapMul
        have hsinBound : |p.1 * Real.sin p.2| < (1 / 2 : ℝ) := by
          rw [abs_mul, abs_of_pos hrpos]
          calc
            p.1 * |Real.sin p.2| ≤ p.1 * costaSquarePolarMax p.2 :=
              mul_le_mul_of_nonneg_left hsinAbs hrpos.le
            _ < costaSquarePolarRadius p.2 * costaSquarePolarMax p.2 :=
              mul_lt_mul_of_pos_right hradStrict hMpos
            _ = 1 / 2 := hcapMul
        have hcell : p ∈ costaPolarPreimage
            (costaPlaneFundamentalCell (-(1 / 2 : ℝ))) :=
          (costaSquarePolarFundamentalCell_mem_iff p.1 p.2 hrpos hθ).mpr
            ⟨hradUpper, (abs_lt.mp hcosBound).1, (abs_lt.mp hsinBound).1⟩
        exact (hthreshold p.2 p.1 hθ hrpos hcell).mpr hradLower
    exact hp hiff
  refine ⟨radius, hradius, hradiusPeriod, ?_, hthreshold, ?_⟩
  · intro θ
    exact ⟨⟨(hprofileData θ).1.1,
        (hprofileData θ).1.2.trans_le hRprofileRad⟩,
      (hprofileData θ).2.1, (hprofileData θ).2.2⟩
  · have hmem : ∀ᵐ p ∂(volume.prod volume), p ∈ S ↔ p ∈ T := by
      rw [MeasureTheory.ae_iff]
      exact measure_mono_null hDiff hBadnull
    filter_upwards [hmem] with p hp
    exact propext hp

/-- Transfer any scalar torus integral on the closed physical-hole carrier to
the exact polar radial graph, once its almost-everywhere identification with
the smooth frontier strip has been supplied. -/
theorem costaPhysicalHoleFlatAreaMeasure_integral_eq_radialGraph
    (ε : ℝ) (f : CostaParameterTorus → ℝ) (radius : ℝ → ℝ)
    (hpolarAE :
      costaPolarPreimage
          (costaSaddleCenteredTorusRegion (costaPhysicalHoleDomain ε)) =ᵐ[volume.prod volume]
        costaPolarRadialGraphRegion radius costaSquarePolarRadius
          (-Real.pi) Real.pi) :
    (∫ q : CostaPhysicalHoleCarrier ε, f q.val
        ∂costaPhysicalHoleFlatAreaMeasure ε) =
      ∫ p in costaPolarRadialGraphRegion radius costaSquarePolarRadius
          (-Real.pi) Real.pi,
        p.1 * f (costaTorusProjection
          (Complex.polarCoord.symm p + omega)) := by
  calc
    _ = ∫ p in costaPolarPreimage
          (costaSaddleCenteredTorusRegion (costaPhysicalHoleDomain ε)),
          p.1 * f (costaTorusProjection
            (Complex.polarCoord.symm p + omega)) := by
      simpa using costaPhysicalHoleFlatAreaMeasure_integral_eq_saddlePolar ε
        (fun q => f q)
    _ = _ := setIntegral_congr_set hpolarAE


/-- Carrier-valued data can be integrated directly in the radial chart. The
ambient extension is totalized by zero off the physical-hole domain, and the
subtype witness is kept explicit in the polar integrand. -/
theorem costaPhysicalHoleFlatAreaMeasure_integral_eq_radialGraph_carrierDatum
    (ε : ℝ) (f : CostaPhysicalHoleCarrier ε → ℝ) (radius : ℝ → ℝ)
    (hpolarAE :
      costaPolarPreimage
          (costaSaddleCenteredTorusRegion (costaPhysicalHoleDomain ε)) =ᵐ[volume.prod volume]
        costaPolarRadialGraphRegion radius costaSquarePolarRadius
          (-Real.pi) Real.pi) :
    (∫ q : CostaPhysicalHoleCarrier ε, f q
        ∂costaPhysicalHoleFlatAreaMeasure ε) =
      ∫ p in costaPolarRadialGraphRegion radius costaSquarePolarRadius
          (-Real.pi) Real.pi,
        p.1 * (if hq : costaTorusProjection
            (Complex.polarCoord.symm p + omega) ∈ costaPhysicalHoleDomain ε
          then f ⟨costaTorusProjection (Complex.polarCoord.symm p + omega), hq⟩
          else 0) := by
  let F : CostaParameterTorus → ℝ := fun q =>
    if hq : q ∈ costaPhysicalHoleDomain ε then f ⟨q, hq⟩ else 0
  have hF (q : CostaPhysicalHoleCarrier ε) : F q.val = f q := by
    simp [F, q.property]
  calc
    _ = ∫ q : CostaPhysicalHoleCarrier ε, F q.val
          ∂costaPhysicalHoleFlatAreaMeasure ε := by
      congr 1
      funext q
      exact (hF q).symm
    _ = _ := by
      simpa only [F] using
        costaPhysicalHoleFlatAreaMeasure_integral_eq_radialGraph
          ε F radius hpolarAE


/-- Extend a continuous carrier datum continuously to the ambient compact
torus, then express its canonical flat-area integral as one continuous polar
integrand on the exact radial graph. The extension is used only through the
physical-domain region; its values outside that region are irrelevant. -/
theorem costaPhysicalHoleFlatAreaMeasure_integral_eq_continuousPolarExtension
    (ε : ℝ) (f : CostaPhysicalHoleCarrier ε → ℝ) (hf : Continuous f)
    (radius : ℝ → ℝ) (hradius : Continuous radius)
    (hprofileNonneg : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ radius θ)
    (hpolarAE :
      costaPolarPreimage
          (costaSaddleCenteredTorusRegion (costaPhysicalHoleDomain ε)) =ᵐ[volume.prod volume]
        costaPolarRadialGraphRegion radius costaSquarePolarRadius
          (-Real.pi) Real.pi) :
    ∃ F : C(CostaParameterTorus, ℝ),
      F.comp ⟨Subtype.val, continuous_subtype_val⟩ = ⟨f, hf⟩ ∧
      (∫ q : CostaPhysicalHoleCarrier ε, f q
          ∂costaPhysicalHoleFlatAreaMeasure ε) =
        ∫ p in costaPolarRadialGraphRegion radius costaSquarePolarRadius
            (-Real.pi) Real.pi,
          p.1 * F (costaTorusProjection
            (Complex.polarCoord.symm p + omega)) ∧
      Integrable
        ((costaPolarRadialGraphRegion radius costaSquarePolarRadius
          (-Real.pi) Real.pi).indicator (fun p => p.1 * F
            (costaTorusProjection (Complex.polarCoord.symm p + omega))))
        (volume.prod volume) := by
  let fc : C(CostaPhysicalHoleCarrier ε, ℝ) := ⟨f, hf⟩
  obtain ⟨F, hF⟩ := fc.exists_extension
    (costaPhysicalHoleDomain_isClosed ε).isClosedEmbedding_subtypeVal
  have hFq (q : CostaPhysicalHoleCarrier ε) : F q.val = f q := by
    have h := congrArg (fun k : C(CostaPhysicalHoleCarrier ε, ℝ) => k q) hF
    simpa [fc] using h
  let S := costaPolarPreimage
    (costaSaddleCenteredTorusRegion (costaPhysicalHoleDomain ε))
  let T := costaPolarRadialGraphRegion radius costaSquarePolarRadius
    (-Real.pi) Real.pi
  have hmax : Continuous costaSquarePolarMax := by
    exact (Real.continuous_cos.abs).max (Real.continuous_sin.abs)
  have hcap : Continuous costaSquarePolarRadius := by
    apply continuous_const.div (continuous_const.mul hmax)
    intro θ
    have hM : 0 < costaSquarePolarMax θ := by
      linarith [costaSquarePolarMax_ge_half θ]
    exact ne_of_gt (mul_pos (by norm_num) hM)
  have hT : MeasurableSet T := by
    simpa [T] using costaPolarRadialGraphRegion_measurable radius
      costaSquarePolarRadius (-Real.pi) Real.pi hradius hcap
  have hpolarContinuous : Continuous
      (fun p : ℝ × ℝ => costaTorusProjection
        (Complex.polarCoord.symm p + omega)) := by
    have hpolarSymm : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
      have hformula : Continuous (fun p : ℝ × ℝ =>
          p.1 * (Real.cos p.2 + Real.sin p.2 * Complex.I)) := by fun_prop
      simpa only [Complex.polarCoord_symm_apply] using hformula
    exact (QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuous.comp
      (hpolarSymm.add_const omega)
  let g₀ : ℝ × ℝ → ℝ := fun p => p.1 *
    (if hq : costaTorusProjection
        (Complex.polarCoord.symm p + omega) ∈ costaPhysicalHoleDomain ε
      then f ⟨costaTorusProjection (Complex.polarCoord.symm p + omega), hq⟩ else 0)
  let g : ℝ × ℝ → ℝ := fun p => p.1 * F
    (costaTorusProjection (Complex.polarCoord.symm p + omega))
  have hmem : ∀ᵐ p ∂(volume.prod volume), p ∈ S ↔ p ∈ T := by
    rw [MeasureTheory.ae_iff]
    have hnull : (volume.prod volume) (S ∆ T) = 0 := by
      simpa [S, T] using (measure_symmDiff_eq_zero_iff.mpr hpolarAE)
    have hbad : (volume.prod volume) {p | ¬ (p ∈ S ↔ p ∈ T)} = 0 := by
      have hsets : {p | ¬ (p ∈ S ↔ p ∈ T)} = S ∆ T := by
        ext p
        simp [symmDiff_def]
        tauto
      rw [hsets]
      exact hnull
    exact hbad
  have hAE : T.indicator g₀ =ᵐ[volume.prod volume] T.indicator g := by
    filter_upwards [hmem] with p hp
    by_cases hpT : p ∈ T
    · have hpS : p ∈ S := hp.mpr hpT
      have hpRegion : Complex.polarCoord.symm p ∈
          costaSaddleCenteredTorusRegion (costaPhysicalHoleDomain ε) := by
        simpa [costaPolarPreimage] using hpS.2
      have hq : costaTorusProjection
          (Complex.polarCoord.symm p + omega) ∈ costaPhysicalHoleDomain ε :=
        hpRegion.2
      let q : CostaPhysicalHoleCarrier ε :=
        ⟨costaTorusProjection (Complex.polarCoord.symm p + omega), hq⟩
      have hcond : (if h : q.val ∈ costaPhysicalHoleDomain ε then
          f ⟨q.val, h⟩ else 0) = F q.val := by
        calc
          _ = f q := by rw [dite_eq_left q.property]
          _ = F q.val := (hFq q).symm
      have hpoint : g₀ p = g p := by
        dsimp [g₀, g, q]
        exact congrArg (fun x : ℝ => p.1 * x) hcond
      simp only [Set.indicator_of_mem hpT]
      exact hpoint
    · simp [Set.indicator_of_notMem hpT]
  have hInt₀ := costaPhysicalHoleCarrier_continuousDatum_radialGraph_integrable
    ε f hf radius hradius hprofileNonneg
  have hInt : Integrable (T.indicator g) (volume.prod volume) := by
    exact hInt₀.congr hAE
  have hradialIdentity :=
    costaPhysicalHoleFlatAreaMeasure_integral_eq_radialGraph_carrierDatum
      ε f radius hpolarAE
  refine ⟨F, hF, ?_, ?_⟩
  · calc
      _ = ∫ p in T, g₀ p := by simpa only [T, g₀] using hradialIdentity
      _ = ∫ p in T, g p := by
        rw [← integral_indicator hT, ← integral_indicator hT]
        exact integral_congr_ae hAE
      _ = _ := by simp [T, g]
  · simpa only [T, g] using hInt

/-- Split an integrable polar radial strip at the two fixed radii `R/2` and
`1/3`. The radial order and the exact graph integrability remain explicit;
the graph interfaces have zero product area by the generic split theorem. -/
theorem costa_integral_on_polarRadialGraph_split_at_Rhalf_and_third
    (a b : ℝ → ℝ) (lo hi R : ℝ) (g : ℝ × ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b)
    (horder : ∀ θ ∈ Set.Icc lo hi,
      a θ ≤ R / 2 ∧ R / 2 ≤ (1 / 3 : ℝ) ∧ (1 / 3 : ℝ) ≤ b θ)
    (hInt : Integrable
      ((costaPolarRadialGraphRegion a b lo hi).indicator g)
      (volume.prod volume)) :
    (∫ p in costaPolarRadialGraphRegion a b lo hi, g p) =
      (∫ p in costaPolarRadialGraphRegion a (fun _ => R / 2) lo hi, g p) +
        (∫ p in costaPolarRadialGraphRegion (fun _ => R / 2)
          (fun _ => (1 / 3 : ℝ)) lo hi, g p) +
        ∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ)) b lo hi,
          g p := by
  let middle : ℝ → ℝ := fun _ => R / 2
  let third : ℝ → ℝ := fun _ => (1 / 3 : ℝ)
  have hmiddle : Continuous middle := continuous_const
  have hthird : Continuous third := continuous_const
  have hfirstOrder : ∀ θ ∈ Set.Icc lo hi,
      a θ ≤ middle θ ∧ middle θ ≤ b θ := by
    intro θ hθ
    exact ⟨(horder θ hθ).1,
      ((horder θ hθ).2.1).trans ((horder θ hθ).2.2)⟩
  have hsecondOrder : ∀ θ ∈ Set.Icc lo hi,
      middle θ ≤ third θ ∧ third θ ≤ b θ := by
    intro θ hθ
    exact ⟨(horder θ hθ).2.1, (horder θ hθ).2.2⟩
  let U := costaPolarRadialGraphRegion middle b lo hi
  have hUmeas : MeasurableSet U := by
    simpa [U] using costaPolarRadialGraphRegion_measurable middle b lo hi
      hmiddle hb
  have hSmeas : MeasurableSet
      (costaPolarRadialGraphRegion a b lo hi) :=
    costaPolarRadialGraphRegion_measurable a b lo hi ha hb
  have hUS : U ⊆ costaPolarRadialGraphRegion a b lo hi := by
    intro p hp
    rcases hp with ⟨hpθ, hmid, hpb⟩
    exact ⟨hpθ, (hfirstOrder p.2 hpθ).1.trans hmid, hpb⟩
  have hOnS : IntegrableOn g
      (costaPolarRadialGraphRegion a b lo hi) (volume.prod volume) := by
    have hIndicator : IntegrableOn
        ((costaPolarRadialGraphRegion a b lo hi).indicator g)
        Set.univ (volume.prod volume) := by
      simpa [IntegrableOn] using hInt
    simpa only [Set.inter_univ] using
      (integrableOn_indicator_iff
        (s := costaPolarRadialGraphRegion a b lo hi) (t := Set.univ)
        (f := g) hSmeas.nullMeasurableSet).mp hIndicator
  have hOnU : IntegrableOn g U (volume.prod volume) := hOnS.mono_set hUS
  have hIntU : Integrable (U.indicator g) (volume.prod volume) := by
    have hOnUinter : IntegrableOn g (U ∩ Set.univ) (volume.prod volume) := by
      simpa only [Set.inter_univ] using hOnU
    have hOnUind : IntegrableOn (U.indicator g) Set.univ (volume.prod volume) :=
      (integrableOn_indicator_iff (s := U) (t := Set.univ) (f := g)
        hUmeas.nullMeasurableSet).mpr hOnUinter
    simpa [IntegrableOn] using hOnUind
  have hfirst := costa_integral_on_polarRadialGraph_split
    a middle b lo hi g ha hmiddle hb hfirstOrder hInt
  have hsecond := costa_integral_on_polarRadialGraph_split
    middle third b lo hi g hmiddle hthird hb hsecondOrder hIntU
  dsimp [middle, third, U] at hfirst hsecond ⊢
  rw [hfirst, hsecond]
  ring


/-- A continuous weighted polar integrand is integrable on every square-cap
strip whose angular interval is compact. The proof uses the actual square
cap bound `r ≤ 1`; the angular interval is retained in the containing compact
rectangle. -/
theorem costa_squareCapPolarStrip_weighted_integrable
    (lo hi : ℝ) (g : ℝ × ℝ → ℝ) (hg : Continuous g) :
    Integrable
      ((costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
        costaSquarePolarRadius lo hi).indicator (fun p => p.1 * g p))
      (volume.prod volume) := by
  let S := costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
    costaSquarePolarRadius lo hi
  let w : ℝ × ℝ → ℝ := fun p => p.1 * g p
  have hmax : Continuous costaSquarePolarMax := by
    exact (Real.continuous_cos.abs).max (Real.continuous_sin.abs)
  have hcap : Continuous costaSquarePolarRadius := by
    apply continuous_const.div (continuous_const.mul hmax)
    intro θ
    have hM : 0 < costaSquarePolarMax θ := by
      linarith [costaSquarePolarMax_ge_half θ]
    exact ne_of_gt (mul_pos (by norm_num) hM)
  have hcapLe : ∀ θ, costaSquarePolarRadius θ ≤ 1 := by
    intro θ
    have hhalf := costaSquarePolarMax_ge_half θ
    have hden : 1 ≤ 2 * costaSquarePolarMax θ := by linarith
    rw [costaSquarePolarRadius]
    simpa using one_div_le_one_div_of_le (by norm_num) hden
  have hS : MeasurableSet S := by
    simpa [S] using costaPolarRadialGraphRegion_measurable
      (fun _ => (1 / 3 : ℝ)) costaSquarePolarRadius lo hi continuous_const hcap
  have hSbox : S ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc lo hi := by
    intro p hp
    rcases hp with ⟨hθ, hlow, hupp⟩
    have hp0 : 0 ≤ p.1 := by linarith
    have hpcap : p.1 ≤ 1 := hupp.trans (hcapLe p.2)
    exact ⟨⟨hp0, hpcap⟩, hθ⟩
  have hbox : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc lo hi) :=
    isCompact_Icc.prod isCompact_Icc
  have hSfinite : (volume.prod volume) S ≠ ⊤ := by
    apply ne_of_lt
    exact lt_of_le_of_lt (measure_mono hSbox) hbox.measure_lt_top
  have hw : Continuous w := by
    exact continuous_fst.mul hg
  obtain ⟨C, hC⟩ := hbox.exists_bound_of_continuousOn (s :=
    Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc lo hi) hw.continuousOn.norm
  have hwOn : IntegrableOn w S (volume.prod volume) := by
    apply Measure.integrableOn_of_bounded hSfinite
      hw.measurable.aestronglyMeasurable (M := max C 0)
    filter_upwards [ae_restrict_mem hS] with p hp
    simpa using (hC p (hSbox hp)).trans (le_max_left C 0)
  have hwIndicator : Integrable (S.indicator w) (volume.prod volume) :=
    hwOn.integrable_indicator hS
  simpa [S, w] using hwIndicator

/-- The complete square-cap exterior strip splits exactly into its four
tangent-coordinate polar sectors. The integrand is assumed `2π`-periodic in
angle, which transfers the interval `[-π,π]` to the four charts spanning
`[-π/4,7π/4]`; shared angular edges have zero area. -/
theorem costa_integral_on_squareCapPolarStrip_eq_fourSectors
    (g : ℝ × ℝ → ℝ) (hg : Continuous g)
    (hperiod : ∀ r θ, g (r, θ + 2 * Real.pi) = g (r, θ)) :
    (∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
        costaSquarePolarRadius (-Real.pi) Real.pi, p.1 * g p) =
      (∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
          costaSquarePolarRadius
          (costaSquareCapSectorAngle (0 : Fin 4) (-1))
          (costaSquareCapSectorAngle (0 : Fin 4) 1), p.1 * g p) +
      (∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
          costaSquarePolarRadius
          (costaSquareCapSectorAngle (1 : Fin 4) (-1))
          (costaSquareCapSectorAngle (1 : Fin 4) 1), p.1 * g p) +
      (∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
          costaSquarePolarRadius
          (costaSquareCapSectorAngle (2 : Fin 4) (-1))
          (costaSquareCapSectorAngle (2 : Fin 4) 1), p.1 * g p) +
      ∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
          costaSquarePolarRadius
          (costaSquareCapSectorAngle (3 : Fin 4) (-1))
          (costaSquareCapSectorAngle (3 : Fin 4) 1), p.1 * g p := by
  let cap := costaSquarePolarRadius
  let H : ℝ → ℝ := fun θ =>
    ∫ r in Set.Icc (1 / 3 : ℝ) (cap θ), r * g (r, θ)
  have hmax : Continuous costaSquarePolarMax := by
    exact (Real.continuous_cos.abs).max (Real.continuous_sin.abs)
  have hcap : Continuous cap := by
    dsimp [cap]
    apply continuous_const.div (continuous_const.mul hmax)
    intro θ
    have hM : 0 < costaSquarePolarMax θ := by
      linarith [costaSquarePolarMax_ge_half θ]
    exact ne_of_gt (mul_pos (by norm_num) hM)
  have hcapLower : ∀ θ, (1 / 3 : ℝ) ≤ cap θ := by
    intro θ
    dsimp [cap]
    have h := costaSquarePolarRadius_lower θ
    linarith
  have hcapPeriod (θ : ℝ) : cap (θ + 2 * Real.pi) = cap θ := by
    simp [cap, costaSquarePolarRadius, costaSquarePolarMax,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  let radial : ℝ → unitInterval → ℝ := fun θ s =>
    1 / 3 + s.1 * (cap θ - 1 / 3)
  have hradial : Continuous (fun p : ℝ × unitInterval => radial p.1 p.2) := by
    exact continuous_const.add
      ((continuous_subtype_val.comp continuous_snd).mul
        ((hcap.comp continuous_fst).sub continuous_const))
  have hintegrand : Continuous
      (fun p : ℝ × unitInterval =>
        radial p.1 p.2 * g (radial p.1 p.2, p.1)) := by
    exact hradial.mul (hg.comp (hradial.prodMk continuous_fst))
  have hparamIntegral : Continuous (fun θ : ℝ =>
      ∫ s : unitInterval, radial θ s * g (radial θ s, θ)) := by
    have h := continuous_parametric_integral_of_continuous
      (μ := (volume : Measure unitInterval))
      (f := fun θ : ℝ => fun s : unitInterval =>
        radial θ s * g (radial θ s, θ)) hintegrand isCompact_univ
    simpa only [setIntegral_univ] using h
  have hH : Continuous H := by
    have hEq (θ : ℝ) : H θ = (cap θ - 1 / 3) *
        (∫ s : unitInterval, radial θ s * g (radial θ s, θ)) := by
      dsimp [H]
      rw [integral_Icc_eq_integral_Ioc]
      rw [← intervalIntegral.integral_of_le (hcapLower θ)]
      dsimp [radial]
      exact (costaArticle_unitInterval_affineIntegral_eq_intervalIntegral
        (1 / 3 : ℝ) (cap θ) (fun r => r * g (r, θ))).symm
    have hwidthCont : Continuous (fun θ : ℝ => cap θ - (1 / 3 : ℝ)) := by
      exact hcap.sub continuous_const
    have hcont := hwidthCont.mul hparamIntegral
    exact hcont.congr fun θ => (hEq θ).symm
  have hHperiod : Function.Periodic H (2 * Real.pi) := by
    intro θ
    dsimp [H]
    rw [hcapPeriod θ]
    apply setIntegral_congr_fun measurableSet_Icc
    intro r _
    change r * g (r, θ + 2 * Real.pi) = r * g (r, θ)
    rw [hperiod r θ]
  have hstrip (lo hi : ℝ) (hlohi : lo ≤ hi) :
      (∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
          cap lo hi, p.1 * g p) = ∫ θ in lo..hi, H θ := by
    have hInt := costa_squareCapPolarStrip_weighted_integrable lo hi g hg
    have hIter := costa_integral_on_polarRadialGraph_eq_iterated
      (fun _ => (1 / 3 : ℝ)) cap lo hi (fun p => p.1 * g p)
      continuous_const hcap hInt
    calc
      _ = ∫ θ in Set.Icc lo hi,
            ∫ r in Set.Icc (1 / 3 : ℝ) (cap θ), r * g (r, θ) := hIter
      _ = ∫ θ in Set.Icc lo hi, H θ := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro θ _
        rfl
      _ = ∫ θ in lo..hi, H θ := by
        rw [integral_Icc_eq_integral_Ioc]
        exact (intervalIntegral.integral_of_le hlohi).symm
  have hfullOrder : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hfull := hstrip (-Real.pi) Real.pi hfullOrder
  have hperiodShift := hHperiod.intervalIntegral_add_eq
    (-Real.pi / 4) (-Real.pi)
  have hshift : (∫ θ in (-Real.pi / 4)..(7 * Real.pi / 4), H θ) =
      ∫ θ in (-Real.pi)..Real.pi, H θ := by
    have hleft : -Real.pi / 4 + 2 * Real.pi = 7 * Real.pi / 4 := by ring
    have hright : -Real.pi + 2 * Real.pi = Real.pi := by ring
    simpa only [hleft, hright] using hperiodShift
  let a0 := costaSquareCapSectorAngle (0 : Fin 4) (-1)
  let b0 := costaSquareCapSectorAngle (0 : Fin 4) 1
  let a1 := costaSquareCapSectorAngle (1 : Fin 4) (-1)
  let b1 := costaSquareCapSectorAngle (1 : Fin 4) 1
  let a2 := costaSquareCapSectorAngle (2 : Fin 4) (-1)
  let b2 := costaSquareCapSectorAngle (2 : Fin 4) 1
  let a3 := costaSquareCapSectorAngle (3 : Fin 4) (-1)
  let b3 := costaSquareCapSectorAngle (3 : Fin 4) 1
  have hab0 : b0 = a1 := by
    simpa [b0, a1] using costaSquareCapSector_adjacentAngle (0 : Fin 3)
  have hab1 : b1 = a2 := by
    simpa [b1, a2] using costaSquareCapSector_adjacentAngle (1 : Fin 3)
  have hab2 : b2 = a3 := by
    simpa [b2, a3] using costaSquareCapSector_adjacentAngle (2 : Fin 3)
  have ha0 : a0 = -Real.pi / 4 := by
    norm_num [a0, costaSquareCapSectorAngle, Real.arctan_neg, Real.arctan_one]
    ring
  have hb3 : b3 = 7 * Real.pi / 4 := by
    norm_num [b3, costaSquareCapSectorAngle, Real.arctan_one]
    ring
  let T0 := ∫ θ in a0..b0, H θ
  let T1 := ∫ θ in a1..b1, H θ
  let T2 := ∫ θ in a2..b2, H θ
  let T3 := ∫ θ in a3..b3, H θ
  have hI (x y : ℝ) : IntervalIntegrable H volume x y := hH.intervalIntegrable x y
  have h01 : T0 + T1 = ∫ θ in a0..b1, H θ := by
    dsimp [T0, T1]
    rw [← hab0]
    exact intervalIntegral.integral_add_adjacent_intervals (hI a0 b0) (hI b0 b1)
  have h12 : T1 + T2 = ∫ θ in a1..b2, H θ := by
    dsimp [T1, T2]
    rw [← hab1]
    exact intervalIntegral.integral_add_adjacent_intervals (hI a1 b1) (hI b1 b2)
  have h23 : T2 + T3 = ∫ θ in a2..b3, H θ := by
    dsimp [T2, T3]
    rw [← hab2]
    exact intervalIntegral.integral_add_adjacent_intervals (hI a2 b2) (hI b2 b3)
  have h02 : (∫ θ in a0..b1, H θ) + T2 = ∫ θ in a0..b2, H θ := by
    dsimp [T2]
    rw [← hab1]
    exact intervalIntegral.integral_add_adjacent_intervals (hI a0 b1) (hI b1 b2)
  have h03 : (∫ θ in a0..b2, H θ) + T3 = ∫ θ in a0..b3, H θ := by
    dsimp [T3]
    rw [← hab2]
    exact intervalIntegral.integral_add_adjacent_intervals (hI a0 b2) (hI b2 b3)
  have hsum : (∫ θ in (-Real.pi / 4)..(7 * Real.pi / 4), H θ) =
      T0 + T1 + T2 + T3 := by
    rw [← ha0, ← hb3]
    calc
      _ = (∫ θ in a0..b2, H θ) + T3 := h03.symm
      _ = ((∫ θ in a0..b1, H θ) + T2) + T3 := by rw [h02]
      _ = ((T0 + T1) + T2) + T3 := by rw [h01]
      _ = T0 + T1 + T2 + T3 := by ring
  have hatan : Real.arctan (-1 : ℝ) < Real.arctan (1 : ℝ) := by
    rw [Real.arctan_neg, Real.arctan_one]
    nlinarith [Real.pi_pos]
  have hsectorOrder (j : Fin 4) :
      costaSquareCapSectorAngle j (-1) ≤ costaSquareCapSectorAngle j 1 := by
    unfold costaSquareCapSectorAngle
    nlinarith [hatan]
  have hT0 :
      (∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
        cap a0 b0, p.1 * g p) = T0 := by
    simpa [T0] using hstrip a0 b0 (hsectorOrder 0)
  have hT1 :
      (∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
        cap a1 b1, p.1 * g p) = T1 := by
    simpa [T1] using hstrip a1 b1 (hsectorOrder 1)
  have hT2 :
      (∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
        cap a2 b2, p.1 * g p) = T2 := by
    simpa [T2] using hstrip a2 b2 (hsectorOrder 2)
  have hT3 :
      (∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
        cap a3 b3, p.1 * g p) = T3 := by
    simpa [T3] using hstrip a3 b3 (hsectorOrder 3)
  calc
    _ = ∫ θ in (-Real.pi)..Real.pi, H θ := hfull
    _ = ∫ θ in (-Real.pi / 4)..(7 * Real.pi / 4), H θ := hshift.symm
    _ = T0 + T1 + T2 + T3 := hsum
    _ = _ := by rw [← hT0, ← hT1, ← hT2, ← hT3]


/-- On an actual physical-hole sector, the continuous carrier extension of the
article bulk density integrates to the existing tangent-chart divergence
bulk. The source is read on the genuine open lift throughout the sector; the
positive cutoff extension is required on the whole tangent parameter line. -/
theorem costaPhysicalHoleSquareSector_areaIntegral_eq_bulk
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (δ : ℝ) (hδ : 0 < δ)
    (j : Fin 4)
    (hDomain : ∀ t (s : unitInterval),
      omega + (1 / 3 + s.1 *
          (costaSquareCapSectorExtendedRadius δ t - 1 / 3)) •
        costaPolarUnitDirection (costaSquareCapSectorAngle j t) ∈
          costaPhysicalHoleInteriorLift ε)
    (F : C(CostaParameterTorus, ℝ))
    (hF : F.comp ⟨Subtype.val, continuous_subtype_val⟩ =
      ⟨costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v,
        costaPhysicalHoleCarrierPolarGreenBulkDensity_continuous hHM ε hε α u v⟩) :
    (∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
        costaSquarePolarRadius
        (costaSquareCapSectorAngle j (-1))
        (costaSquareCapSectorAngle j 1),
      p.1 * F (costaTorusProjection (Complex.polarCoord.symm p + omega))) =
      costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δ j := by
  let g : ℝ × ℝ → ℝ := fun p =>
    F (costaTorusProjection (Complex.polarCoord.symm p + omega))
  let upper : ℝ → ℝ := costaSquareCapSectorExtendedRadius δ
  let radial : ℝ → unitInterval → ℝ := fun t s =>
    1 / 3 + s.1 * (upper t - 1 / 3)
  let density : CostaPhysicalHoleCarrier ε → ℝ :=
    costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v
  let angle : ℝ → ℝ := costaSquareCapSectorAngle j
  have hg : Continuous g := by
    have hpolar : Continuous
        (fun p : ℝ × ℝ => costaTorusProjection
          (Complex.polarCoord.symm p + omega)) := by
      have hsymm : Continuous
          (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
        have hformula : Continuous (fun p : ℝ × ℝ =>
            p.1 * (Real.cos p.2 + Real.sin p.2 * Complex.I)) := by fun_prop
        simpa only [Complex.polarCoord_symm_apply] using hformula
      exact (QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuous.comp
        (hsymm.add_const omega)
    exact F.continuous.comp hpolar
  have hInt := costa_squareCapPolarStrip_weighted_integrable
    (costaSquareCapSectorAngle j (-1))
    (costaSquareCapSectorAngle j 1) g hg
  have harea := costa_integral_on_squarePolarSector_eq_tangentSector j g hg hInt
  have hbulk := costaPhysicalHoleSquareSectorBulk_eq_carrierDensityIntegral
    hHM ε hε α u v δ j hDomain
  have hFq (q : CostaPhysicalHoleCarrier ε) : F q.val = density q := by
    have h := congrArg
      (fun k : C(CostaPhysicalHoleCarrier ε, ℝ) => k q) hF
    simpa [density] using h
  have hvalue (t : ℝ) (s : unitInterval) :
      g (radial t s, angle t) = density
        (costaPhysicalHoleInteriorReading ε
          ⟨omega + radial t s • costaPolarUnitDirection (angle t), hDomain t s⟩) := by
    let q := costaPhysicalHoleInteriorReading ε
      ⟨omega + radial t s • costaPolarUnitDirection (angle t), hDomain t s⟩
    have hpoint : costaTorusProjection
        (Complex.polarCoord.symm (radial t s, angle t) + omega) = q.val := by
      apply congrArg costaTorusProjection
      rw [costaPolarCoord_symm_eq_smul]
      exact add_comm _ _
    calc
      _ = F q.val := by
        dsimp [g, angle]
        exact congrArg F hpoint
      _ = density q := hFq q
  rw [harea, hbulk]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (-1 : ℝ) 1 := by
    simpa only [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using ht
  have hupper : upper t = costaSquareCapSectorRadius t := by
    exact costaSquareCapSectorExtendedRadius_eq_sectorRadius δ t hδ ht'
  have hcap : costaSquarePolarRadius (angle t) = costaSquareCapSectorRadius t := by
    exact costaSquarePolarRadius_sectorAngle j t ht'
  have hAffine :
      (∫ r in (1 / 3 : ℝ)..costaSquareCapSectorRadius t,
        r * g (r, angle t)) =
        (upper t - 1 / 3) *
          (∫ s : unitInterval, radial t s * g (radial t s, angle t)) := by
    simpa [upper, radial, hupper] using
      (costaArticle_unitInterval_affineIntegral_eq_intervalIntegral
        (1 / 3 : ℝ) (upper t) (fun r => r * g (r, angle t))).symm
  have hDensityIntegral :
      (∫ s : unitInterval, radial t s * g (radial t s, angle t)) =
        ∫ s : unitInterval, radial t s *
          density (costaPhysicalHoleInteriorReading ε
            ⟨omega + radial t s • costaPolarUnitDirection (angle t), hDomain t s⟩) := by
    apply integral_congr_ae
    filter_upwards with s
    rw [hvalue t s]
  have hConstIntegral :
      (∫ s : unitInterval,
        deriv angle t * radial t s *
          density (costaPhysicalHoleInteriorReading ε
            ⟨omega + radial t s • costaPolarUnitDirection (angle t), hDomain t s⟩)) =
        deriv angle t *
          (∫ s : unitInterval, radial t s *
            density (costaPhysicalHoleInteriorReading ε
              ⟨omega + radial t s • costaPolarUnitDirection (angle t), hDomain t s⟩)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    ring
  change deriv angle t *
      (∫ r in (1 / 3 : ℝ)..costaSquareCapSectorRadius t,
        r * g (r, angle t)) =
    (upper t - 1 / 3) *
      (∫ s : unitInterval,
        deriv angle t * radial t s *
          density (costaPhysicalHoleInteriorReading ε
            ⟨omega + radial t s • costaPolarUnitDirection (angle t), hDomain t s⟩))
  calc
    _ = deriv angle t *
          ((upper t - 1 / 3) *
            (∫ s : unitInterval, radial t s *
              g (radial t s, angle t))) := by rw [hAffine]
    _ = (upper t - 1 / 3) *
          (deriv angle t *
            (∫ s : unitInterval, radial t s *
              density (costaPhysicalHoleInteriorReading ε
                ⟨omega + radial t s • costaPolarUnitDirection (angle t), hDomain t s⟩))) := by
          rw [hDensityIntegral]
          ring
    _ = (upper t - 1 / 3) *
          (∫ s : unitInterval,
            deriv angle t * radial t s *
              density (costaPhysicalHoleInteriorReading ε
                ⟨omega + radial t s • costaPolarUnitDirection (angle t), hDomain t s⟩)) := by
          rw [← hConstIntegral]

/-- A continuous angle-periodic weighted polar integrand on a moving radial
strip can be written on the compact unit square. The exact radial graphs and
their ordering are retained; the two `2π` changes of variables are explicit. -/
theorem costa_integral_on_periodicPolarRadialGraph_eq_unitInterval
    (a b : ℝ → ℝ) (g : ℝ × ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hg : Continuous g)
    (haPeriod : ∀ θ, a (θ + 2 * Real.pi) = a θ)
    (hbPeriod : ∀ θ, b (θ + 2 * Real.pi) = b θ)
    (hgPeriod : ∀ r θ, g (r, θ + 2 * Real.pi) = g (r, θ))
    (lower upper : ℝ)
    (horder : ∀ θ, lower ≤ a θ ∧ a θ ≤ b θ ∧ b θ ≤ upper) :
    (∫ p in costaPolarRadialGraphRegion a b (-Real.pi) Real.pi,
      p.1 * g p) =
      (2 * Real.pi) *
        (∫ t : unitInterval,
          (b (2 * Real.pi * t.1) - a (2 * Real.pi * t.1)) *
            (∫ s : unitInterval,
              (a (2 * Real.pi * t.1) + s.1 *
                (b (2 * Real.pi * t.1) - a (2 * Real.pi * t.1))) *
                g (a (2 * Real.pi * t.1) + s.1 *
                  (b (2 * Real.pi * t.1) - a (2 * Real.pi * t.1)),
                  2 * Real.pi * t.1))) := by
  let S := costaPolarRadialGraphRegion a b (-Real.pi) Real.pi
  let w : ℝ × ℝ → ℝ := fun p => p.1 * g p
  have hS : MeasurableSet S := by
    simpa [S] using costaPolarRadialGraphRegion_measurable a b
      (-Real.pi) Real.pi ha hb
  have hSbox : S ⊆ Set.Icc lower upper ×ˢ Set.Icc (-Real.pi) Real.pi := by
    intro p hp
    rcases hp with ⟨hθ, hlow, hupp⟩
    have hbnds := horder p.2
    exact ⟨⟨hbnds.1.trans hlow, hupp.trans hbnds.2.2⟩, hθ⟩
  have hbox : IsCompact (Set.Icc lower upper ×ˢ Set.Icc (-Real.pi) Real.pi) :=
    isCompact_Icc.prod isCompact_Icc
  have hSfinite : (volume.prod volume) S ≠ ⊤ := by
    apply ne_of_lt
    exact lt_of_le_of_lt (measure_mono hSbox) hbox.measure_lt_top
  have hw : Continuous w := continuous_fst.mul hg
  obtain ⟨C, hC⟩ := hbox.exists_bound_of_continuousOn
    (s := Set.Icc lower upper ×ˢ Set.Icc (-Real.pi) Real.pi)
    hw.continuousOn.norm
  have hwOn : IntegrableOn w S (volume.prod volume) := by
    apply Measure.integrableOn_of_bounded hSfinite
      hw.measurable.aestronglyMeasurable (M := max C 0)
    filter_upwards [ae_restrict_mem hS] with p hp
    simpa using (hC p (hSbox hp)).trans (le_max_left C 0)
  have hwInt : Integrable (S.indicator w) (volume.prod volume) :=
    hwOn.integrable_indicator hS
  have hIter := costa_integral_on_polarRadialGraph_eq_iterated
    a b (-Real.pi) Real.pi w ha hb (by simpa [S, w] using hwInt)
  let radial : ℝ → unitInterval → ℝ := fun θ s =>
    a θ + s.1 * (b θ - a θ)
  have hradial : Continuous (fun p : ℝ × unitInterval => radial p.1 p.2) := by
    exact (ha.comp continuous_fst).add
      ((continuous_subtype_val.comp continuous_snd).mul
        ((hb.comp continuous_fst).sub (ha.comp continuous_fst)))
  have hintegrand : Continuous
      (fun p : ℝ × unitInterval => radial p.1 p.2 * g (radial p.1 p.2, p.1)) := by
    exact hradial.mul (hg.comp (hradial.prodMk continuous_fst))
  have hparam : Continuous (fun θ : ℝ =>
      ∫ s : unitInterval, radial θ s * g (radial θ s, θ)) := by
    have h := continuous_parametric_integral_of_continuous
      (μ := (volume : Measure unitInterval))
      (f := fun θ : ℝ => fun s : unitInterval =>
        radial θ s * g (radial θ s, θ)) hintegrand isCompact_univ
    simpa only [setIntegral_univ] using h
  let H : ℝ → ℝ := fun θ =>
    (b θ - a θ) * (∫ s : unitInterval, radial θ s * g (radial θ s, θ))
  have hHcont : Continuous H := by
    dsimp [H]
    exact (hb.sub ha).mul hparam
  have hHperiod : Function.Periodic H (2 * Real.pi) := by
    intro θ
    dsimp [H, radial]
    rw [haPeriod θ, hbPeriod θ]
    congr 1
    apply integral_congr_ae
    filter_upwards with s
    rw [hgPeriod _ θ]
  have hfiber (θ : ℝ) :
      (∫ r in Set.Icc (a θ) (b θ), r * g (r, θ)) = H θ := by
    have hinterval :
        (∫ r in Set.Icc (a θ) (b θ), r * g (r, θ)) =
          ∫ r in (a θ)..(b θ), r * g (r, θ) := by
      calc
        _ = ∫ r in Set.Ioc (a θ) (b θ), r * g (r, θ) :=
          integral_Icc_eq_integral_Ioc
        _ = ∫ r in (a θ)..(b θ), r * g (r, θ) :=
          (intervalIntegral.integral_of_le (horder θ).2.1).symm
    calc
      _ = ∫ r in (a θ)..(b θ), r * g (r, θ) := hinterval
      _ = H θ := by
        dsimp [H, radial]
        exact (costaArticle_unitInterval_affineIntegral_eq_intervalIntegral
          (a θ) (b θ) (fun r => r * g (r, θ))).symm
  have hFubiniAngle :
      (∫ p in S, w p) = ∫ θ in Set.Icc (-Real.pi) Real.pi, H θ := by
    calc
      _ = ∫ θ in Set.Icc (-Real.pi) Real.pi,
            ∫ r in Set.Icc (a θ) (b θ), w (r, θ) := by
          simpa [S, w] using hIter
      _ = ∫ θ in Set.Icc (-Real.pi) Real.pi, H θ := by
          apply setIntegral_congr_fun measurableSet_Icc
          intro θ _
          simpa [w] using hfiber θ
  have hIccToInterval :
      (∫ θ in Set.Icc (-Real.pi) Real.pi, H θ) =
        ∫ θ in (-Real.pi)..Real.pi, H θ := by
    rw [integral_Icc_eq_integral_Ioc]
    exact (intervalIntegral.integral_of_le (by linarith [Real.pi_pos])).symm
  have hshift :
      (∫ θ in (-Real.pi)..Real.pi, H θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ := by
    have h := hHperiod.intervalIntegral_add_eq (-Real.pi) 0
    have hleft : -Real.pi + 2 * Real.pi = Real.pi := by ring
    simpa only [hleft, zero_add] using h
  have hunit := costaArticle_unitInterval_affineIntegral_eq_intervalIntegral
    (0 : ℝ) (2 * Real.pi) H
  calc
    _ = ∫ p in S, w p := by simp [S, w]
    _ = ∫ θ in Set.Icc (-Real.pi) Real.pi, H θ := hFubiniAngle
    _ = ∫ θ in (-Real.pi)..Real.pi, H θ := hIccToInterval
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ := hshift
    _ = (2 * Real.pi) *
          (∫ t : unitInterval, H (2 * Real.pi * t.1)) := by
          dsimp [H] at hunit ⊢
          simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using hunit.symm

/-- The exact closed annulus area integral of a continuous extension of the
carrier density equals the actual open-lift carrier-density integral on the
annulus. The all-points interior witness is explicit. -/
theorem costaPhysicalHoleFlatAreaMeasure_annulus_eq_carrierDensity
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (R : ℝ) (hRpos : 0 < R) (hRquarter : R ≤ 1 / 4)
    (hDomain : ∀ θ (s : unitInterval),
      omega + (R / 2 + s.1 * (1 / 3 - R / 2)) •
        costaPolarUnitDirection θ ∈ costaPhysicalHoleInteriorLift ε)
    (F : C(CostaParameterTorus, ℝ))
    (hF : F.comp ⟨Subtype.val, continuous_subtype_val⟩ =
      ⟨costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v,
        costaPhysicalHoleCarrierPolarGreenBulkDensity_continuous hHM ε hε α u v⟩) :
    (∫ p in costaPolarRadialGraphRegion (fun _ => (R / 2))
        (fun _ => (1 / 3 : ℝ)) (-Real.pi) Real.pi,
      p.1 * F (costaTorusProjection (Complex.polarCoord.symm p + omega))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((1 / 3 : ℝ) - R / 2) *
          (∫ s : unitInterval,
            (R / 2 + s.1 * ((1 / 3 : ℝ) - R / 2)) *
              costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v
                (costaPhysicalHoleInteriorReading ε
                  ⟨omega + (R / 2 + s.1 * ((1 / 3 : ℝ) - R / 2)) •
                    costaPolarUnitDirection θ, hDomain θ s⟩)) := by
  let g : ℝ × ℝ → ℝ := fun p =>
    F (costaTorusProjection (Complex.polarCoord.symm p + omega))
  let radial : ℝ → unitInterval → ℝ := fun θ s =>
    R / 2 + s.1 * ((1 / 3 : ℝ) - R / 2)
  let density : CostaPhysicalHoleCarrier ε → ℝ :=
    costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v
  let H : ℝ → ℝ := fun θ =>
    ((1 / 3 : ℝ) - R / 2) *
      (∫ s : unitInterval,
        radial θ s * density
          (costaPhysicalHoleInteriorReading ε
            ⟨omega + radial θ s • costaPolarUnitDirection θ, hDomain θ s⟩))
  have hpolar : Continuous
      (fun p : ℝ × ℝ => costaTorusProjection
        (Complex.polarCoord.symm p + omega)) := by
    have hsymm : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
      have hformula : Continuous (fun p : ℝ × ℝ =>
          p.1 * (Real.cos p.2 + Real.sin p.2 * Complex.I)) := by fun_prop
      simpa only [Complex.polarCoord_symm_apply] using hformula
    exact (QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuous.comp
      (hsymm.add_const omega)
  have hg : Continuous g := F.continuous.comp hpolar
  have hgPeriod : ∀ r θ, g (r, θ + 2 * Real.pi) = g (r, θ) := by
    intro r θ
    dsimp [g]
    have hpolarShift : Complex.polarCoord.symm (r, θ + 2 * Real.pi) =
        Complex.polarCoord.symm (r, θ) := by
      rw [Complex.polarCoord_symm_apply, Complex.polarCoord_symm_apply]
      simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [hpolarShift]
  have horder : ∀ θ : ℝ, (0 : ℝ) ≤ R / 2 ∧ R / 2 ≤ (1 / 3 : ℝ) ∧
      (1 / 3 : ℝ) ≤ (1 / 3 : ℝ) := by
    intro θ
    constructor
    · positivity
    constructor
    · linarith
    · norm_num
  have hstrip := costa_integral_on_periodicPolarRadialGraph_eq_unitInterval
    (fun _ => R / 2) (fun _ => (1 / 3 : ℝ)) g
    continuous_const continuous_const hg
    (by intro θ; simp) (by intro θ; simp) hgPeriod
    (0 : ℝ) (1 / 3 : ℝ) horder
  have hFq (q : CostaPhysicalHoleCarrier ε) :
      F q.val = density q := by
    have h := congrArg
      (fun k : C(CostaPhysicalHoleCarrier ε, ℝ) => k q) hF
    simpa [density] using h
  have hvalue (θ : ℝ) (s : unitInterval) :
      g (radial θ s, θ) = density
        (costaPhysicalHoleInteriorReading ε
          ⟨omega + radial θ s • costaPolarUnitDirection θ, hDomain θ s⟩) := by
    let q := costaPhysicalHoleInteriorReading ε
      ⟨omega + radial θ s • costaPolarUnitDirection θ, hDomain θ s⟩
    have hpoint : costaTorusProjection
        (Complex.polarCoord.symm (radial θ s, θ) + omega) = q.val := by
      apply congrArg costaTorusProjection
      rw [costaPolarCoord_symm_eq_smul]
      exact add_comm _ _
    calc
      _ = F q.val := by dsimp [g]; exact congrArg F hpoint
      _ = density q := hFq q
  have hunit :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), H θ) =
        (2 * Real.pi) * (∫ t : unitInterval, H (2 * Real.pi * t.1)) := by
    have h := costaArticle_unitInterval_affineIntegral_eq_intervalIntegral
      (0 : ℝ) (2 * Real.pi) H
    have h' := h.symm
    calc
      _ = (2 * Real.pi) *
          (∫ t : unitInterval, H (0 + t.1 * (2 * Real.pi - 0))) := by
            simpa only [sub_zero] using h'
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards with t
        congr 1
        ring
  calc
    _ = (2 * Real.pi) *
          (∫ t : unitInterval,
            ((1 / 3 : ℝ) - R / 2) *
              (∫ s : unitInterval,
                radial (2 * Real.pi * t.1) s *
                  g (radial (2 * Real.pi * t.1) s, 2 * Real.pi * t.1))) := by
          simpa [g, radial] using hstrip
    _ = (2 * Real.pi) * (∫ t : unitInterval, H (2 * Real.pi * t.1)) := by
          apply congrArg
          apply integral_congr_ae
          filter_upwards with t
          congr 2
          funext s
          rw [hvalue (2 * Real.pi * t.1) s]
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ := hunit.symm

/-- The exact frontier-collar area integral is the continuous carrier-density
integral on the same compact square chart used by the article's collar
balance. The chart's radius and carrier projection are retained explicitly. -/
theorem costaPhysicalHoleFlatAreaMeasure_collar_eq_carrierDensity
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (R : ℝ) (radius : ℝ → ℝ)
    (hradius : Continuous radius)
    (hradiusPeriod : ∀ θ, radius (θ + 2 * Real.pi) = radius θ)
    (hprofile : ∀ θ, 0 < radius θ)
    (houter : ∀ θ, radius θ < R / 2)
    (q : unitInterval × unitInterval → CostaPhysicalHoleCarrier ε)
    (hqval : ∀ p,
      (q p).val = costaTorusProjection
        (omega + costaPhysicalHolePolarTraceRadius radius (fun _ => R) p •
          costaPolarUnitDirection (costaPhysicalHolePolarTraceAngle p)))
    (F : C(CostaParameterTorus, ℝ))
    (hF : F.comp ⟨Subtype.val, continuous_subtype_val⟩ =
      ⟨costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v,
        costaPhysicalHoleCarrierPolarGreenBulkDensity_continuous hHM ε hε α u v⟩) :
    (∫ p in costaPolarRadialGraphRegion radius (fun _ => R / 2)
        (-Real.pi) Real.pi,
      p.1 * F (costaTorusProjection (Complex.polarCoord.symm p + omega))) =
      (2 * Real.pi) *
        (∫ t : unitInterval, ∫ s : unitInterval,
          (R / 2 - radius (costaPhysicalHolePolarTraceAngle (t, s))) *
            costaPhysicalHolePolarTraceRadius radius (fun _ => R) (t, s) *
            costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v
              (q (t, s))) := by
  let g : ℝ × ℝ → ℝ := fun p =>
    F (costaTorusProjection (Complex.polarCoord.symm p + omega))
  let angle : unitInterval → ℝ := fun t => 2 * Real.pi * t.1
  let radial : ℝ → unitInterval → ℝ := fun θ s =>
    radius θ + s.1 * (R / 2 - radius θ)
  let density : CostaPhysicalHoleCarrier ε → ℝ :=
    costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v
  have hpolar : Continuous
      (fun p : ℝ × ℝ => costaTorusProjection
        (Complex.polarCoord.symm p + omega)) := by
    have hsymm : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
      have hformula : Continuous (fun p : ℝ × ℝ =>
          p.1 * (Real.cos p.2 + Real.sin p.2 * Complex.I)) := by fun_prop
      simpa only [Complex.polarCoord_symm_apply] using hformula
    exact (QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuous.comp
      (hsymm.add_const omega)
  have hg : Continuous g := F.continuous.comp hpolar
  have hgPeriod : ∀ r θ, g (r, θ + 2 * Real.pi) = g (r, θ) := by
    intro r θ
    dsimp [g]
    have hpolarShift : Complex.polarCoord.symm (r, θ + 2 * Real.pi) =
        Complex.polarCoord.symm (r, θ) := by
      rw [Complex.polarCoord_symm_apply, Complex.polarCoord_symm_apply]
      simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [hpolarShift]
  have horder : ∀ θ : ℝ, (0 : ℝ) ≤ radius θ ∧
      radius θ ≤ R / 2 ∧ R / 2 ≤ R / 2 := by
    intro θ
    exact ⟨(hprofile θ).le, (houter θ).le, le_rfl⟩
  have hstrip := costa_integral_on_periodicPolarRadialGraph_eq_unitInterval
    radius (fun _ => R / 2) g hradius continuous_const hg
    hradiusPeriod (by intro θ; rfl) hgPeriod
    (0 : ℝ) (R / 2) horder
  have hFq (x : CostaPhysicalHoleCarrier ε) :
      F x.val = density x := by
    have h := congrArg
      (fun k : C(CostaPhysicalHoleCarrier ε, ℝ) => k x) hF
    simpa [density] using h
  have htraceRadius (t s : unitInterval) :
      radial (angle t) s =
        costaPhysicalHolePolarTraceRadius radius (fun _ => R) (t, s) := by
    simp [radial, angle, costaPhysicalHolePolarTraceRadius,
      costaPhysicalHolePolarTraceAngle]
  have hvalue (t s : unitInterval) :
      g (radial (angle t) s, angle t) = density (q (t, s)) := by
    have hpoint : costaTorusProjection
        (Complex.polarCoord.symm (radial (angle t) s, angle t) + omega) =
          (q (t, s)).val := by
      have hpolarPoint : costaTorusProjection
          (Complex.polarCoord.symm (radial (angle t) s, angle t) + omega) =
            costaTorusProjection
              (omega + radial (angle t) s • costaPolarUnitDirection (angle t)) := by
        apply congrArg costaTorusProjection
        rw [costaPolarCoord_symm_eq_smul]
        exact add_comm _ _
      calc
        _ = costaTorusProjection
              (omega + radial (angle t) s • costaPolarUnitDirection (angle t)) :=
            hpolarPoint
        _ = (q (t, s)).val := by
          simpa [htraceRadius, angle, costaPhysicalHolePolarTraceAngle] using
            (hqval (t, s)).symm
    calc
      _ = F (q (t, s)).val := by dsimp [g]; exact congrArg F hpoint
      _ = density (q (t, s)) := hFq (q (t, s))
  calc
    _ = (2 * Real.pi) *
          (∫ t : unitInterval,
            (R / 2 - radius (2 * Real.pi * t.1)) *
              (∫ s : unitInterval,
                (radius (2 * Real.pi * t.1) +
                    s.1 * (R / 2 - radius (2 * Real.pi * t.1))) *
                  g (radius (2 * Real.pi * t.1) +
                    s.1 * (R / 2 - radius (2 * Real.pi * t.1)),
                    2 * Real.pi * t.1))) := by
          simpa [g, radial, angle] using hstrip
    _ = (2 * Real.pi) *
          (∫ t : unitInterval, ∫ s : unitInterval,
            (R / 2 - radius (costaPhysicalHolePolarTraceAngle (t, s))) *
              costaPhysicalHolePolarTraceRadius radius (fun _ => R) (t, s) *
              density (q (t, s))) := by
          congr 1
          apply integral_congr_ae
          filter_upwards with t
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with s
          have hangle : costaPhysicalHolePolarTraceAngle (t, s) = angle t := rfl
          rw [hangle, ← htraceRadius t s, ← hvalue t s]
          ring

/-- With a specified true polar profile and an explicit `R`, the actual
carrier area integral splits into the collar, annulus, and the four exact
square-cap sectors. This adapter lets a geometric balance and the area chart
share the same `R` and frontier instead of relying on separate existential
choices. -/
theorem costaPhysicalHoleFlatAreaMeasure_integral_eq_joinRadialSectors
    (ε : ℝ) (f : CostaPhysicalHoleCarrier ε → ℝ) (hf : Continuous f)
    (radius : ℝ → ℝ) (hradius : Continuous radius)
    (hprofileNonneg : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ radius θ)
    (hpolarAE :
      costaPolarPreimage
          (costaSaddleCenteredTorusRegion (costaPhysicalHoleDomain ε)) =ᵐ[volume.prod volume]
        costaPolarRadialGraphRegion radius costaSquarePolarRadius
          (-Real.pi) Real.pi)
    (R : ℝ) (hRquarter : R ≤ 1 / 4)
    (hprofileOuter : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, radius θ ≤ R / 2) :
    ∃ F : C(CostaParameterTorus, ℝ),
      F.comp ⟨Subtype.val, continuous_subtype_val⟩ = ⟨f, hf⟩ ∧
      (∫ q : CostaPhysicalHoleCarrier ε, f q
          ∂costaPhysicalHoleFlatAreaMeasure ε) =
        (∫ p in costaPolarRadialGraphRegion radius
            (fun _ => R / 2) (-Real.pi) Real.pi,
          p.1 * F (costaTorusProjection
            (Complex.polarCoord.symm p + omega))) +
        (∫ p in costaPolarRadialGraphRegion (fun _ => R / 2)
            (fun _ => (1 / 3 : ℝ)) (-Real.pi) Real.pi,
          p.1 * F (costaTorusProjection
            (Complex.polarCoord.symm p + omega))) +
        (∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
            costaSquarePolarRadius
            (costaSquareCapSectorAngle (0 : Fin 4) (-1))
            (costaSquareCapSectorAngle (0 : Fin 4) 1),
          p.1 * F (costaTorusProjection
            (Complex.polarCoord.symm p + omega))) +
        (∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
            costaSquarePolarRadius
            (costaSquareCapSectorAngle (1 : Fin 4) (-1))
            (costaSquareCapSectorAngle (1 : Fin 4) 1),
          p.1 * F (costaTorusProjection
            (Complex.polarCoord.symm p + omega))) +
        (∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
            costaSquarePolarRadius
            (costaSquareCapSectorAngle (2 : Fin 4) (-1))
            (costaSquareCapSectorAngle (2 : Fin 4) 1),
          p.1 * F (costaTorusProjection
            (Complex.polarCoord.symm p + omega))) +
        ∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
            costaSquarePolarRadius
            (costaSquareCapSectorAngle (3 : Fin 4) (-1))
            (costaSquareCapSectorAngle (3 : Fin 4) 1),
          p.1 * F (costaTorusProjection
            (Complex.polarCoord.symm p + omega)) := by
  obtain ⟨F, hF, hIntegral, hInt⟩ :=
    costaPhysicalHoleFlatAreaMeasure_integral_eq_continuousPolarExtension
      ε f hf radius hradius hprofileNonneg hpolarAE
  let g : ℝ × ℝ → ℝ := fun p =>
    p.1 * F (costaTorusProjection (Complex.polarCoord.symm p + omega))
  have hmax : Continuous costaSquarePolarMax := by
    exact (Real.continuous_cos.abs).max (Real.continuous_sin.abs)
  have hcap : Continuous costaSquarePolarRadius := by
    apply continuous_const.div (continuous_const.mul hmax)
    intro θ
    have hM : 0 < costaSquarePolarMax θ := by
      linarith [costaSquarePolarMax_ge_half θ]
    exact ne_of_gt (mul_pos (by norm_num) hM)
  have horder : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      radius θ ≤ R / 2 ∧ R / 2 ≤ (1 / 3 : ℝ) ∧
        (1 / 3 : ℝ) ≤ costaSquarePolarRadius θ := by
    intro θ hθ
    refine ⟨hprofileOuter θ hθ, ?_, ?_⟩
    · have h := hRquarter
      norm_num at h ⊢
      linarith
    · have hcapLower := costaSquarePolarRadius_lower θ
      norm_num at hcapLower ⊢
      linarith
  have hsplit := costa_integral_on_polarRadialGraph_split_at_Rhalf_and_third
    radius costaSquarePolarRadius (-Real.pi) Real.pi R g hradius hcap horder
    (by simpa only [g] using hInt)
  have hpolarContinuous : Continuous
      (fun p : ℝ × ℝ => costaTorusProjection
        (Complex.polarCoord.symm p + omega)) := by
    have hpolarSymm : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
      have hformula : Continuous (fun p : ℝ × ℝ =>
          p.1 * (Real.cos p.2 + Real.sin p.2 * Complex.I)) := by fun_prop
      simpa only [Complex.polarCoord_symm_apply] using hformula
    exact (QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuous.comp
      (hpolarSymm.add_const omega)
  let g₀ : ℝ × ℝ → ℝ := fun p =>
    F (costaTorusProjection (Complex.polarCoord.symm p + omega))
  have hg₀ : Continuous g₀ := F.continuous.comp hpolarContinuous
  have hperiod : ∀ r θ, g₀ (r, θ + 2 * Real.pi) = g₀ (r, θ) := by
    intro r θ
    dsimp [g₀]
    rw [Complex.polarCoord_symm_apply, Complex.polarCoord_symm_apply]
    simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hsectors := costa_integral_on_squareCapPolarStrip_eq_fourSectors
    g₀ hg₀ hperiod
  have hsector :
      (∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
          costaSquarePolarRadius (-Real.pi) Real.pi,
        g p) =
        (∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
            costaSquarePolarRadius
            (costaSquareCapSectorAngle (0 : Fin 4) (-1))
            (costaSquareCapSectorAngle (0 : Fin 4) 1), g p) +
        (∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
            costaSquarePolarRadius
            (costaSquareCapSectorAngle (1 : Fin 4) (-1))
            (costaSquareCapSectorAngle (1 : Fin 4) 1), g p) +
        (∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
            costaSquarePolarRadius
            (costaSquareCapSectorAngle (2 : Fin 4) (-1))
            (costaSquareCapSectorAngle (2 : Fin 4) 1), g p) +
        ∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
            costaSquarePolarRadius
            (costaSquareCapSectorAngle (3 : Fin 4) (-1))
            (costaSquareCapSectorAngle (3 : Fin 4) 1), g p := by
    simpa only [g, g₀] using hsectors
  refine ⟨F, hF, ?_⟩
  calc
    _ = ∫ p in costaPolarRadialGraphRegion radius costaSquarePolarRadius
          (-Real.pi) Real.pi, g p := hIntegral
    _ = (∫ p in costaPolarRadialGraphRegion radius
            (fun _ => R / 2) (-Real.pi) Real.pi, g p) +
        (∫ p in costaPolarRadialGraphRegion (fun _ => R / 2)
            (fun _ => (1 / 3 : ℝ)) (-Real.pi) Real.pi, g p) +
        ∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
          costaSquarePolarRadius (-Real.pi) Real.pi, g p := by
      simpa only [g] using hsplit
    _ = _ := by rw [hsector]; ring


end SteklovLean.Costa
