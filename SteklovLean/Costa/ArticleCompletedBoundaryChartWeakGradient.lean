module

public import Mathlib.MeasureTheory.Function.Holder
public import SteklovLean.Costa.ArticleBoundaryChartWeakGradient
public import SteklovLean.Costa.BoundaryChartLpPullback
public import SteklovLean.WeakDerivativeLimits

@[expose] public section

/-! The completed value and unit-direction gradients already have bounded
L² readings on actual Costa boundary boxes. This module combines those
readings with the derivative of the inverse chart and closes the source weak
identity in the energy completion. -/

noncomputable section
set_option linter.style.haveILetI false
set_option maxHeartbeats 4000000

namespace SteklovLean.Costa

open MeasureTheory Set Filter
open SteklovLean.WeakDeriv
open SteklovLean.WeakDerivativeLimits
open scoped ContDiff NNReal Topology

/-- A compact-local weak derivative proved using an ambient measure restricted
to a measurable chart remains a weak derivative for the ambient measure when
all test functions stay inside that chart. The local L² slots are transferred
through the exact iterated-restriction identity. -/
theorem costaWeakLineDerivative_of_restrictedMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {f g : E → ℝ} {v : E} {U K : Set E}
    (hK : MeasurableSet K) (hUK : U ⊆ K)
    (H : HasWeakLineDerivAtOnLocallyL2 (μ.restrict K) f g v U) :
    HasWeakLineDerivAtOnLocallyL2 μ f g v U := by
  refine ⟨?_, ?_⟩
  · intro φ hφ hφc hφU
    rw [← integral_restrict_eq_integral_of_tsupport_subset hK
        ((tsupport_mul_subset_right.trans
          (EuclideanClosable.tsupport_fderiv_apply_subset v)).trans
          (hφU.trans hUK)),
      ← integral_restrict_eq_integral_of_tsupport_subset hK
        (tsupport_mul_subset_right.trans (hφU.trans hUK))]
    exact H.1 φ hφ hφc hφU
  · intro L hL hLU
    have h := H.2 L hL hLU
    rw [Measure.restrict_restrict_of_subset (hLU.trans hUK)] at h
    exact h

/-- The coordinate derivative reading assembled from the completed physical
gradient in the two flat complex-coordinate directions. -/
def costaArticlePhysicalHoleCompletedBoundaryChartGradientReading
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (r : ℝ) (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (ψ : (ℝ × ℝ) → ℂ)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε)
    (v : ℝ × ℝ)
    (U₀ : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) :
    (ℝ × ℝ) → ℝ := fun y =>
      (fderiv ℝ ψ y v).re *
        costaBoundaryCoordinateBoxCarrierReading d ε r hchartDomain
          (costaArticlePhysicalHoleCompletedGradientDirectionL2
            hHM ε hε ha hn α 1 (by norm_num) U₀) y +
      (fderiv ℝ ψ y v).im *
        costaBoundaryCoordinateBoxCarrierReading d ε r hchartDomain
          (costaArticlePhysicalHoleCompletedGradientDirectionL2
            hHM ε hε ha hn α Complex.I (by simp) U₀) y

/-- The literal chart reading of a continuous physical-carrier function,
extended by zero off the coordinate box. -/
noncomputable def costaBoundaryCoordinateBoxContinuousReading
    (ε r : ℝ)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε)
    (F : C(CostaPhysicalHoleCarrier ε, ℝ)) : (ℝ × ℝ) → ℝ := by
  classical
  exact fun y => if hy : y ∈ costaBoundaryCoordinateBox ε r then
    F ⟨d.symm y, hchartDomain ⟨y, hy, rfl⟩⟩ else 0

theorem costaBoundaryCoordinateBoxCarrierReading_ae_eq_continuous
    (ε r : ℝ)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hVopen : IsOpen V) (hVtarget : V ⊆ d.target)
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
    (f : Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε))
    (F : C(CostaPhysicalHoleCarrier ε, ℝ))
    (hf : (f : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[
      costaPhysicalHoleFlatAreaMeasure ε] (fun q => F q)) :
    costaBoundaryCoordinateBoxCarrierReading d ε r hchartDomain f =ᵐ[
      (volume : Measure (ℝ × ℝ)).restrict (costaBoundaryCoordinateBox ε r)]
      costaBoundaryCoordinateBoxContinuousReading ε r d hchartDomain F := by
  classical
  let B := costaBoundaryCoordinateBox ε r
  let U := d.symm '' B
  have hBopen : IsOpen B := costaBoundaryCoordinateBox_isOpen ε r
  have hBmeas : MeasurableSet B := hBopen.measurableSet
  have hUopen : IsOpen U := by
    apply d.isOpen_image_symm_of_subset_target hBopen
    exact hboxV.trans hVtarget
  let s := costaPhysicalHoleFlatAreaMeasure_chartSection ε U hUopen
    hchartDomain q₀ hq₀
  have hsection := costaPhysicalHoleFlatAreaMeasure_chartSection_measurePreserving
    ε U hUopen hchartDomain q₀ hq₀
  have hfRestrict : (f : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[
      (costaPhysicalHoleFlatAreaMeasure ε).restrict
        (Subtype.val ⁻¹' U)] (fun q => F q) :=
    ae_restrict_of_ae hf
  have hsectionAE : (fun q => f (s q)) =ᵐ[costaTorusHaarProbability.restrict U]
      (fun q => F (s q)) :=
    hsection.quasiMeasurePreserving.ae_eq_comp hfRestrict
  have hqmp := costaBoundaryCoordinateBox_quasiMeasurePreserving
    d ε r V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ hprojection
    hbilip hψball hjac
  let τ := costaBoundaryCoordinateBoxTorusReading d ε r
  have hpull := Measure.QuasiMeasurePreserving.ae_eq_comp hqmp hsectionAE
  filter_upwards [hpull, ae_restrict_mem hBmeas] with y hpull_y hy
  have hτ : τ y = d.symm y := by
    simp [τ, costaBoundaryCoordinateBoxTorusReading, hy]
  have hτU : d.symm y ∈ U := ⟨y, hy, rfl⟩
  have hs : s (τ y) =
      ⟨d.symm y, hchartDomain ⟨y, hy, rfl⟩⟩ := by
    apply Subtype.ext
    simp [s, costaPhysicalHoleFlatAreaMeasure_chartSection, hτ, hτU]
  have hpull_y' : f (s (τ y)) = F (s (τ y)) := by
    simpa only [Function.comp_apply] using hpull_y
  calc
    costaBoundaryCoordinateBoxCarrierReading d ε r hchartDomain f y =
        f ⟨d.symm y, hchartDomain ⟨y, hy, rfl⟩⟩ := by
          simp [costaBoundaryCoordinateBoxCarrierReading, hy]
    _ = f (s (τ y)) := by rw [hs]
    _ = F (s (τ y)) := hpull_y'
    _ = costaBoundaryCoordinateBoxContinuousReading ε r d hchartDomain F y := by
      simp [costaBoundaryCoordinateBoxContinuousReading, hy, hs]

theorem costaBoundaryCoordinateBoxContinuousReading_ae_eq_lift
    (ε r : ℝ)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hVtarget : V ⊆ d.target)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε)
    (F : C(CostaPhysicalHoleCarrier ε, ℝ)) :
    costaBoundaryCoordinateBoxContinuousReading ε r d hchartDomain F =ᵐ[
      (volume : Measure (ℝ × ℝ)).restrict (costaBoundaryCoordinateBox ε r)]
      (openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε) F) ∘ ψ := by
  classical
  let B := costaBoundaryCoordinateBox ε r
  let U := d.symm '' B
  have hBmeas : MeasurableSet B := (costaBoundaryCoordinateBox_isOpen ε r).measurableSet
  have hUopen : IsOpen U := by
    apply d.isOpen_image_symm_of_subset_target (costaBoundaryCoordinateBox_isOpen ε r)
    exact hboxV.trans hVtarget
  have hUint : U ⊆ interior (costaPhysicalHoleDomain ε) :=
    hUopen.subset_interior_iff.mpr hchartDomain
  filter_upwards [ae_restrict_mem hBmeas] with y hy
  have hψy : ψ y ∈ costaPhysicalHoleInteriorLift ε := by
    change costaTorusProjection (ψ y) ∈ interior (costaPhysicalHoleDomain ε)
    rw [hprojection y (hboxV hy)]
    exact hUint ⟨y, hy, rfl⟩
  let q := costaPhysicalHoleInteriorReading ε ⟨ψ y, hψy⟩
  have hq : q = ⟨d.symm y, hchartDomain ⟨y, hy, rfl⟩⟩ := by
    apply Subtype.ext
    change costaTorusProjection (ψ y) = d.symm y
    exact hprojection y (hboxV hy)
  calc
    costaBoundaryCoordinateBoxContinuousReading ε r d hchartDomain F y =
        F ⟨d.symm y, hchartDomain ⟨y, hy, rfl⟩⟩ := by
          simp [costaBoundaryCoordinateBoxContinuousReading, hy]
    _ = F q := by rw [← hq]
    _ = openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε) F (ψ y) := by
          rw [openLiftReading_mem (costaPhysicalHoleInteriorLift ε)
            (costaPhysicalHoleInteriorReading ε) F ⟨ψ y, hψy⟩]

theorem costaCompletedChart_jetDirection_eq_components
    (ε : ℝ) (z : ℂ)
    (g : C(CostaPhysicalHoleCarrier ε, ℂ →L[ℝ] ℝ))
    (q : CostaPhysicalHoleCarrier ε) :
    costaPhysicalHoleJetDirection ε z g q =
      z.re * costaPhysicalHoleJetDirection ε 1 g q +
        z.im * costaPhysicalHoleJetDirection ε Complex.I g q := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  rw [costaPhysicalHoleJetDirection_apply, hz, map_add, map_smul, map_smul]
  simp [costaPhysicalHoleJetDirection_apply, smul_eq_mul]

theorem costaBoundaryCoordinateBox_memLp_top_of_continuousOn
    (ε r : ℝ) (hr : 0 < r) (V : Set (ℝ × ℝ))
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hclosureV : closure (costaBoundaryCoordinateBox ε r) ⊆ V)
    (f : (ℝ × ℝ) → ℝ) (hf : ContinuousOn f V) :
    MemLp f ⊤ ((volume : Measure (ℝ × ℝ)).restrict
      (costaBoundaryCoordinateBox ε r)) := by
  let B := costaBoundaryCoordinateBox ε r
  have hBopen : IsOpen B := costaBoundaryCoordinateBox_isOpen ε r
  have hBmeas : MeasurableSet B := hBopen.measurableSet
  have hK : IsCompact (closure B) := by
    rw [costaBoundaryCoordinateBox_closure ε r hr]
    exact isCompact_Icc.prod isCompact_Icc
  have hfK : ContinuousOn f (closure B) := hf.mono hclosureV
  have hnormK : ContinuousOn (fun y => ‖f y‖) (closure B) := hfK.norm
  obtain ⟨C, hC⟩ := hK.bddAbove_image hnormK
  have hbound : ∀ y ∈ closure B, ‖f y‖ ≤ max C 0 := by
    intro y hy
    apply le_trans (hC ⟨y, hy, rfl⟩)
    exact le_max_left C 0
  have hfB : ContinuousOn f B := hf.mono hboxV
  apply memLp_top_of_bound (hfB.aestronglyMeasurable hBmeas) (max C 0)
  filter_upwards [ae_restrict_mem hBmeas] with y hy
  exact hbound y (subset_closure hy)

theorem costaBoundaryCoordinateBox_chartDerivativeCoefficients_memLp_top
    (ε r : ℝ) (hr : 0 < r)
    (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ) (v : ℝ × ℝ)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hclosureV : closure (costaBoundaryCoordinateBox ε r) ⊆ V)
    (hVopen : IsOpen V) (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ V) :
    MemLp (fun y => (fderiv ℝ ψ y v).re) ⊤
        ((volume : Measure (ℝ × ℝ)).restrict (costaBoundaryCoordinateBox ε r)) ∧
      MemLp (fun y => (fderiv ℝ ψ y v).im) ⊤
        ((volume : Measure (ℝ × ℝ)).restrict (costaBoundaryCoordinateBox ε r)) := by
  have hderiv : ContinuousOn (fun y => fderiv ℝ ψ y v) V :=
    (hψ.continuousOn_fderiv_of_isOpen hVopen (by norm_num)).clm_apply
      continuousOn_const
  have hre : ContinuousOn (fun y => (fderiv ℝ ψ y v).re) V :=
    Complex.continuous_re.comp_continuousOn hderiv
  have him : ContinuousOn (fun y => (fderiv ℝ ψ y v).im) V :=
    Complex.continuous_im.comp_continuousOn hderiv
  exact ⟨costaBoundaryCoordinateBox_memLp_top_of_continuousOn
      ε r hr V hboxV hclosureV _ hre,
    costaBoundaryCoordinateBox_memLp_top_of_continuousOn
      ε r hr V hboxV hclosureV _ him⟩

theorem costaLpTopMultiplier_coe_ae
    {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (a : E → ℝ) (ha : MemLp a ⊤ μ) (g : Lp ℝ 2 μ) :
    (((ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ 2 2 (ha.toLp a) g :
        Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ] fun x => a x * g x := by
  have hm := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder
    (ha.toLp a) g (r := 2)
  filter_upwards [hm, ha.coeFn_toLp] with x hmul ha_x
  exact hmul.trans (by simp only [ha_x, ContinuousLinearMap.mul_apply'])

theorem costaArticlePhysicalHoleCompletedGradientL2_boundaryChart_operator_coe_ae
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (z : ℂ) (hz : ‖z‖ = 1) (r : ℝ)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hVopen : IsOpen V) (hVtarget : V ⊆ d.target)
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
    (q₀ : CostaParameterTorus) (hq₀ : q₀ ∈ costaPhysicalHoleDomain ε)
    (U₀ : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) :
    (costaArticlePhysicalHoleCompletedGradientL2_boundaryChart_operator
      hHM ε hε ha hn α z hz r d V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ
      hprojection hbilip hψball hjac hchartDomain q₀ hq₀ U₀ : ℝ × ℝ → ℝ) =ᵐ[
        (volume : Measure (ℝ × ℝ)).restrict (costaBoundaryCoordinateBox ε r)]
      costaBoundaryCoordinateBoxCarrierReading d ε r hchartDomain
        (costaArticlePhysicalHoleCompletedGradientDirectionL2
          hHM ε hε ha hn α z hz U₀) := by
  change (costaBoundaryCoordinateBoxCarrierLpPullback
    d ε r V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ hprojection hbilip hψball hjac
    hchartDomain q₀ hq₀
      (costaArticlePhysicalHoleCompletedGradientDirectionL2
        hHM ε hε ha hn α z hz U₀) : ℝ × ℝ → ℝ) =ᵐ[_] _
  exact costaBoundaryCoordinateBoxCarrierLpPullback_coe_ae
    d ε r V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ hprojection hbilip hψball
    hjac hchartDomain q₀ hq₀
    (costaArticlePhysicalHoleCompletedGradientDirectionL2
      hHM ε hε ha hn α z hz U₀)

/-- The variable chart differential defines a bounded map from the article's
energy completion to the L² class of the corresponding coordinate derivative
on the actual coordinate half-box. Its coefficient functions are the real
and imaginary parts of the differential of the supplied chart lift. -/
noncomputable def costaArticlePhysicalHoleCompletedBoundaryChartDerivativeL2_operator
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (r : ℝ) (hr : 0 < r)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hclosureV : closure (costaBoundaryCoordinateBox ε r) ⊆ V)
    (hVopen : IsOpen V) (hVtarget : V ⊆ d.target)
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
    (v : ℝ × ℝ) :
    costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α →L[ℝ]
      Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict
        (costaBoundaryCoordinateBox ε r)) := by
  let μB := (volume : Measure (ℝ × ℝ)).restrict
    (costaBoundaryCoordinateBox ε r)
  let a : (ℝ × ℝ) → ℝ := fun y => (fderiv ℝ ψ y v).re
  let b : (ℝ × ℝ) → ℝ := fun y => (fderiv ℝ ψ y v).im
  have hab := costaBoundaryCoordinateBox_chartDerivativeCoefficients_memLp_top
    ε r hr V ψ v hboxV hclosureV hVopen hψ
  let aLp : Lp ℝ ⊤ μB := hab.1.toLp a
  let bLp : Lp ℝ ⊤ μB := hab.2.toLp b
  let Mₐ : Lp ℝ 2 μB →L[ℝ] Lp ℝ 2 μB :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL μB ⊤ 2 2 aLp
  let Mᵦ : Lp ℝ 2 μB →L[ℝ] Lp ℝ 2 μB :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL μB ⊤ 2 2 bLp
  let A₁ := costaArticlePhysicalHoleCompletedGradientL2_boundaryChart_operator
    hHM ε hε ha hn α 1 (by norm_num) r d V ψ c j₀ hc hj₀ hboxV hVopen
    hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀
  let Aᵢ := costaArticlePhysicalHoleCompletedGradientL2_boundaryChart_operator
    hHM ε hε ha hn α Complex.I (by simp) r d V ψ c j₀ hc hj₀ hboxV hVopen
    hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀
  exact Mₐ.comp A₁ + Mᵦ.comp Aᵢ

/-- The bounded chart-derivative operator agrees almost everywhere with the
literal derivative reading built from the completed physical gradients. -/
theorem costaArticlePhysicalHoleCompletedBoundaryChartDerivativeL2_operator_coe_ae
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (r : ℝ) (hr : 0 < r)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hclosureV : closure (costaBoundaryCoordinateBox ε r) ⊆ V)
    (hVopen : IsOpen V) (hVtarget : V ⊆ d.target)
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
    (v : ℝ × ℝ)
    (U₀ : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) :
    (costaArticlePhysicalHoleCompletedBoundaryChartDerivativeL2_operator
      hHM ε hε ha hn α r hr d V ψ c j₀ hc hj₀ hboxV hclosureV hVopen
      hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀ v U₀ :
        (ℝ × ℝ) → ℝ) =ᵐ[
          (volume : Measure (ℝ × ℝ)).restrict
            (costaBoundaryCoordinateBox ε r)]
      costaArticlePhysicalHoleCompletedBoundaryChartGradientReading
        hHM ε hε ha hn α r d ψ hchartDomain v U₀ := by
  let μB := (volume : Measure (ℝ × ℝ)).restrict
    (costaBoundaryCoordinateBox ε r)
  let a : (ℝ × ℝ) → ℝ := fun y => (fderiv ℝ ψ y v).re
  let b : (ℝ × ℝ) → ℝ := fun y => (fderiv ℝ ψ y v).im
  have hab := costaBoundaryCoordinateBox_chartDerivativeCoefficients_memLp_top
    ε r hr V ψ v hboxV hclosureV hVopen hψ
  let aLp : Lp ℝ ⊤ μB := hab.1.toLp a
  let bLp : Lp ℝ ⊤ μB := hab.2.toLp b
  let Mₐ : Lp ℝ 2 μB →L[ℝ] Lp ℝ 2 μB :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL μB ⊤ 2 2 aLp
  let Mᵦ : Lp ℝ 2 μB →L[ℝ] Lp ℝ 2 μB :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL μB ⊤ 2 2 bLp
  let A₁ := costaArticlePhysicalHoleCompletedGradientL2_boundaryChart_operator
    hHM ε hε ha hn α 1 (by norm_num) r d V ψ c j₀ hc hj₀ hboxV hVopen
    hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀
  let Aᵢ := costaArticlePhysicalHoleCompletedGradientL2_boundaryChart_operator
    hHM ε hε ha hn α Complex.I (by simp) r d V ψ c j₀ hc hj₀ hboxV hVopen
    hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀
  have hmulₐ := costaLpTopMultiplier_coe_ae a hab.1 (A₁ U₀)
  have hmulᵦ := costaLpTopMultiplier_coe_ae b hab.2 (Aᵢ U₀)
  have hA₁ := costaArticlePhysicalHoleCompletedGradientL2_boundaryChart_operator_coe_ae
    hHM ε hε ha hn α 1 (by norm_num) r d V ψ c j₀ hc hj₀ hboxV hVopen
    hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀ U₀
  have hAᵢ := costaArticlePhysicalHoleCompletedGradientL2_boundaryChart_operator_coe_ae
    hHM ε hε ha hn α Complex.I (by simp) r d V ψ c j₀ hc hj₀ hboxV hVopen
    hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀ U₀
  change ((Mₐ.comp A₁ + Mᵦ.comp Aᵢ) U₀ : (ℝ × ℝ) → ℝ) =ᵐ[μB] _
  have hadd₀ : ((Mₐ.comp A₁ + Mᵦ.comp Aᵢ) U₀ : (ℝ × ℝ) → ℝ) =ᵐ[μB]
      fun y => (Mₐ (A₁ U₀) : (ℝ × ℝ) → ℝ) y +
        (Mᵦ (Aᵢ U₀) : (ℝ × ℝ) → ℝ) y := by
    change (((Mₐ.comp A₁) U₀ + (Mᵦ.comp Aᵢ) U₀ : Lp ℝ 2 μB) :
      (ℝ × ℝ) → ℝ) =ᵐ[μB] _
    exact Lp.coeFn_add ((Mₐ.comp A₁) U₀) ((Mᵦ.comp Aᵢ) U₀)
  filter_upwards [hadd₀, hmulₐ, hmulᵦ, hA₁, hAᵢ] with y haddy hmₐ hmᵦ hA₁y hAᵢy
  calc
    ((Mₐ.comp A₁ + Mᵦ.comp Aᵢ) U₀ : (ℝ × ℝ) → ℝ) y =
        (Mₐ (A₁ U₀) : (ℝ × ℝ) → ℝ) y +
          (Mᵦ (Aᵢ U₀) : (ℝ × ℝ) → ℝ) y := haddy
    _ = a y * (A₁ U₀ : (ℝ × ℝ) → ℝ) y +
        b y * (Aᵢ U₀ : (ℝ × ℝ) → ℝ) y := by rw [hmₐ, hmᵦ]
    _ = costaArticlePhysicalHoleCompletedBoundaryChartGradientReading
        hHM ε hε ha hn α r d ψ hchartDomain v U₀ y := by
      rw [hA₁y, hAᵢy]
      rfl

/-- The variable chart derivative splits into the two physical coordinate
directions with the coefficients of the chart differential. This identity is
for actual article sources, before taking the energy completion. -/
theorem costaArticlePhysicalHoleEnergySourceBoundaryChartValue_fderiv_eq_physicalComponents
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (r : ℝ) (hr : 0 < r)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hVtarget : V ⊆ d.target)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ V)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε)
    (u : costaArticlePhysicalHoleEnergySource hHM ε hε ha hn α)
    (y v : ℝ × ℝ) (hy : y ∈ costaBoundaryCoordinateBox ε r) :
    fderiv ℝ (costaArticlePhysicalHoleEnergySourceBoundaryChartValue
      hHM ε hε ha hn α u ψ) y v =
      (fderiv ℝ ψ y v).re *
          costaArticlePhysicalHoleSourceLiftGradientDirection
            hHM ε hε ha hn α 1 u (ψ y) +
        (fderiv ℝ ψ y v).im *
          costaArticlePhysicalHoleSourceLiftGradientDirection
            hHM ε hε ha hn α Complex.I u (ψ y) := by
  have hderiv := costaArticlePhysicalHoleEnergySourceBoundaryChartValue_fderiv
    hHM ε hε ha hn α r hr d V ψ hboxV hVtarget hψ hprojection hchartDomain u y hy v
  rw [hderiv]
  let z := fderiv ℝ ψ y v
  have hψy : ψ y ∈ costaPhysicalHoleInteriorLift ε := by
    let B := costaBoundaryCoordinateBox ε r
    let U := d.symm '' B
    have hBopen : IsOpen B := costaBoundaryCoordinateBox_isOpen ε r
    have hUopen : IsOpen U := by
      apply d.isOpen_image_symm_of_subset_target hBopen
      exact hboxV.trans hVtarget
    have hUint : U ⊆ interior (costaPhysicalHoleDomain ε) :=
      hUopen.subset_interior_iff.mpr hchartDomain
    change costaTorusProjection (ψ y) ∈ interior (costaPhysicalHoleDomain ε)
    rw [hprojection y (hboxV hy)]
    exact hUint ⟨y, hy, rfl⟩
  have hcomponent : costaArticlePhysicalHoleSourceLiftGradientDirection
      hHM ε hε ha hn α z u (ψ y) =
      z.re * costaArticlePhysicalHoleSourceLiftGradientDirection
        hHM ε hε ha hn α 1 u (ψ y) +
      z.im * costaArticlePhysicalHoleSourceLiftGradientDirection
        hHM ε hε ha hn α Complex.I u (ψ y) := by
    change openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε)
        (costaPhysicalHoleJetDirection ε z u.toSource.val.2.1) (ψ y) =
      z.re * openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε)
        (costaPhysicalHoleJetDirection ε 1 u.toSource.val.2.1) (ψ y) +
      z.im * openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε)
        (costaPhysicalHoleJetDirection ε Complex.I u.toSource.val.2.1) (ψ y)
    rw [openLiftReading_mem (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) _ ⟨ψ y, hψy⟩]
    rw [openLiftReading_mem (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) _ ⟨ψ y, hψy⟩]
    rw [openLiftReading_mem (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) _ ⟨ψ y, hψy⟩]
    exact costaCompletedChart_jetDirection_eq_components ε z
      u.toSource.val.2.1 (costaPhysicalHoleInteriorReading ε ⟨ψ y, hψy⟩)
  exact hcomponent

/-- The two completed physical coordinate-gradient pullbacks combine to give
the weak derivative of the completed value in any fixed coordinate direction.
The derivative slot is the bounded L² operator obtained by multiplying the
completed physical gradients by the actual chart differential. The variable
chart differential is multiplied on the coordinate half-box, with its compact
closure kept inside the smooth chart neighborhood. -/
theorem costaArticlePhysicalHoleCompletedBoundaryChart_hasWeakLineDerivative
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (r : ℝ) (hr : 0 < r)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hclosureV : closure (costaBoundaryCoordinateBox ε r) ⊆ V)
    (hVopen : IsOpen V) (hVtarget : V ⊆ d.target)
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
    (v : ℝ × ℝ)
    (U₀ : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) :
    HasWeakLineDerivAtOnLocallyL2
      (volume : Measure (ℝ × ℝ))
      (costaArticlePhysicalHoleCompletedValueL2_boundaryChart_operator
        hHM ε hε ha hn α r d V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ
        hprojection hbilip hψball hjac hchartDomain q₀ hq₀ U₀)
      (costaArticlePhysicalHoleCompletedBoundaryChartDerivativeL2_operator
        hHM ε hε ha hn α r hr d V ψ c j₀ hc hj₀ hboxV hclosureV hVopen
        hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀ v U₀)
      v (costaBoundaryCoordinateBox ε r) := by
  let B := costaBoundaryCoordinateBox ε r
  let μB := (volume : Measure (ℝ × ℝ)).restrict B
  let E := costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε ha hn α
  let A₀ := costaArticlePhysicalHoleCompletedValueL2_boundaryChart_operator
    hHM ε hε ha hn α r d V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ
    hprojection hbilip hψball hjac hchartDomain q₀ hq₀
  let A₁ := costaArticlePhysicalHoleCompletedGradientL2_boundaryChart_operator
    hHM ε hε ha hn α 1 (by norm_num) r d V ψ c j₀ hc hj₀ hboxV hVopen
    hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀
  let Aᵢ := costaArticlePhysicalHoleCompletedGradientL2_boundaryChart_operator
    hHM ε hε ha hn α Complex.I (by simp) r d V ψ c j₀ hc hj₀ hboxV hVopen
    hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀
  let a : (ℝ × ℝ) → ℝ := fun y => (fderiv ℝ ψ y v).re
  let b : (ℝ × ℝ) → ℝ := fun y => (fderiv ℝ ψ y v).im
  have hab := costaBoundaryCoordinateBox_chartDerivativeCoefficients_memLp_top
    ε r hr V ψ v hboxV hclosureV hVopen hψ
  let aLp : Lp ℝ ⊤ μB := hab.1.toLp a
  let bLp : Lp ℝ ⊤ μB := hab.2.toLp b
  let Mₐ : Lp ℝ 2 μB →L[ℝ] Lp ℝ 2 μB :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL μB ⊤ 2 2 aLp
  let Mᵦ : Lp ℝ 2 μB →L[ℝ] Lp ℝ 2 μB :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL μB ⊤ 2 2 bLp
  let D := Mₐ.comp A₁ + Mᵦ.comp Aᵢ
  let G : Set (Lp ℝ 2 μB × Lp ℝ 2 μB) :=
    {q | HasWeakLineDerivAtOnLocallyL2 μB q.1 q.2 v B}
  have hGclosed : IsClosed G :=
    isClosed_weakLineLpGraph μB B v
  have hpreclosed : IsClosed {U |
      HasWeakLineDerivAtOnLocallyL2 μB (A₀ U) (D U) v B} := by
    have h := hGclosed.preimage (A₀.prod D).continuous
    convert h using 1
    ext U
    rfl
  have hsource : ∀ u : costaArticlePhysicalHoleEnergySource hHM ε hε ha hn α,
      HasWeakLineDerivAtOnLocallyL2 μB (A₀ (E u)) (D (E u)) v B := by
    intro u
    let F₀ := costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource
    let F₁ := costaPhysicalHoleJetDirection ε 1 u.toSource.val.2.1
    let Fᵢ := costaPhysicalHoleJetDirection ε Complex.I u.toSource.val.2.1
    letI : IsFiniteMeasure (costaPhysicalHoleFlatAreaMeasure ε) :=
      costaPhysicalHoleFlatAreaMeasure_isFinite ε
    have hF₀ : (costaPhysicalHoleValueL2 ε F₀ :
        CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[
          costaPhysicalHoleFlatAreaMeasure ε] F₀ := by
      exact ContinuousMap.coeFn_toLp (costaPhysicalHoleFlatAreaMeasure ε) F₀
    have hF₁ : (costaPhysicalHoleValueL2 ε F₁ :
        CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[
          costaPhysicalHoleFlatAreaMeasure ε] F₁ := by
      exact ContinuousMap.coeFn_toLp (costaPhysicalHoleFlatAreaMeasure ε) F₁
    have hFᵢ : (costaPhysicalHoleValueL2 ε Fᵢ :
        CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[
          costaPhysicalHoleFlatAreaMeasure ε] Fᵢ := by
      exact ContinuousMap.coeFn_toLp (costaPhysicalHoleFlatAreaMeasure ε) Fᵢ
    have hread₀ := costaBoundaryCoordinateBoxCarrierReading_ae_eq_continuous
      ε r d V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ hprojection hbilip
      hψball hjac hchartDomain q₀ hq₀ (costaPhysicalHoleValueL2 ε F₀) F₀ hF₀
    have hread₁ := costaBoundaryCoordinateBoxCarrierReading_ae_eq_continuous
      ε r d V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ hprojection hbilip
      hψball hjac hchartDomain q₀ hq₀ (costaPhysicalHoleValueL2 ε F₁) F₁ hF₁
    have hreadᵢ := costaBoundaryCoordinateBoxCarrierReading_ae_eq_continuous
      ε r d V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ hprojection hbilip
      hψball hjac hchartDomain q₀ hq₀ (costaPhysicalHoleValueL2 ε Fᵢ) Fᵢ hFᵢ
    have hlift₀ := costaBoundaryCoordinateBoxContinuousReading_ae_eq_lift
      ε r d V ψ hboxV hVtarget hprojection hchartDomain F₀
    have hlift₁ := costaBoundaryCoordinateBoxContinuousReading_ae_eq_lift
      ε r d V ψ hboxV hVtarget hprojection hchartDomain F₁
    have hliftᵢ := costaBoundaryCoordinateBoxContinuousReading_ae_eq_lift
      ε r d V ψ hboxV hVtarget hprojection hchartDomain Fᵢ
    have hA₀ := costaArticlePhysicalHoleCompletedValueL2_boundaryChart_operator_coe_ae
      hHM ε hε ha hn α r d V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ
      hprojection hbilip hψball hjac hchartDomain q₀ hq₀ (E u)
    rw [costaArticlePhysicalHoleCompletedValueL2_apply hHM ε hε ha hn α u] at hA₀
    have hvalue : (A₀ (E u) : (ℝ × ℝ) → ℝ) =ᵐ[μB]
        costaArticlePhysicalHoleEnergySourceBoundaryChartValue
          hHM ε hε ha hn α u ψ := by
      have hlift₀' : costaBoundaryCoordinateBoxContinuousReading ε r d
          hchartDomain F₀ =ᵐ[μB]
          costaArticlePhysicalHoleEnergySourceBoundaryChartValue
            hHM ε hε ha hn α u ψ := by
        simpa [F₀, costaArticlePhysicalHoleEnergySourceBoundaryChartValue,
          costaArticlePhysicalHoleSourceLiftValue] using hlift₀
      filter_upwards [hA₀, hread₀, hlift₀'] with y hA₀y hread₀y hlift₀y
      exact hA₀y.trans (hread₀y.trans hlift₀y)
    have hA₁ := costaArticlePhysicalHoleCompletedGradientL2_boundaryChart_operator_coe_ae
      hHM ε hε ha hn α 1 (by norm_num) r d V ψ c j₀ hc hj₀ hboxV hVopen
      hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀ (E u)
    rw [costaArticlePhysicalHoleCompletedGradientDirectionL2_apply
      hHM ε hε ha hn α 1 (by norm_num) u] at hA₁
    have hAᵢ := costaArticlePhysicalHoleCompletedGradientL2_boundaryChart_operator_coe_ae
      hHM ε hε ha hn α Complex.I (by simp) r d V ψ c j₀ hc hj₀ hboxV hVopen
      hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀ (E u)
    rw [costaArticlePhysicalHoleCompletedGradientDirectionL2_apply
      hHM ε hε ha hn α Complex.I (by simp) u] at hAᵢ
    have hgrad₁ : (A₁ (E u) : (ℝ × ℝ) → ℝ) =ᵐ[μB]
        costaArticlePhysicalHoleSourceLiftGradientDirection
          hHM ε hε ha hn α 1 u ∘ ψ := by
      have hlift₁' : costaBoundaryCoordinateBoxContinuousReading ε r d
          hchartDomain F₁ =ᵐ[μB]
          costaArticlePhysicalHoleSourceLiftGradientDirection
            hHM ε hε ha hn α 1 u ∘ ψ := by
        simpa [F₁, costaArticlePhysicalHoleSourceLiftGradientDirection] using hlift₁
      filter_upwards [hA₁, hread₁, hlift₁'] with y hA₁y hread₁y hlift₁y
      exact hA₁y.trans (hread₁y.trans hlift₁y)
    have hgradᵢ : (Aᵢ (E u) : (ℝ × ℝ) → ℝ) =ᵐ[μB]
        costaArticlePhysicalHoleSourceLiftGradientDirection
          hHM ε hε ha hn α Complex.I u ∘ ψ := by
      have hliftᵢ' : costaBoundaryCoordinateBoxContinuousReading ε r d
          hchartDomain Fᵢ =ᵐ[μB]
          costaArticlePhysicalHoleSourceLiftGradientDirection
            hHM ε hε ha hn α Complex.I u ∘ ψ := by
        simpa [Fᵢ, costaArticlePhysicalHoleSourceLiftGradientDirection] using hliftᵢ
      filter_upwards [hAᵢ, hreadᵢ, hliftᵢ'] with y hAᵢy hreadᵢy hliftᵢy
      exact hAᵢy.trans (hreadᵢy.trans hliftᵢy)
    have hmul₁ := costaLpTopMultiplier_coe_ae a hab.1 (A₁ (E u))
    have hmulᵢ := costaLpTopMultiplier_coe_ae b hab.2 (Aᵢ (E u))
    have hadd : (D (E u) : (ℝ × ℝ) → ℝ) =ᵐ[μB]
        fun y => a y * (A₁ (E u) : (ℝ × ℝ) → ℝ) y +
          b y * (Aᵢ (E u) : (ℝ × ℝ) → ℝ) y := by
      change (((Mₐ.comp A₁) (E u) + (Mᵦ.comp Aᵢ) (E u) : Lp ℝ 2 μB) :
        (ℝ × ℝ) → ℝ) =ᵐ[μB] _
      filter_upwards [Lp.coeFn_add ((Mₐ.comp A₁) (E u)) ((Mᵦ.comp Aᵢ) (E u)),
        hmul₁, hmulᵢ] with y haddy hm₁ hmᵢ
      rw [haddy]
      change (Mₐ (A₁ (E u)) : Lp ℝ 2 μB) y +
          (Mᵦ (Aᵢ (E u)) : Lp ℝ 2 μB) y = _
      rw [hm₁, hmᵢ]
    have hderiv : (D (E u) : (ℝ × ℝ) → ℝ) =ᵐ[μB]
        fun y => fderiv ℝ
          (costaArticlePhysicalHoleEnergySourceBoundaryChartValue
            hHM ε hε ha hn α u ψ) y v := by
      have hcomponents : (D (E u) : (ℝ × ℝ) → ℝ) =ᵐ[μB]
          fun y => (fderiv ℝ
            (costaArticlePhysicalHoleEnergySourceBoundaryChartValue
              hHM ε hε ha hn α u ψ) y v) := by
        filter_upwards [hadd, hgrad₁, hgradᵢ,
          ae_restrict_mem (costaBoundaryCoordinateBox_isOpen ε r).measurableSet]
          with y haddy h₁y hᵢy hy
        rw [haddy, h₁y, hᵢy]
        exact (costaArticlePhysicalHoleEnergySourceBoundaryChartValue_fderiv_eq_physicalComponents
          hHM ε hε ha hn α r hr d V ψ hboxV hVtarget hψ hprojection hchartDomain
          u y v hy).symm
      simpa using hcomponents
    have hsourceWeak := costaArticlePhysicalHoleEnergySourceBoundaryChart_hasWeakGradient
      hHM ε hε ha hn α r hr d V ψ hboxV hVtarget hψ hprojection hchartDomain u v
    have hsourceWeakB := hsourceWeak.restrict_measure
      (costaBoundaryCoordinateBox_isOpen ε r).measurableSet Subset.rfl
    have hvalueAE : ∀ᵐ y ∂μB,
        y ∈ B → costaArticlePhysicalHoleEnergySourceBoundaryChartValue
          hHM ε hε ha hn α u ψ y = (A₀ (E u) : (ℝ × ℝ) → ℝ) y := by
      filter_upwards [hvalue] with y hy
      intro _
      exact hy.symm
    have hderivAE : ∀ᵐ y ∂μB,
        y ∈ B → fderiv ℝ
          (costaArticlePhysicalHoleEnergySourceBoundaryChartValue
            hHM ε hε ha hn α u ψ) y v = (D (E u) : (ℝ × ℝ) → ℝ) y := by
      filter_upwards [hderiv] with y hy
      intro _
      exact hy.symm
    exact hsourceWeakB.congr_ae_on hvalueAE hderivAE
  have hclosedMem : HasWeakLineDerivAtOnLocallyL2 μB
      (A₀ U₀) (D U₀) v B := by
    have hDense : DenseRange E := UniformSpace.Completion.denseRange_coe
    exact hDense.induction_on U₀ hpreclosed hsource
  have hmulₐ := costaLpTopMultiplier_coe_ae a hab.1 (A₁ U₀)
  have hmulᵦ := costaLpTopMultiplier_coe_ae b hab.2 (Aᵢ U₀)
  have hA₁ := costaArticlePhysicalHoleCompletedGradientL2_boundaryChart_operator_coe_ae
    hHM ε hε ha hn α 1 (by norm_num) r d V ψ c j₀ hc hj₀ hboxV hVopen
    hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀ U₀
  have hAᵢ := costaArticlePhysicalHoleCompletedGradientL2_boundaryChart_operator_coe_ae
    hHM ε hε ha hn α Complex.I (by simp) r d V ψ c j₀ hc hj₀ hboxV hVopen
    hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀ U₀
  have hadd₀ : (D U₀ : (ℝ × ℝ) → ℝ) =ᵐ[μB]
      fun y => (Mₐ (A₁ U₀) : (ℝ × ℝ) → ℝ) y +
        (Mᵦ (Aᵢ U₀) : (ℝ × ℝ) → ℝ) y := by
    change (((Mₐ.comp A₁) U₀ + (Mᵦ.comp Aᵢ) U₀ : Lp ℝ 2 μB) :
      (ℝ × ℝ) → ℝ) =ᵐ[μB] _
    exact Lp.coeFn_add ((Mₐ.comp A₁) U₀) ((Mᵦ.comp Aᵢ) U₀)
  have hDrep : (D U₀ : (ℝ × ℝ) → ℝ) =ᵐ[μB]
      costaArticlePhysicalHoleCompletedBoundaryChartGradientReading
        hHM ε hε ha hn α r d ψ hchartDomain v U₀ := by
    filter_upwards [hadd₀, hmulₐ, hmulᵦ, hA₁, hAᵢ] with y haddy hmₐ hmᵦ hA₁y hAᵢy
    calc
      (D U₀ : (ℝ × ℝ) → ℝ) y =
          (Mₐ (A₁ U₀) : (ℝ × ℝ) → ℝ) y +
            (Mᵦ (Aᵢ U₀) : (ℝ × ℝ) → ℝ) y := haddy
      _ = a y * (A₁ U₀ : (ℝ × ℝ) → ℝ) y +
          b y * (Aᵢ U₀ : (ℝ × ℝ) → ℝ) y := by rw [hmₐ, hmᵦ]
      _ = costaArticlePhysicalHoleCompletedBoundaryChartGradientReading
          hHM ε hε ha hn α r d ψ hchartDomain v U₀ y := by
        rw [hA₁y, hAᵢy]
        rfl
  have hvalueAE : ∀ᵐ y ∂μB,
      y ∈ B → (A₀ U₀ : (ℝ × ℝ) → ℝ) y = (A₀ U₀ : (ℝ × ℝ) → ℝ) y :=
    .of_forall fun _ => fun _ => rfl
  have hgradientAE : ∀ᵐ y ∂μB,
      y ∈ B → (D U₀ : (ℝ × ℝ) → ℝ) y =
        costaArticlePhysicalHoleCompletedBoundaryChartGradientReading
          hHM ε hε ha hn α r d ψ hchartDomain v U₀ y := by
    filter_upwards [hDrep] with y hy
    intro _
    exact hy
  have hfinal := hclosedMem.congr_ae_on hvalueAE hgradientAE
  have hfinal' : HasWeakLineDerivAtOnLocallyL2 μB
      (costaArticlePhysicalHoleCompletedValueL2_boundaryChart_operator
        hHM ε hε ha hn α r d V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ
        hprojection hbilip hψball hjac hchartDomain q₀ hq₀ U₀)
      (costaArticlePhysicalHoleCompletedBoundaryChartGradientReading
        hHM ε hε ha hn α r d ψ hchartDomain v U₀) v B := by
    simpa only [A₀, D] using hfinal
  have hoperatorReading :=
    costaArticlePhysicalHoleCompletedBoundaryChartDerivativeL2_operator_coe_ae
      hHM ε hε ha hn α r hr d V ψ c j₀ hc hj₀ hboxV hclosureV hVopen
      hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀ v U₀
  have hfinalWithOperator : HasWeakLineDerivAtOnLocallyL2 μB
      (costaArticlePhysicalHoleCompletedValueL2_boundaryChart_operator
        hHM ε hε ha hn α r d V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ
        hprojection hbilip hψball hjac hchartDomain q₀ hq₀ U₀)
      (costaArticlePhysicalHoleCompletedBoundaryChartDerivativeL2_operator
        hHM ε hε ha hn α r hr d V ψ c j₀ hc hj₀ hboxV hclosureV hVopen
        hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀ v U₀)
      v B := by
    apply hfinal'.congr_ae_on
    · exact .of_forall fun _ _ => rfl
    · filter_upwards [hoperatorReading] with y hy
      intro _
      exact hy.symm
  exact costaWeakLineDerivative_of_restrictedMeasure
    (costaBoundaryCoordinateBox_isOpen ε r).measurableSet Subset.rfl
    hfinalWithOperator

/-- The completed chart value and its two coordinate derivatives form one
bounded L² jet map on the actual half-box. The product slots are ordered as
`(value, (∂₁ value, ∂₂ value))`. -/
noncomputable def costaArticlePhysicalHoleCompletedBoundaryChartJetL2_operator
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (r : ℝ) (hr : 0 < r)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hclosureV : closure (costaBoundaryCoordinateBox ε r) ⊆ V)
    (hVopen : IsOpen V) (hVtarget : V ⊆ d.target)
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
      (Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict
          (costaBoundaryCoordinateBox ε r)) ×
        (Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict
            (costaBoundaryCoordinateBox ε r)) ×
          Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict
            (costaBoundaryCoordinateBox ε r)))) := by
  let A₀ := costaArticlePhysicalHoleCompletedValueL2_boundaryChart_operator
    hHM ε hε ha hn α r d V ψ c j₀ hc hj₀ hboxV hVopen hVtarget hψ
    hprojection hbilip hψball hjac hchartDomain q₀ hq₀
  let D₁ := costaArticlePhysicalHoleCompletedBoundaryChartDerivativeL2_operator
    hHM ε hε ha hn α r hr d V ψ c j₀ hc hj₀ hboxV hclosureV hVopen
    hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀ (1, 0)
  let D₂ := costaArticlePhysicalHoleCompletedBoundaryChartDerivativeL2_operator
    hHM ε hε ha hn α r hr d V ψ c j₀ hc hj₀ hboxV hclosureV hVopen
    hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀ (0, 1)
  exact A₀.prod (D₁.prod D₂)

/-- Both derivative slots of the bounded chart jet operator satisfy the weak
integration-by-parts equations on the same actual coordinate half-box. This
is the local weak W¹,² graph statement for the three-slot L² map. -/
theorem costaArticlePhysicalHoleCompletedBoundaryChartJetL2_operator_mem_weakW12
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (r : ℝ) (hr : 0 < r)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hclosureV : closure (costaBoundaryCoordinateBox ε r) ⊆ V)
    (hVopen : IsOpen V) (hVtarget : V ⊆ d.target)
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
    HasWeakLineDerivAtOnLocallyL2 (volume : Measure (ℝ × ℝ))
      ((costaArticlePhysicalHoleCompletedBoundaryChartJetL2_operator
        hHM ε hε ha hn α r hr d V ψ c j₀ hc hj₀ hboxV hclosureV hVopen
        hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀ U₀).1)
      ((costaArticlePhysicalHoleCompletedBoundaryChartJetL2_operator
        hHM ε hε ha hn α r hr d V ψ c j₀ hc hj₀ hboxV hclosureV hVopen
        hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀ U₀).2.1)
      (1, 0) (costaBoundaryCoordinateBox ε r) ∧
    HasWeakLineDerivAtOnLocallyL2 (volume : Measure (ℝ × ℝ))
      ((costaArticlePhysicalHoleCompletedBoundaryChartJetL2_operator
        hHM ε hε ha hn α r hr d V ψ c j₀ hc hj₀ hboxV hclosureV hVopen
        hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀ U₀).1)
      ((costaArticlePhysicalHoleCompletedBoundaryChartJetL2_operator
        hHM ε hε ha hn α r hr d V ψ c j₀ hc hj₀ hboxV hclosureV hVopen
        hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀ U₀).2.2)
      (0, 1) (costaBoundaryCoordinateBox ε r) := by
  constructor
  · simpa only [costaArticlePhysicalHoleCompletedBoundaryChartJetL2_operator,
      ContinuousLinearMap.prod_apply] using
      (costaArticlePhysicalHoleCompletedBoundaryChart_hasWeakLineDerivative
        hHM ε hε ha hn α r hr d V ψ c j₀ hc hj₀ hboxV hclosureV hVopen
        hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀
        (1, 0) U₀)
  · simpa only [costaArticlePhysicalHoleCompletedBoundaryChartJetL2_operator,
      ContinuousLinearMap.prod_apply] using
      (costaArticlePhysicalHoleCompletedBoundaryChart_hasWeakLineDerivative
        hHM ε hε ha hn α r hr d V ψ c j₀ hc hj₀ hboxV hclosureV hVopen
        hVtarget hψ hprojection hbilip hψball hjac hchartDomain q₀ hq₀
        (0, 1) U₀)

end SteklovLean.Costa


