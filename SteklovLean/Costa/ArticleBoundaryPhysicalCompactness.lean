module

public import SteklovLean.Costa.ArticleBoundaryBoxCutoff

@[expose] public section

/-! Transfer a compact boundary chart value back to its actual flat-area
carrier patch. The upper Jacobian bound is used in this direction of the
change of variables. -/

noncomputable section

open MeasureTheory Set
open SteklovLean.HalfSpaceW22Extension
open scoped ENNReal NNReal Topology

namespace SteklovLean.Costa

theorem costaBoundaryChartToUpperPlane_measurePreserving_local (ε : ℝ) :
    MeasurePreserving (costaBoundaryChartToUpperPlane ε).symm
      (volume : Measure CoordinatePlane) (volume : Measure (ℝ × ℝ)) := by
  let E : CoordinatePlane ≃L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let a : CoordinatePlane := fun i : Fin 2 => if i = 0 then -ε else 0
  let T := costaBoundaryChartToUpperPlane ε
  have hE : MeasurePreserving (E : CoordinatePlane → ℝ × ℝ)
      (volume : Measure CoordinatePlane) (volume : Measure (ℝ × ℝ)) := by
    exact MeasureTheory.volume_preserving_finTwoArrow ℝ |>.congr
      E.continuous.measurable (Filter.EventuallyEq.of_eq rfl)
  have hshift : MeasurePreserving (fun x : CoordinatePlane => x - a)
      (volume : Measure CoordinatePlane) (volume : Measure CoordinatePlane) := by
    change MeasurePreserving (fun x : CoordinatePlane => x + -a)
      (volume : Measure CoordinatePlane) (volume : Measure CoordinatePlane)
    exact MeasurePreserving.add_right (volume : Measure CoordinatePlane) (-a)
      (MeasurePreserving.id (volume : Measure CoordinatePlane))
  have hcomp := hE.comp hshift
  have heq : ((costaBoundaryChartToUpperPlane ε).symm :
      CoordinatePlane → ℝ × ℝ) = fun x => E (x - a) := by
    funext x
    apply T.injective
    rw [T.apply_symm_apply]
    change x = E.symm (E (x - a)) + a
    simp only [E.symm_apply_apply, sub_add_cancel]
  exact hcomp.congr (costaBoundaryChartToUpperPlane ε).symm.continuous.measurable
    (Filter.EventuallyEq.of_eq heq)


/-- A smooth Costa normal chart sends a compact coordinate segment in its
quarter-ball lift to a Haar-null curve in the torus. The estimate uses the
two-dimensional change-of-variables bound on the lifted image and the fact
that the coordinate segment has planar volume zero. -/
theorem costaBoundaryNormalSegment_torusHaar_null
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (ε r : ℝ) (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (hVopen : IsOpen V) (hVtarget : V ⊆ d.target)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ V)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y)
    (hlineV : ({ε} : Set ℝ) ×ˢ Icc (-r) r ⊆ V)
    (hlineBall : Set.MapsTo ψ (({ε} : Set ℝ) ×ˢ Icc (-r) r)
      (Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ))) :
    costaTorusHaarProbability
      (d.symm '' (({ε} : Set ℝ) ×ˢ Icc (-r) r)) = 0 := by
  classical
  let L : Set (ℝ × ℝ) := ({ε} : Set ℝ) ×ˢ Icc (-r) r
  let E : ℂ ≃L[ℝ] (ℝ × ℝ) := Complex.equivRealProdCLM
  let S : Set ℂ := Complex.measurableEquivRealProd ⁻¹' L
  let φ : ℂ → ℂ := ψ ∘ (E : ℂ → ℝ × ℝ)
  let H : Set CostaParameterTorus := d.symm '' L
  let K := Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ)
  have hLmeas : MeasurableSet L := by
    dsimp [L]
    exact MeasurableSet.prod (measurableSet_singleton ε) measurableSet_Icc
  have hLcompact : IsCompact L := by
    dsimp [L]
    exact isCompact_singleton.prod isCompact_Icc
  have hLzero : (volume : Measure (ℝ × ℝ)) L = 0 := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
    simp
  have hE : MeasurePreserving Complex.measurableEquivRealProd
      (volume : Measure ℂ) (volume : Measure (ℝ × ℝ)) :=
    Complex.volume_preserving_equiv_real_prod
  have hSmeas : MeasurableSet S := by
    dsimp [S]
    exact hLmeas.preimage Complex.measurableEquivRealProd.measurable
  have hSzero : (volume : Measure ℂ) S = 0 := by
    calc
      (volume : Measure ℂ) S =
          (Measure.map Complex.measurableEquivRealProd (volume : Measure ℂ)) L := by
        simpa [S] using (Measure.map_apply hE.measurable hLmeas).symm
      _ = (volume : Measure (ℝ × ℝ)) L := by rw [hE.map_eq]
      _ = 0 := hLzero
  have hlineTarget : L ⊆ d.target := hlineV.trans hVtarget
  have hHcompact : IsCompact H := by
    dsimp [H]
    exact hLcompact.image_of_continuousOn
      (d.symm.continuousOn.mono hlineTarget)
  have hHmeas : MeasurableSet H := hHcompact.isClosed.measurableSet
  have hHball : H ⊆ costaTorusProjection '' K := by
    rintro q ⟨y, hy, rfl⟩
    exact ⟨ψ y, hlineBall hy, hprojection y (hlineV hy)⟩
  have hφsmooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (E ⁻¹' V) :=
    hψ.comp_continuousLinearMap (E : ℂ →L[ℝ] (ℝ × ℝ))
  have hSsub : S ⊆ E ⁻¹' V := by
    rintro z hz
    exact hlineV hz
  have hφwithin : ∀ z ∈ S,
      HasFDerivWithinAt φ (fderiv ℝ φ z) S z := by
    intro z hz
    have hzV : z ∈ E ⁻¹' V := hSsub hz
    have hdiff : DifferentiableAt ℝ φ z :=
      (hφsmooth.differentiableOn (by norm_num) z hzV).differentiableAt
        ((hVopen.preimage E.continuous).mem_nhds hzV)
    exact hdiff.hasFDerivAt.hasFDerivWithinAt
  have hφimageZero : (volume : Measure ℂ) (φ '' S) = 0 := by
    have hbound := MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv
      (volume : Measure ℂ) hSmeas hφwithin
    have hsetIntegral :
        ∫⁻ z in S, ENNReal.ofReal |(fderiv ℝ φ z).det|
          ∂(volume : Measure ℂ) = 0 := by
      rw [Measure.restrict_eq_zero.mpr hSzero]
      exact MeasureTheory.lintegral_zero_measure _
    exact le_antisymm (hbound.trans_eq hsetIntegral) bot_le
  have hφimage : φ '' S = ψ '' L := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨Complex.measurableEquivRealProd w, hw, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨Complex.measurableEquivRealProd.symm y, ?_, ?_⟩
      · exact hy
      · simp [φ, E]
  have hsource : K ∩ costaTorusProjection ⁻¹' H = φ '' S := by
    ext z
    constructor
    · rintro ⟨hzK, hzH⟩
      obtain ⟨y, hyL, hzy⟩ := hzH
      have hψK : ψ y ∈ K := hlineBall hyL
      have hπψ := hprojection y (hlineV hyL)
      have hzy' : costaTorusProjection z = costaTorusProjection (ψ y) :=
        hzy.symm.trans hπψ.symm
      have hzEq := costaTorusProjection_injOn_quarter_ball
        (ψ (ε, 0)) hzK hψK hzy'
      rw [hzEq]
      refine ⟨Complex.measurableEquivRealProd.symm y, ?_, ?_⟩
      · exact hyL
      · simp [φ, E]
    · rintro ⟨w, hwS, rfl⟩
      have hyL : Complex.measurableEquivRealProd w ∈ L := hwS
      refine ⟨hlineBall hyL, ?_⟩
      exact ⟨Complex.measurableEquivRealProd w, hyL,
        (hprojection _ (hlineV hyL)).symm⟩
  let μK := (volume : Measure ℂ).restrict
    (K ∩ costaTorusProjection ⁻¹' H)
  have hmp := costaTorusProjection_measurePreserving_quarter_ball_restrict
    (ψ (ε, 0)) hHmeas
  have hHmeas' : MeasurableSet (costaTorusProjection ⁻¹' H) :=
    hHmeas.preimage hmp.measurable
  have hmass : costaTorusHaarProbability H = (volume : Measure ℂ) (φ '' S) := by
    calc
      costaTorusHaarProbability H =
          (costaTorusHaarProbability.restrict
            ((costaTorusProjection '' K) ∩ H)) H := by
        rw [Measure.restrict_apply hHmeas]
        simp [Set.inter_eq_right.mpr hHball]
      _ = (Measure.map costaTorusProjection μK) H := by
        rw [hmp.map_eq]
      _ = μK (costaTorusProjection ⁻¹' H) :=
        Measure.map_apply hmp.measurable hHmeas
      _ = (volume : Measure ℂ)
          (K ∩ costaTorusProjection ⁻¹' H) := by
        rw [Measure.restrict_apply hHmeas']
        simp [Set.inter_left_comm]
      _ = (volume : Measure ℂ) (φ '' S) := by rw [hsource]
  rw [hmass, hφimageZero]

/-- The normal segment's Haar-nullity transfers to the exact flat-area measure
on the physical carrier when the chart records the physical boundary level. -/
theorem costaBoundaryNormalSegment_flatArea_null
    (ε r : ℝ) (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (hVopen : IsOpen V) (hVtarget : V ⊆ d.target)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ V)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y)
    (hside : ∀ p ∈ d.source,
      p ∈ frontier (costaPhysicalHoleDomain ε) ↔ (d p).1 = ε)
    (hlineV : ({ε} : Set ℝ) ×ˢ Icc (-r) r ⊆ V)
    (hlineBall : Set.MapsTo ψ (({ε} : Set ℝ) ×ˢ Icc (-r) r)
      (Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ))) :
    (costaPhysicalHoleFlatAreaMeasure ε)
      (Subtype.val ⁻¹' (d.symm '' (({ε} : Set ℝ) ×ˢ Icc (-r) r))) = 0 := by
  classical
  let L : Set (ℝ × ℝ) := ({ε} : Set ℝ) ×ˢ Icc (-r) r
  let H : Set CostaParameterTorus := d.symm '' L
  have hHhaar := costaBoundaryNormalSegment_torusHaar_null
    d ε r V ψ hVopen hVtarget hψ hprojection hlineV hlineBall
  have hLcompact : IsCompact L := by
    dsimp [L]
    exact isCompact_singleton.prod isCompact_Icc
  have hLmeas : MeasurableSet L := by
    dsimp [L]
    exact MeasurableSet.prod (measurableSet_singleton ε) measurableSet_Icc
  have hLtarget : L ⊆ d.target := hlineV.trans hVtarget
  have hHcompact : IsCompact H := by
    dsimp [H]
    exact hLcompact.image_of_continuousOn
      (d.symm.continuousOn.mono hLtarget)
  have hHmeas : MeasurableSet H := hHcompact.isClosed.measurableSet
  have hHdomain : H ⊆ costaPhysicalHoleDomain ε := by
    rintro p ⟨y, hy, rfl⟩
    have hySource : d.symm y ∈ d.source := d.map_target (hVtarget (hlineV hy))
    have hcoord : (d (d.symm y)).1 = ε := by
      rw [d.right_inv (hVtarget (hlineV hy))]
      exact Set.mem_singleton_iff.mp hy.1
    have hfront : d.symm y ∈ frontier (costaPhysicalHoleDomain ε) :=
      (hside (d.symm y) hySource).2 hcoord
    exact (costaPhysicalHoleDomain_isClosed ε).frontier_subset hfront
  have hcarrierMass :
      (costaPhysicalHoleFlatAreaMeasure ε) (Subtype.val ⁻¹' H) =
        costaTorusHaarProbability H := by
    let D := costaPhysicalHoleDomain ε
    let i : CostaPhysicalHoleCarrier ε → CostaParameterTorus := fun x => x.val
    have hD : MeasurableSet D := (costaPhysicalHoleDomain_isClosed ε).measurableSet
    have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hD
    calc
      _ = (costaPhysicalHoleFlatAreaMeasure ε).map i H := by
        rw [Measure.map_apply_of_aemeasurable hi.measurable.aemeasurable hHmeas]
      _ = (costaTorusHaarProbability.restrict D) H := by
        rw [costaPhysicalHoleFlatAreaMeasure_map_subtypeVal]
      _ = costaTorusHaarProbability H := by
        rw [Measure.restrict_apply hHmeas, Set.inter_eq_left.mpr hHdomain]
  simpa [H] using hcarrierMass.trans hHhaar


/-- A bounded map from the shifted chart patch to the actual flat-area
carrier patch. It is assembled from the exact affine chart change, the upper
Jacobian measure estimate, and the carrier's subtype measure identity. -/
noncomputable def costaBoundaryShiftedLpToCarrierPatch
    (ε r : ℝ) (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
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
        (Complex.equivRealProdCLM.symm y)).det| ≤ j₁)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε) :
    Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict
      (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r)) →L[ℝ]
      Lp ℝ 2 ((costaPhysicalHoleFlatAreaMeasure ε).restrict
        (Subtype.val ⁻¹' (d.symm '' costaBoundaryCoordinateBox ε r))) := by
  classical
  let B := costaBoundaryCoordinateBox ε r
  let T := costaBoundaryChartToUpperPlane ε
  let A := T '' B
  let U := d.symm '' B
  let C : Set (CostaPhysicalHoleCarrier ε) := Subtype.val ⁻¹' U
  let μB := (volume : Measure (ℝ × ℝ)).restrict B
  let νU := costaTorusHaarProbability.restrict U
  let μC := (costaPhysicalHoleFlatAreaMeasure ε).restrict C
  have hBmeas : MeasurableSet B := (costaBoundaryCoordinateBox_isOpen ε r).measurableSet
  have hAmeas : MeasurableSet A := by
    dsimp [A, T, B]
    exact (costaBoundaryChartToUpperPlane ε).isOpenMap _
      (costaBoundaryCoordinateBox_isOpen ε r) |>.measurableSet
  have hTglobal : MeasurePreserving T
      (volume : Measure (ℝ × ℝ)) (volume : Measure CoordinatePlane) :=
    MeasurePreserving.symm T.symm.toMeasurableEquiv
      (costaBoundaryChartToUpperPlane_measurePreserving_local ε)
  have hTpre : T ⁻¹' A = B := by
    ext y
    simp [A, B, T]
  have hTpatch : MeasurePreserving T μB ((volume : Measure CoordinatePlane).restrict A) := by
    have h := hTglobal.restrict_preimage hAmeas
    simpa [μB, hTpre] using h
  let R : Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict A) →L[ℝ]
      Lp ℝ 2 μB :=
    (Lp.compMeasurePreservingₗᵢ ℝ T
      hTpatch).toContinuousLinearMap
  have hmap := costaBoundaryCoordinateBox_torusMap_le_smul
    d ε r V ψ c hc hboxV hVopen hVtarget hψ hprojection hbilip
    hψball j₁ (by
      intro y hy
      exact hjacUpper y hy)
  let σ : CostaParameterTorus → (ℝ × ℝ) := U.piecewise d (fun _ => 0)
  have hUopen : IsOpen U := by
    dsimp [U, B]
    exact d.isOpen_image_symm_of_subset_target
      (costaBoundaryCoordinateBox_isOpen ε r) (hboxV.trans hVtarget)
  have hUmeas : MeasurableSet U := hUopen.measurableSet
  have hUsource : U ⊆ d.source := by
    rintro q ⟨y, hy, rfl⟩
    exact d.map_target (hVtarget (hboxV hy))
  have hσ : Measurable σ := by
    have hdOn : ContinuousOn d U := d.continuousOn.mono hUsource
    exact ContinuousOn.measurable_piecewise hdOn continuousOn_const hUmeas
  have hσeq : Measure.map σ νU = Measure.map d νU := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem hUmeas] with q hq
    simp [σ, hq]
  have hmapσ : Measure.map σ νU ≤ ENNReal.ofReal j₁ • μB := by
    simpa [σ, U, B, νU, μB, hσeq] using hmap
  let P : Lp ℝ 2 μB →L[ℝ] Lp ℝ 2 (Measure.map σ νU) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hmapσ
  have hMPσ : MeasurePreserving σ νU (Measure.map σ νU) := ⟨hσ, rfl⟩
  let Q : Lp ℝ 2 (Measure.map σ νU) →L[ℝ] Lp ℝ 2 νU :=
    (Lp.compMeasurePreservingₗᵢ ℝ σ hMPσ).toContinuousLinearMap
  let D := costaPhysicalHoleDomain ε
  let val : CostaPhysicalHoleCarrier ε → CostaParameterTorus := Subtype.val
  have hD : MeasurableSet D := (costaPhysicalHoleDomain_isClosed ε).measurableSet
  have hval : MeasurableEmbedding val := MeasurableEmbedding.subtype_coe hD
  have hflat : MeasurePreserving val (costaPhysicalHoleFlatAreaMeasure ε)
      (costaTorusHaarProbability.restrict D) :=
    ⟨hval.measurable, costaPhysicalHoleFlatAreaMeasure_map_subtypeVal ε⟩
  have hflatC := hflat.restrict_preimage hUmeas
  have htarget : (costaTorusHaarProbability.restrict D).restrict U = νU := by
    rw [Measure.restrict_restrict hUmeas]
    congr 1
    exact Set.inter_eq_left.mpr hchartDomain
  have hvalMP : MeasurePreserving val μC νU := by
    refine ⟨hval.measurable, ?_⟩
    exact hflatC.map_eq.trans htarget
  let W : Lp ℝ 2 νU →L[ℝ] Lp ℝ 2 μC :=
    (Lp.compMeasurePreservingₗᵢ ℝ val hvalMP).toContinuousLinearMap
  exact W.comp (Q.comp (P.comp R))

/-- The shifted-to-carrier map reads a coordinate function at the actual
boundary chart value, almost everywhere on the physical carrier patch. -/
theorem costaBoundaryShiftedLpToCarrierPatch_coe_ae
    (ε r : ℝ) (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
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
        (Complex.equivRealProdCLM.symm y)).det| ≤ j₁)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε)
    (g : Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict
      (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r))) :
    (costaBoundaryShiftedLpToCarrierPatch ε r d V ψ c hc hboxV
      hVopen hVtarget hψ hprojection hbilip hψball j₁ hjacUpper
      hchartDomain g : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[
        (costaPhysicalHoleFlatAreaMeasure ε).restrict
          (Subtype.val ⁻¹' (d.symm '' costaBoundaryCoordinateBox ε r))]
      fun x => g (costaBoundaryChartToUpperPlane ε (d x.val)) := by
  classical
  let B := costaBoundaryCoordinateBox ε r
  let T := costaBoundaryChartToUpperPlane ε
  let A := T '' B
  let U := d.symm '' B
  let C : Set (CostaPhysicalHoleCarrier ε) := Subtype.val ⁻¹' U
  let μB := (volume : Measure (ℝ × ℝ)).restrict B
  let νU := costaTorusHaarProbability.restrict U
  let μC := (costaPhysicalHoleFlatAreaMeasure ε).restrict C
  let hTglobal : MeasurePreserving T
      (volume : Measure (ℝ × ℝ)) (volume : Measure CoordinatePlane) :=
    MeasurePreserving.symm T.symm.toMeasurableEquiv
      (costaBoundaryChartToUpperPlane_measurePreserving_local ε)
  have hAmeas : MeasurableSet A := by
    dsimp [A, T, B]
    exact (costaBoundaryChartToUpperPlane ε).isOpenMap _
      (costaBoundaryCoordinateBox_isOpen ε r) |>.measurableSet
  have hTpre : T ⁻¹' A = B := by
    ext y
    simp [A, B, T]
  have hTpatch : MeasurePreserving T μB ((volume : Measure CoordinatePlane).restrict A) := by
    have h := hTglobal.restrict_preimage hAmeas
    simpa [μB, hTpre] using h
  let R : Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict A) →L[ℝ]
      Lp ℝ 2 μB :=
    (Lp.compMeasurePreservingₗᵢ ℝ T hTpatch).toContinuousLinearMap
  have hmap := costaBoundaryCoordinateBox_torusMap_le_smul
    d ε r V ψ c hc hboxV hVopen hVtarget hψ hprojection hbilip
    hψball j₁ hjacUpper
  let σ : CostaParameterTorus → (ℝ × ℝ) := U.piecewise d (fun _ => 0)
  have hUopen : IsOpen U := by
    dsimp [U, B]
    exact d.isOpen_image_symm_of_subset_target
      (costaBoundaryCoordinateBox_isOpen ε r) (hboxV.trans hVtarget)
  have hUmeas : MeasurableSet U := hUopen.measurableSet
  have hUsource : U ⊆ d.source := by
    rintro q ⟨y, hy, rfl⟩
    exact d.map_target (hVtarget (hboxV hy))
  have hσ : Measurable σ := by
    have hdOn : ContinuousOn d U := d.continuousOn.mono hUsource
    exact ContinuousOn.measurable_piecewise hdOn continuousOn_const hUmeas
  have hσeq : Measure.map σ νU = Measure.map d νU := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem hUmeas] with q hq
    simp [σ, hq]
  have hmapσ : Measure.map σ νU ≤ ENNReal.ofReal j₁ • μB := by
    simpa [σ, U, B, νU, μB, hσeq] using hmap
  let P : Lp ℝ 2 μB →L[ℝ] Lp ℝ 2 (Measure.map σ νU) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hmapσ
  have hMPσ : MeasurePreserving σ νU (Measure.map σ νU) := ⟨hσ, rfl⟩
  let Q : Lp ℝ 2 (Measure.map σ νU) →L[ℝ] Lp ℝ 2 νU :=
    (Lp.compMeasurePreservingₗᵢ ℝ σ hMPσ).toContinuousLinearMap
  let D := costaPhysicalHoleDomain ε
  let val : CostaPhysicalHoleCarrier ε → CostaParameterTorus := Subtype.val
  have hD : MeasurableSet D := (costaPhysicalHoleDomain_isClosed ε).measurableSet
  have hval : MeasurableEmbedding val := MeasurableEmbedding.subtype_coe hD
  have hflat : MeasurePreserving val (costaPhysicalHoleFlatAreaMeasure ε)
      (costaTorusHaarProbability.restrict D) :=
    ⟨hval.measurable, costaPhysicalHoleFlatAreaMeasure_map_subtypeVal ε⟩
  have hflatC := hflat.restrict_preimage hUmeas
  have htarget : (costaTorusHaarProbability.restrict D).restrict U = νU := by
    rw [Measure.restrict_restrict hUmeas]
    congr 1
    exact Set.inter_eq_left.mpr hchartDomain
  have hvalMP : MeasurePreserving val μC νU := by
    refine ⟨hval.measurable, ?_⟩
    exact hflatC.map_eq.trans htarget
  let W : Lp ℝ 2 νU →L[ℝ] Lp ℝ 2 μC :=
    (Lp.compMeasurePreservingₗᵢ ℝ val hvalMP).toContinuousLinearMap
  let Aop : Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict A) →L[ℝ]
      Lp ℝ 2 μC := W.comp (Q.comp (P.comp R))
  change (Aop g : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[μC]
    fun x => g (T (d x.val))
  have hR : (R g : ℝ × ℝ → ℝ) =ᵐ[μB] fun y => g (T y) := by
    change (Lp.compMeasurePreserving T hTpatch g : ℝ × ℝ → ℝ) =ᵐ[μB] _
    exact Lp.coeFn_compMeasurePreserving g hTpatch
  have hP : (P (R g) : ℝ × ℝ → ℝ) =ᵐ[Measure.map σ νU] (R g : ℝ × ℝ → ℝ) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hmapσ (R g)
  have hQ : (Q (P (R g)) : CostaParameterTorus → ℝ) =ᵐ[νU]
      fun q => (P (R g) : ℝ × ℝ → ℝ) (σ q) := by
    change (Lp.compMeasurePreserving σ hMPσ (P (R g)) : CostaParameterTorus → ℝ) =ᵐ[νU] _
    exact Lp.coeFn_compMeasurePreserving (P (R g)) hMPσ
  have hPcomp := hMPσ.quasiMeasurePreserving.ae_eq_comp hP
  have hRac := (Measure.absolutelyContinuous_of_le_smul hmapσ).ae_eq hR
  have hRcomp := hMPσ.quasiMeasurePreserving.ae_eq_comp hRac
  have hQread : (Q (P (R g)) : CostaParameterTorus → ℝ) =ᵐ[νU]
      fun q => g (T (d q)) := by
    filter_upwards [hQ, hPcomp, hRcomp, ae_restrict_mem hUmeas] with q hqQ hqP hqR hqU
    calc
      Q (P (R g)) q = P (R g) (σ q) := hqQ
      _ = R g (σ q) := hqP
      _ = g (T (σ q)) := by simpa only [Function.comp_apply] using hqR
      _ = g (T (d q)) := by simp [σ, hqU]
  have hW : (W (Q (P (R g))) : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[μC]
      fun x => (Q (P (R g))) (val x) := by
    change (Lp.compMeasurePreserving val hvalMP (Q (P (R g))) :
      CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[μC] _
    exact Lp.coeFn_compMeasurePreserving (Q (P (R g))) hvalMP
  have hQcomp := hvalMP.quasiMeasurePreserving.ae_eq_comp hQread
  filter_upwards [hW, hQcomp] with x hxW hxQ
  exact hxW.trans hxQ

/-- Almost everywhere equality on the shifted chart patch descends through
the upper-Jacobian map to the flat-area carrier patch. -/
theorem costaBoundaryShiftedLpToCarrierPatch_ae_congr
    (ε r : ℝ) (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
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
        (Complex.equivRealProdCLM.symm y)).det| ≤ j₁)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε)
    (g₁ : Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict
      (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r)))
    (f : CoordinatePlane → ℝ)
    (hEq : (g₁ : CoordinatePlane → ℝ) =ᵐ[
      (volume : Measure CoordinatePlane).restrict
        (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r)] f) :
    (costaBoundaryShiftedLpToCarrierPatch ε r d V ψ c hc hboxV hVopen
      hVtarget hψ hprojection hbilip hψball j₁ hjacUpper hchartDomain g₁ :
        CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[
          (costaPhysicalHoleFlatAreaMeasure ε).restrict
            (Subtype.val ⁻¹' (d.symm '' costaBoundaryCoordinateBox ε r))]
      fun x => f (costaBoundaryChartToUpperPlane ε (d x.val)) := by
  classical
  let B := costaBoundaryCoordinateBox ε r
  let T := costaBoundaryChartToUpperPlane ε
  let A := T '' B
  let U := d.symm '' B
  let C : Set (CostaPhysicalHoleCarrier ε) := Subtype.val ⁻¹' U
  let μB := (volume : Measure (ℝ × ℝ)).restrict B
  let νU := costaTorusHaarProbability.restrict U
  let μC := (costaPhysicalHoleFlatAreaMeasure ε).restrict C
  have hTglobal : MeasurePreserving T
      (volume : Measure (ℝ × ℝ)) (volume : Measure CoordinatePlane) :=
    MeasurePreserving.symm T.symm.toMeasurableEquiv
      (costaBoundaryChartToUpperPlane_measurePreserving_local ε)
  have hAmeas : MeasurableSet A := by
    dsimp [A, T, B]
    exact (costaBoundaryChartToUpperPlane ε).isOpenMap _
      (costaBoundaryCoordinateBox_isOpen ε r) |>.measurableSet
  have hTpre : T ⁻¹' A = B := by
    ext y
    simp [A, B, T]
  have hTpatch : MeasurePreserving T μB ((volume : Measure CoordinatePlane).restrict A) := by
    have h := hTglobal.restrict_preimage hAmeas
    simpa [μB, hTpre] using h
  have hmap := costaBoundaryCoordinateBox_torusMap_le_smul
    d ε r V ψ c hc hboxV hVopen hVtarget hψ hprojection hbilip
    hψball j₁ hjacUpper
  have hUopen : IsOpen U := by
    dsimp [U, B]
    exact d.isOpen_image_symm_of_subset_target
      (costaBoundaryCoordinateBox_isOpen ε r) (hboxV.trans hVtarget)
  have hUmeas : MeasurableSet U := hUopen.measurableSet
  have hUsource : U ⊆ d.source := by
    rintro q ⟨y, hy, rfl⟩
    exact d.map_target (hVtarget (hboxV hy))
  let σ : CostaParameterTorus → (ℝ × ℝ) := U.piecewise d (fun _ => 0)
  have hσ : Measurable σ := by
    have hdOn : ContinuousOn d U := d.continuousOn.mono hUsource
    exact ContinuousOn.measurable_piecewise hdOn continuousOn_const hUmeas
  have hσeq : Measure.map σ νU = Measure.map d νU := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem hUmeas] with q hq
    simp [σ, hq]
  have hmapσ : Measure.map σ νU ≤ ENNReal.ofReal j₁ • μB := by
    simpa [σ, U, B, νU, μB, hσeq] using hmap
  let D := costaPhysicalHoleDomain ε
  let val : CostaPhysicalHoleCarrier ε → CostaParameterTorus := Subtype.val
  have hD : MeasurableSet D := (costaPhysicalHoleDomain_isClosed ε).measurableSet
  have hval : MeasurableEmbedding val := MeasurableEmbedding.subtype_coe hD
  have hflat : MeasurePreserving val (costaPhysicalHoleFlatAreaMeasure ε)
      (costaTorusHaarProbability.restrict D) :=
    ⟨hval.measurable, costaPhysicalHoleFlatAreaMeasure_map_subtypeVal ε⟩
  have hflatC := hflat.restrict_preimage hUmeas
  have htarget : (costaTorusHaarProbability.restrict D).restrict U = νU := by
    rw [Measure.restrict_restrict hUmeas]
    congr 1
    exact Set.inter_eq_left.mpr hchartDomain
  have hvalMP : MeasurePreserving val μC νU := by
    refine ⟨hval.measurable, ?_⟩
    exact hflatC.map_eq.trans htarget
  have hHmap : Measure.map (fun x => σ (val x)) μC = Measure.map σ νU := by
    change Measure.map (σ ∘ val) μC = _
    rw [← Measure.map_map hσ hvalMP.measurable, hvalMP.map_eq]
  let H : CostaPhysicalHoleCarrier ε → (ℝ × ℝ) := fun x => σ (val x)
  have hHmeas : Measurable H := hσ.comp hvalMP.measurable
  let F : CostaPhysicalHoleCarrier ε → CoordinatePlane :=
    T ∘ H
  have hFmeas : Measurable F := T.continuous.measurable.comp hHmeas
  have hFmap : Measure.map F μC = Measure.map T (Measure.map σ νU) := by
    change Measure.map (T ∘ H) μC = _
    rw [← Measure.map_map T.continuous.measurable hHmeas, hHmap]
  have hFbound : Measure.map F μC ≤ ENNReal.ofReal j₁ •
      ((volume : Measure CoordinatePlane).restrict A) := by
    calc
      Measure.map F μC = Measure.map T (Measure.map σ νU) := hFmap
      _ ≤ Measure.map T (ENNReal.ofReal j₁ • μB) :=
        Measure.map_mono hmapσ T.continuous.measurable
      _ = ENNReal.ofReal j₁ • Measure.map T μB := by rw [Measure.map_smul _ T.continuous.measurable.aemeasurable]
      _ = ENNReal.ofReal j₁ •
          ((volume : Measure CoordinatePlane).restrict A) := by rw [hTpatch.map_eq]
  have hFMP : MeasurePreserving F μC (Measure.map F μC) := ⟨hFmeas, rfl⟩
  have hEqac := (Measure.absolutelyContinuous_of_le_smul hFbound).ae_eq hEq
  have hEqcomp := hFMP.quasiMeasurePreserving.ae_eq_comp hEqac
  have hcoe := costaBoundaryShiftedLpToCarrierPatch_coe_ae
    ε r d V ψ c hc hboxV hVopen hVtarget hψ hprojection hbilip hψball
    j₁ hjacUpper hchartDomain g₁
  change (costaBoundaryShiftedLpToCarrierPatch ε r d V ψ c hc hboxV
      hVopen hVtarget hψ hprojection hbilip hψball j₁ hjacUpper
      hchartDomain g₁ : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[μC]
    fun x => f (T (d x.val))
  filter_upwards [hcoe, hEqcomp, ae_restrict_mem (hUmeas.preimage hval.measurable)]
    with x hxcoe hxEq hxU
  have hxval : val x ∈ U := by simpa [C] using hxU
  have hsigma : σ (val x) = d (val x) := by simp [σ, hxval]
  calc
    costaBoundaryShiftedLpToCarrierPatch ε r d V ψ c hc hboxV hVopen
        hVtarget hψ hprojection hbilip hψball j₁ hjacUpper hchartDomain g₁ x
        = g₁ (T (d (val x))) := by simpa [F, H, hsigma] using hxcoe
    _ = f (T (d (val x))) := by simpa [F, H, hsigma] using hxEq

/-- Rellich compactness on the actual Costa half-box transfers to the
corresponding physical flat-area patch. The operator represents the original
completed value on that carrier patch. -/
theorem costaCompletedBoundaryChart_value_isCompactOperator_on_physicalPatch
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (r R : ℝ) (hr : 0 < r) (hroom : 2 * r < R)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψchart : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε R ⊆ V)
    (hclosureV : closure (costaBoundaryCoordinateBox ε R) ⊆ V)
    (hVopen : IsOpen V) (hVtarget : V ⊆ d.target)
    (hψchart : ContDiffOn ℝ (⊤ : ℕ∞) ψchart V)
    (hprojection : ∀ y ∈ V,
      costaTorusProjection (ψchart y) = d.symm y)
    (hbilip : ∀ y ∈ costaBoundaryCoordinateBox ε R,
      ∀ z ∈ costaBoundaryCoordinateBox ε R,
        (c / 2) * ‖y - z‖ ≤ ‖ψchart y - ψchart z‖)
    (hψball : Set.MapsTo ψchart (costaBoundaryCoordinateBox ε R)
      (Metric.ball (ψchart (ε, 0)) (1 / 4 : ℝ)))
    (hjac : ∀ y ∈ costaBoundaryCoordinateBox ε R,
      j₀ ≤ |(fderiv ℝ
        (ψchart ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det|)
    (j₁ : ℝ)
    (hjacUpper : ∀ y ∈ costaBoundaryCoordinateBox ε R,
      |(fderiv ℝ
        (ψchart ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det| ≤ j₁)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε R ⊆
      costaPhysicalHoleDomain ε)
    (q₀ : CostaParameterTorus) (hq₀ : q₀ ∈ costaPhysicalHoleDomain ε) :
    ∃ Q : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α →L[ℝ]
        Lp ℝ 2 ((costaPhysicalHoleFlatAreaMeasure ε).restrict
          (Subtype.val ⁻¹' (d.symm '' costaBoundaryCoordinateBox ε r))),
      IsCompactOperator Q ∧
      IsOpen ((Subtype.val : CostaPhysicalHoleCarrier ε → CostaParameterTorus) ⁻¹'
        (d.symm '' costaBoundaryCoordinateBox ε r)) ∧
      ∀ U₀, (Q U₀ : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[
          (costaPhysicalHoleFlatAreaMeasure ε).restrict
            (Subtype.val ⁻¹' (d.symm '' costaBoundaryCoordinateBox ε r))]
        fun q => costaArticlePhysicalHoleCompletedValueL2
          hHM ε hε ha hn α U₀ q := by
  classical
  have hR : 0 < R := by linarith
  have hrR : r ≤ R := le_of_lt (by linarith)
  have hr_lt_R : r < R := by linarith
  have hboxMono : costaBoundaryCoordinateBox ε r ⊆ costaBoundaryCoordinateBox ε R := by
    rw [costaBoundaryCoordinateBox]
    intro y hy
    rcases hy with ⟨⟨hy₁l, hy₁u⟩, ⟨hy₂l, hy₂u⟩⟩
    constructor
    · constructor <;> dsimp at * <;> linarith
    · constructor <;> dsimp at * <;> linarith
  have hboxVsmall : costaBoundaryCoordinateBox ε r ⊆ V := hboxMono.trans hboxV
  have hbilipsmall : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      ∀ z ∈ costaBoundaryCoordinateBox ε r,
        (c / 2) * ‖y - z‖ ≤ ‖ψchart y - ψchart z‖ := by
    intro y hy z hz
    exact hbilip y (hboxMono hy) z (hboxMono hz)
  have hψballsmall : Set.MapsTo ψchart (costaBoundaryCoordinateBox ε r)
      (Metric.ball (ψchart (ε, 0)) (1 / 4 : ℝ)) := by
    intro y hy
    exact hψball (hboxMono hy)
  have hjacsmall : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      j₀ ≤ |(fderiv ℝ
        (ψchart ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det| := by
    intro y hy
    exact hjac y (hboxMono hy)
  have hjacUppersmall : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      |(fderiv ℝ
        (ψchart ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det| ≤ j₁ := by
    intro y hy
    exact hjacUpper y (hboxMono hy)
  have hchartDomainsmall : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε := by
    rintro q ⟨y, hy, rfl⟩
    exact hchartDomain ⟨y, hboxMono hy, rfl⟩
  obtain ⟨S, hScompact, hSrep⟩ :=
    costaCompletedBoundaryChart_value_isCompactOperator_on_smallerBox
      hHM ε hε ha hn α r R hr hroom d V ψchart c j₀ hc hj₀ hboxV hclosureV
      hVopen hVtarget hψchart hprojection hbilip hψball hjac hchartDomain q₀ hq₀
  let P := costaBoundaryShiftedLpToCarrierPatch ε r d V ψchart c hc
    hboxVsmall hVopen hVtarget hψchart hprojection hbilipsmall hψballsmall
    j₁ hjacUppersmall hchartDomainsmall
  let Q := P.comp S
  have hQcompact : IsCompactOperator Q := hScompact.clm_comp P
  have hBopen : IsOpen (costaBoundaryCoordinateBox ε r) :=
    costaBoundaryCoordinateBox_isOpen ε r
  have hUopen : IsOpen (d.symm '' costaBoundaryCoordinateBox ε r) :=
    d.isOpen_image_symm_of_subset_target hBopen (hboxVsmall.trans hVtarget)
  have hCopen : IsOpen ((Subtype.val :
      CostaPhysicalHoleCarrier ε → CostaParameterTorus) ⁻¹'
      (d.symm '' costaBoundaryCoordinateBox ε r)) :=
    hUopen.preimage continuous_subtype_val
  refine ⟨Q, hQcompact, hCopen, ?_⟩
  intro U₀
  let F := costaArticlePhysicalHoleCompletedValueL2 hHM ε hε ha hn α U₀
  let J := costaArticlePhysicalHoleCompletedBoundaryChartJetL2_operator
    hHM ε hε ha hn α R hR d V ψchart c j₀ hc hj₀ hboxV hclosureV
    hVopen hVtarget hψchart hprojection hbilip hψball hjac hchartDomain q₀ hq₀
  have hJrepLarge : ((J U₀).1 : ℝ × ℝ → ℝ) =ᵐ[
      (volume : Measure (ℝ × ℝ)).restrict (costaBoundaryCoordinateBox ε R)]
      costaBoundaryCoordinateBoxCarrierReading d ε R hchartDomain F := by
    change (costaArticlePhysicalHoleCompletedValueL2_boundaryChart_operator
        hHM ε hε ha hn α R d V ψchart c j₀ hc hj₀ hboxV hVopen hVtarget
        hψchart hprojection hbilip hψball hjac hchartDomain q₀ hq₀ U₀ :
        ℝ × ℝ → ℝ) =ᵐ[
          (volume : Measure (ℝ × ℝ)).restrict
            (costaBoundaryCoordinateBox ε R)]
        costaBoundaryCoordinateBoxCarrierReading d ε R hchartDomain F
    exact costaArticlePhysicalHoleCompletedValueL2_boundaryChart_operator_coe_ae
      hHM ε hε ha hn α R d V ψchart c j₀ hc hj₀ hboxV hVopen hVtarget
      hψchart hprojection hbilip hψball hjac hchartDomain q₀ hq₀ U₀
  let T := costaBoundaryChartToUpperPlane ε
  let B := costaBoundaryCoordinateBox ε r
  let A := T '' B
  let μB := (volume : Measure (ℝ × ℝ)).restrict B
  let μA := (volume : Measure CoordinatePlane).restrict A
  let μR := (volume : Measure (ℝ × ℝ)).restrict
    (costaBoundaryCoordinateBox ε R)
  have hμrR : μB ≤ μR := Measure.restrict_mono_set
    (volume : Measure (ℝ × ℝ)) hboxMono
  have hTglobal : MeasurePreserving T
      (volume : Measure (ℝ × ℝ)) (volume : Measure CoordinatePlane) :=
    MeasurePreserving.symm T.symm.toMeasurableEquiv
      (costaBoundaryChartToUpperPlane_measurePreserving_local ε)
  have hAmeas : MeasurableSet A := by
    dsimp [A, T, B]
    exact (costaBoundaryChartToUpperPlane ε).isOpenMap _ hBopen |>.measurableSet
  have hTpre : T ⁻¹' A = B := by
    ext y
    simp [A, B, T]
  have hTpatch : MeasurePreserving T μB μA := by
    have h := hTglobal.restrict_preimage hAmeas
    simpa [μB, μA, hTpre] using h
  have hTinv : MeasurePreserving T.symm μA μB :=
    MeasurePreserving.symm T.toMeasurableEquiv hTpatch
  have hJrepSmall := hJrepLarge.filter_mono (ae_mono hμrR)
  have hJshift : (fun x : CoordinatePlane => (J U₀).1 (T.symm x)) =ᵐ[μA]
      fun x => costaBoundaryCoordinateBoxCarrierReading d ε R hchartDomain
        F (T.symm x) :=
    hTinv.quasiMeasurePreserving.ae_eq_comp hJrepSmall
  have hSshift := hSrep U₀
  have hSreading : (S U₀ : CoordinatePlane → ℝ) =ᵐ[μA]
      fun x => costaBoundaryCoordinateBoxCarrierReading d ε R hchartDomain
        F (T.symm x) := hSshift.trans hJshift
  have hlocal := costaBoundaryShiftedLpToCarrierPatch_ae_congr
    ε r d V ψchart c hc hboxVsmall hVopen hVtarget hψchart hprojection
    hbilipsmall hψballsmall j₁ hjacUppersmall hchartDomainsmall
    (S U₀) (fun x => costaBoundaryCoordinateBoxCarrierReading d ε R
      hchartDomain F (T.symm x)) hSreading
  have hUopen' : IsOpen (d.symm '' B) := hUopen
  have hCmeas : MeasurableSet ((Subtype.val :
      CostaPhysicalHoleCarrier ε → CostaParameterTorus) ⁻¹' (d.symm '' B)) :=
    hUopen'.measurableSet.preimage measurable_subtype_coe
  change (Q U₀ : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[
      (costaPhysicalHoleFlatAreaMeasure ε).restrict
        (Subtype.val ⁻¹' (d.symm '' B))] F
  filter_upwards [hlocal, ae_restrict_mem hCmeas] with x hx hCx
  have hxval : x.val ∈ d.symm '' B := by simpa using hCx
  obtain ⟨y, hy, hxy⟩ := hxval
  have hdy : d x.val = y := by
    rw [← hxy]
    exact d.right_inv (hVtarget (hboxVsmall hy))
  have hsub : (⟨d.symm y, hchartDomain ⟨y, hboxMono hy, rfl⟩⟩ :
      CostaPhysicalHoleCarrier ε) = x := Subtype.ext hxy
  have hread : costaBoundaryCoordinateBoxCarrierReading d ε R
      hchartDomain F (d x.val) = F x := by
    rw [hdy]
    simp [costaBoundaryCoordinateBoxCarrierReading, hboxMono hy, hsub]
  have hx' : Q U₀ x = costaBoundaryCoordinateBoxCarrierReading d ε R
      hchartDomain F (d x.val) := by
    simpa [Q, P, T] using hx
  exact hx'.trans hread


/-- The completed physical value is compact on a relative open carrier patch
that contains each actual boundary point. In chart coordinates the patch is
an open rectangle crossing the boundary level; its carrier part differs from
the interior half-box only by the normal segment, whose exact flat-area
measure is zero. -/
theorem costa_exists_completedBoundaryValue_compact_relativeOpenBoundaryPatch
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM)
    (hεcoordinates : ε < (costa_exists_weighted_source_closed_boundary_coordinates_with_jacobian_bounds
      hHM).choose)
    (α : ℝ≥0) (q : CostaParameterTorus)
    (hq : q ∈ frontier (costaPhysicalHoleDomain ε)) :
    ∃ d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ),
      ∃ r : ℝ,
      ∃ U : Set (CostaPhysicalHoleCarrier ε),
        U = (Subtype.val : CostaPhysicalHoleCarrier ε → CostaParameterTorus) ⁻¹'
          (d.symm '' (d.target ∩
            (Ioo (ε - r) (ε + r) ×ˢ Ioo (-r) r))) ∧
        IsOpen U ∧
        (⟨q, (costaPhysicalHoleDomain_isClosed ε).frontier_subset hq⟩ :
          CostaPhysicalHoleCarrier ε) ∈ U ∧
        ∃ Q : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α →L[ℝ]
          Lp ℝ 2 ((costaPhysicalHoleFlatAreaMeasure ε).restrict U),
          IsCompactOperator Q ∧
          ∀ U₀, (Q U₀ : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[
              (costaPhysicalHoleFlatAreaMeasure ε).restrict U]
            fun x => costaArticlePhysicalHoleCompletedValueL2
              hHM ε hε ha hn α U₀ x := by
  classical
  obtain ⟨d, r₀, V, W, ψ, c, C, j₀, j₁, hr₀, hqs, hcenter, hd, hdi,
      hside, hdomainSide, hV, hVcenter, hVtarget, hboxW, hW, hWcenter, hWV,
      hψ, hproj, hclosedLift, hinteriorLift, hc, hC, hj₀, hj₁, hbounds, hpair,
      hball, hjac, _hchartOpen, _harea, _hcarrierArea, _hweighted, _hregular⟩ :=
    (costa_exists_weighted_source_closed_boundary_coordinates_with_jacobian_bounds
      hHM).choose_spec.2.2 ε hε hεcoordinates q hq
  let R : ℝ := r₀
  let r : ℝ := r₀ / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hroom : 2 * r < R := by dsimp [r, R]; linarith
  have hboxSub : costaBoundaryCoordinateBox ε R ⊆
      costaBoundaryCoordinateBox ε r₀ := fun _ hy => by simpa [R] using hy
  have hboxV : costaBoundaryCoordinateBox ε R ⊆ V :=
    fun y hy => hWV (hboxW (subset_closure (hboxSub hy)))
  have hboxMono : costaBoundaryCoordinateBox ε r ⊆
      costaBoundaryCoordinateBox ε R := by
    rw [costaBoundaryCoordinateBox]
    intro y hy
    rcases hy with ⟨⟨hy₁l, hy₁u⟩, ⟨hy₂l, hy₂u⟩⟩
    constructor
    · constructor <;> dsimp at * <;> linarith
    · constructor <;> dsimp at * <;> linarith
  have hclosureV : closure (costaBoundaryCoordinateBox ε R) ⊆ V := by
    intro y hy
    exact hWV (hboxW (by simpa [R] using hy))
  have hbilip : ∀ y ∈ costaBoundaryCoordinateBox ε R,
      ∀ z ∈ costaBoundaryCoordinateBox ε R,
        (c / 2) * ‖y - z‖ ≤ ‖ψ y - ψ z‖ := by
    intro y hy z hz
    exact (hpair y (by simpa [R] using hy) z (by simpa [R] using hz)).1
  have hψball : Set.MapsTo ψ (costaBoundaryCoordinateBox ε R)
      (Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ)) := by
    intro y hy
    exact hball (subset_closure (hboxSub hy))
  have hjacLower : ∀ y ∈ costaBoundaryCoordinateBox ε R,
      j₀ ≤ |(fderiv ℝ
        (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det| := by
    intro y hy
    exact (hjac y (by simpa [R] using hy)).1
  have hjacUpper : ∀ y ∈ costaBoundaryCoordinateBox ε R,
      |(fderiv ℝ
        (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det| ≤ j₁ := by
    intro y hy
    exact (hjac y (by simpa [R] using hy)).2
  have hchartDomain : d.symm '' costaBoundaryCoordinateBox ε R ⊆
      costaPhysicalHoleDomain ε := by
    rintro p ⟨y, hy, rfl⟩
    have hψphysical := hinteriorLift (by simpa [R] using hy)
    change costaTorusProjection (ψ y) ∈ interior (costaPhysicalHoleDomain ε)
      at hψphysical
    rw [hproj y (hboxV hy)] at hψphysical
    exact interior_subset hψphysical
  have hqDomain : q ∈ costaPhysicalHoleDomain ε :=
    (costaPhysicalHoleDomain_isClosed ε).frontier_subset hq
  obtain ⟨Q₀, hQ₀compact, _hQ₀open, hQ₀rep⟩ :=
    costaCompletedBoundaryChart_value_isCompactOperator_on_physicalPatch
      hHM ε hε ha hn α r R hr hroom d V ψ c j₀ hc hj₀ hboxV hclosureV
      hV hVtarget hψ hproj hbilip hψball hjacLower j₁ hjacUpper hchartDomain
      q hqDomain
  let O : Set (ℝ × ℝ) := Ioo (ε - r) (ε + r) ×ˢ Ioo (-r) r
  let A : Set (ℝ × ℝ) := d.target ∩ O
  let val : CostaPhysicalHoleCarrier ε → CostaParameterTorus := Subtype.val
  let U : Set (CostaPhysicalHoleCarrier ε) := val ⁻¹' (d.symm '' A)
  let C : Set (CostaPhysicalHoleCarrier ε) :=
    val ⁻¹' (d.symm '' costaBoundaryCoordinateBox ε r)
  let L : Set (ℝ × ℝ) := ({ε} : Set ℝ) ×ˢ Icc (-r) r
  let Cline : Set (CostaPhysicalHoleCarrier ε) := val ⁻¹' (d.symm '' L)
  have hLclosure : L ⊆ closure (costaBoundaryCoordinateBox ε r₀) := by
    rw [costaBoundaryCoordinateBox_closure ε r₀ hr₀]
    intro y hy
    change y.1 ∈ Icc ε (ε + r₀) ∧ y.2 ∈ Icc (-r₀) r₀
    rcases hy with ⟨hy₁, hy₂⟩
    constructor
    · have hy₁' : y.1 = ε := Set.mem_singleton_iff.mp hy₁
      rw [hy₁']
      constructor <;> linarith
    · rcases hy₂ with ⟨hy₂l, hy₂u⟩
      dsimp [r] at hy₂l hy₂u ⊢
      constructor <;> linarith
  have hclosureV₀ : closure (costaBoundaryCoordinateBox ε r₀) ⊆ V := by
    simpa [R] using hclosureV
  have hlineV : L ⊆ V := hLclosure.trans hclosureV₀
  have hlineBall : Set.MapsTo ψ L (Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ)) :=
    fun y hy => hball (hLclosure hy)
  have hlineNull := costaBoundaryNormalSegment_flatArea_null
    ε r d V ψ hV hVtarget hψ hproj hside hlineV hlineBall
  have hOopen : IsOpen O := by
    dsimp [O]
    exact isOpen_Ioo.prod isOpen_Ioo
  have hAopen : IsOpen A := d.open_target.inter hOopen
  have hAtarget : A ⊆ d.target := Set.inter_subset_left
  have hchartOpen : IsOpen (d.symm '' A) :=
    d.isOpen_image_symm_of_subset_target hAopen hAtarget
  have hUopen : IsOpen U := hchartOpen.preimage continuous_subtype_val
  have hcenterO : (ε, 0) ∈ O := by
    dsimp [O]
    constructor <;> constructor <;> dsimp [r] <;> linarith
  have hcenterTarget : (ε, 0) ∈ d.target := by
    rw [← hcenter]
    exact d.map_source hqs
  have hcenterA : (ε, 0) ∈ A := ⟨hcenterTarget, hcenterO⟩
  let xq : CostaPhysicalHoleCarrier ε := ⟨q, hqDomain⟩
  have hqU : xq ∈ U := by
    change q ∈ d.symm '' A
    refine ⟨(ε, 0), hcenterA, ?_⟩
    rw [← hcenter]
    exact d.left_inv hqs
  have hfail : {x : CostaPhysicalHoleCarrier ε | ¬ (x ∈ U ↔ x ∈ C)} ⊆ Cline := by
    intro x hx
    by_contra hxline
    apply hx
    constructor
    · intro hxU
      change x.val ∈ d.symm '' A at hxU
      obtain ⟨y, hyA, hxy⟩ := hxU
      have hyTarget : y ∈ d.target := hyA.1
      have hdy : d x.val = y := by
        rw [← hxy]
        exact d.right_inv hyTarget
      have hxsource : x.val ∈ d.source := hxy ▸ d.map_target hyTarget
      have hxDomain := hdomainSide x.val hxsource
      have hyLower : ε ≤ y.1 := by
        rw [← hdy]
        exact hxDomain.mp x.property
      rcases hyA.2 with ⟨hy₁, hy₂⟩
      by_cases hyEq : y.1 = ε
      · have hyLine : y ∈ L := by
          refine ⟨by simp [hyEq], ?_⟩
          exact ⟨le_of_lt hy₂.1, le_of_lt hy₂.2⟩
        have hxLine : x ∈ Cline := by
          change x.val ∈ d.symm '' L
          exact ⟨y, hyLine, hxy⟩
        exact False.elim (hxline hxLine)
      · have hyGt : ε < y.1 := lt_of_le_of_ne hyLower (Ne.symm hyEq)
        have hyBox : y ∈ costaBoundaryCoordinateBox ε r := by
          change y.1 ∈ Ioo ε (ε + r) ∧ y.2 ∈ Ioo (-r) r
          exact ⟨⟨hyGt, hy₁.2⟩, hy₂⟩
        change x.val ∈ d.symm '' costaBoundaryCoordinateBox ε r
        exact ⟨y, hyBox, hxy⟩
    · intro hxC
      change x.val ∈ d.symm '' costaBoundaryCoordinateBox ε r at hxC
      obtain ⟨y, hyBox, hxy⟩ := hxC
      have hyTarget : y ∈ d.target := hVtarget (hboxV (hboxMono hyBox))
      have hyO : y ∈ O := by
        change y.1 ∈ Ioo (ε - r) (ε + r) ∧ y.2 ∈ Ioo (-r) r
        exact ⟨⟨by linarith [hyBox.1.1, hr], hyBox.1.2⟩, hyBox.2⟩
      change x.val ∈ d.symm '' A
      exact ⟨y, ⟨hyTarget, hyO⟩, hxy⟩
  have hsetAE : U =ᵐ[costaPhysicalHoleFlatAreaMeasure ε] C := by
    apply ae_iff.mpr
    apply measure_mono_null ?_ hlineNull
    intro x hx
    apply hfail
    change ¬ (U x ↔ C x)
    intro hiff
    exact hx (propext hiff)
  have hμ : (costaPhysicalHoleFlatAreaMeasure ε).restrict U =
      (costaPhysicalHoleFlatAreaMeasure ε).restrict C :=
    Measure.restrict_congr_set hsetAE
  have hCtoU : (costaPhysicalHoleFlatAreaMeasure ε).restrict U ≤
      ENNReal.ofReal 1 • (costaPhysicalHoleFlatAreaMeasure ε).restrict C := by
    rw [hμ]
    simp
  let P : Lp ℝ 2 ((costaPhysicalHoleFlatAreaMeasure ε).restrict C) →L[ℝ]
      Lp ℝ 2 ((costaPhysicalHoleFlatAreaMeasure ε).restrict U) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hCtoU
  let Q : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α →L[ℝ]
      Lp ℝ 2 ((costaPhysicalHoleFlatAreaMeasure ε).restrict U) := P.comp Q₀
  have hQcompact : IsCompactOperator Q := hQ₀compact.clm_comp P
  refine ⟨d, r, U, rfl, hUopen, hqU, Q, hQcompact, ?_⟩
  intro U₀
  have hrep : (Q U₀ : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[
      (costaPhysicalHoleFlatAreaMeasure ε).restrict U]
      fun x => costaArticlePhysicalHoleCompletedValueL2
        hHM ε hε ha hn α U₀ x := by
    have hP := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hCtoU
      (Q₀ U₀)
    have hQ₀repU := (Measure.absolutelyContinuous_of_le_smul hCtoU).ae_eq
      (hQ₀rep U₀)
    exact hP.trans hQ₀repU
  exact hrep

end SteklovLean.Costa
