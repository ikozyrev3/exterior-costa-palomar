module

public import SteklovLean.Costa.ArticleBesselH1MeasureSobolev
public import SteklovLean.Costa.ArticleCompletedBoundaryChartWeakGradient
public import SteklovLean.Costa.ArticleLocalRellich
public import SteklovLean.Costa.ArticleWeakHEvenSobolev

@[expose] public section

/-! Transport the actual one-sided Costa chart jet to a standard upper
half-plane and reflect boundary-supported cutoffs. -/

noncomputable section

open MeasureTheory Set
open TemperedDistribution
open SteklovLean.WeakDeriv
open SteklovLean.AffineHaarWeakTransport
open SteklovLean.HalfSpaceW22Extension
open SteklovLean.HalfSpaceW22SeamClosure
open SteklovLean.Costa.ArticleWeakHEvenReflection
open SteklovLean.Costa.ArticleWeakHEvenSobolev
open scoped ContDiff NNReal Topology ENNReal

namespace SteklovLean.Costa

/-- Shift the normal coordinate of an actual Costa boundary box to zero and
read its two coordinates as the standard half-plane coordinate plane. -/
noncomputable def costaBoundaryChartToUpperPlane (ε : ℝ) :
    (ℝ × ℝ) ≃ₜ CoordinatePlane :=
  AffineHaarWeakTransport.affine
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
    (fun i : Fin 2 => if i = 0 then -ε else 0)

theorem costaBoundaryChartToUpperPlane_measurePreserving (ε : ℝ) :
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

/-- A compact-local weak derivative and its compact-local L² controls survive
the shifted coordinate change from a Costa box to the standard half-plane. -/
theorem costaWeakLineDerivAtOnLocallyL2_boundaryCoordinates
    {f g : ℝ × ℝ → ℝ} {v : ℝ × ℝ} {U : Set (ℝ × ℝ)} (ε : ℝ)
    (H : HasWeakLineDerivAtOnLocallyL2 (volume : Measure (ℝ × ℝ))
      f g v U) :
    HasWeakLineDerivAtOnLocallyL2 (volume : Measure CoordinatePlane)
      (f ∘ (costaBoundaryChartToUpperPlane ε).symm)
      (g ∘ (costaBoundaryChartToUpperPlane ε).symm)
      ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm v)
      (costaBoundaryChartToUpperPlane ε '' U) := by
  let E : (ℝ × ℝ) ≃L[ℝ] CoordinatePlane :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let a : CoordinatePlane := fun i : Fin 2 => if i = 0 then -ε else 0
  let T := costaBoundaryChartToUpperPlane ε
  have hweak := AffineHaarWeakTransport.weakLine_affine
    (volume : Measure (ℝ × ℝ)) (volume : Measure CoordinatePlane) E a H.1
  have hT : T = AffineHaarWeakTransport.affine E a := rfl
  have hpres := costaBoundaryChartToUpperPlane_measurePreserving ε
  refine ⟨?_, ?_⟩
  · change HasWeakLineDerivAtOn (volume : Measure CoordinatePlane)
      (f ∘ T.symm) (g ∘ T.symm) (E v) (T '' U)
    simpa [T, E, a, costaBoundaryChartToUpperPlane] using hweak
  intro K hK hKU
  change K ⊆ T '' U at hKU
  let K' := T.symm '' K
  have hK' : IsCompact K' := hK.image T.symm.continuous
  have hK'subset : K' ⊆ U := by
    rintro y ⟨z, hzK, rfl⟩
    rcases hKU hzK with ⟨x, hxU, hzx⟩
    rw [← hzx]
    simpa using hxU
  have hpre : T.symm ⁻¹' K' = K := by
    ext z
    constructor
    · rintro ⟨w, hwK, hweq⟩
      exact T.symm.injective hweq ▸ hwK
    · intro hzK
      exact ⟨z, hzK, rfl⟩
  have hmp := hpres.restrict_preimage hK'.measurableSet
  rw [hpre] at hmp
  rcases H.2 K' hK' hK'subset with ⟨hf, hg⟩
  exact ⟨hf.comp_measurePreserving hmp, hg.comp_measurePreserving hmp⟩

theorem memLp_comp_boundaryChart_restrict
    {f : ℝ × ℝ → ℝ} {B : Set (ℝ × ℝ)} (ε : ℝ)
    (hB : MeasurableSet B)
    (hf : MemLp f 2 ((volume : Measure (ℝ × ℝ)).restrict B)) :
    MemLp (f ∘ (costaBoundaryChartToUpperPlane ε).symm) 2
      ((volume : Measure CoordinatePlane).restrict
        (costaBoundaryChartToUpperPlane ε '' B)) := by
  let T := costaBoundaryChartToUpperPlane ε
  have hpre : T.symm ⁻¹' B = T '' B := by
    ext x
    constructor
    · intro hx
      exact ⟨T.symm x, hx, by simp⟩
    · rintro ⟨y, hy, hxy⟩
      have h : T.symm x = y := by
        apply T.injective
        simp [hxy]
      change T.symm x ∈ B
      rw [h]
      exact hy
  have hmp := costaBoundaryChartToUpperPlane_measurePreserving ε |>.restrict_preimage hB
  rw [hpre] at hmp
  exact hf.comp_measurePreserving hmp

theorem costaBoundaryChartToUpperPlane_map_fstAxis :
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (1, 0) : CoordinatePlane) =
      coordinateAxis 0 := by
  ext i
  fin_cases i <;>
    simp [coordinateAxis, ContinuousLinearEquiv.finTwoArrow_symm_apply]

theorem costaBoundaryChartToUpperPlane_map_sndAxis :
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (0, 1) : CoordinatePlane) =
      coordinateAxis 1 := by
  ext i
  fin_cases i <;>
    simp [coordinateAxis, ContinuousLinearEquiv.finTwoArrow_symm_apply]

abbrev costaPlaneL2 := Lp ℝ 2 (volume : Measure CoordinatePlane)
abbrev costaUpperPlaneL2 := Lp ℝ 2
  ((volume : Measure CoordinatePlane).restrict upperHalfPlane)
abbrev costaUpperWeakJetL2 := costaUpperPlaneL2 ×
  (costaUpperPlaneL2 × costaUpperPlaneL2)
abbrev costaPlaneWeakJetL2 := costaPlaneL2 ×
  (costaPlaneL2 × costaPlaneL2)

noncomputable def costaRestrictPlaneL2ToUpper :
    costaPlaneL2 →L[ℝ] costaUpperPlaneL2 := by
  let hdom : (volume : Measure CoordinatePlane).restrict upperHalfPlane ≤
      (1 : ℝ≥0∞) • (volume : Measure CoordinatePlane) := by
    simpa only [one_smul] using
      (Measure.restrict_le_self :
        (volume : Measure CoordinatePlane).restrict upperHalfPlane ≤ volume)
  exact Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) hdom

theorem costaRestrictPlaneL2ToUpper_coe_ae (u : costaPlaneL2) :
    (costaRestrictPlaneL2ToUpper u : CoordinatePlane → ℝ) =ᵐ[
      (volume : Measure CoordinatePlane).restrict upperHalfPlane]
      (u : CoordinatePlane → ℝ) := by
  let hdom : (volume : Measure CoordinatePlane).restrict upperHalfPlane ≤
      (1 : ℝ≥0∞) • (volume : Measure CoordinatePlane) := by
    simpa only [one_smul] using
      (Measure.restrict_le_self :
        (volume : Measure CoordinatePlane).restrict upperHalfPlane ≤ volume)
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp) hdom u).trans
    ((Measure.absolutelyContinuous_of_le_smul hdom).ae_eq Filter.EventuallyEq.rfl)

noncomputable def costaUpperMultiply
    (φ : CoordinatePlane → ℝ)
    (hφ : MemLp φ ⊤ (volume : Measure CoordinatePlane)) :
    costaUpperPlaneL2 →L[ℝ] costaUpperPlaneL2 :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL
    ((volume : Measure CoordinatePlane).restrict upperHalfPlane) ⊤ 2 2
    ((hφ.restrict upperHalfPlane).toLp φ)

theorem costaUpperMultiply_coe_ae
    (φ : CoordinatePlane → ℝ)
    (hφ : MemLp φ ⊤ (volume : Measure CoordinatePlane))
    (u : costaUpperPlaneL2) :
    (costaUpperMultiply φ hφ u : CoordinatePlane → ℝ) =ᵐ[
      (volume : Measure CoordinatePlane).restrict upperHalfPlane]
      fun x => φ x * (u : CoordinatePlane → ℝ) x := by
  have hφU := hφ.restrict upperHalfPlane
  have hmul := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder
    (hφU.toLp φ) u (r := 2)
  filter_upwards [hmul, hφU.coeFn_toLp] with x hmulx hφx
  exact hmulx.trans (by simp only [hφx, ContinuousLinearMap.mul_apply'])

theorem costaBoundaryChartToUpperPlane_restrictMeasurePreserving
    (ε r : ℝ) :
    MeasurePreserving (costaBoundaryChartToUpperPlane ε).symm
      ((volume : Measure CoordinatePlane).restrict
        (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r))
      ((volume : Measure (ℝ × ℝ)).restrict (costaBoundaryCoordinateBox ε r)) := by
  have hB : MeasurableSet (costaBoundaryCoordinateBox ε r) :=
    (costaBoundaryCoordinateBox_isOpen ε r).measurableSet
  have hpre : (costaBoundaryChartToUpperPlane ε).symm ⁻¹'
      costaBoundaryCoordinateBox ε r =
        costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r := by
    ext x
    constructor
    · intro hx
      exact ⟨(costaBoundaryChartToUpperPlane ε).symm x, hx, by simp⟩
    · rintro ⟨y, hy, hxy⟩
      have h : (costaBoundaryChartToUpperPlane ε).symm x = y := by
        apply (costaBoundaryChartToUpperPlane ε).injective
        simp [hxy]
      change (costaBoundaryChartToUpperPlane ε).symm x ∈
        costaBoundaryCoordinateBox ε r
      rw [h]
      exact hy
  have hmp := costaBoundaryChartToUpperPlane_measurePreserving ε |>.restrict_preimage hB
  rw [hpre] at hmp
  exact hmp

noncomputable def costaBoundaryChartL2ToShiftedPlaneL2
    (ε r : ℝ) :
    Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict
      (costaBoundaryCoordinateBox ε r)) →L[ℝ]
      Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict
        (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (costaBoundaryChartToUpperPlane ε).symm
    (costaBoundaryChartToUpperPlane_restrictMeasurePreserving ε r)).toContinuousLinearMap

noncomputable def costaShiftedPlaneL2ToUpperPlaneL2
    (ε r : ℝ) :
    Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict
      (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r)) →L[ℝ]
      costaUpperPlaneL2 := by
  let B := costaBoundaryCoordinateBox ε r
  let T := costaBoundaryChartToUpperPlane ε
  let W := T '' B
  let Z : Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict W) →ₗᵢ[ℝ]
      costaPlaneL2 := RestrictedL2ZeroExtension.zeroExtension volume
    (T.isOpenMap B (costaBoundaryCoordinateBox_isOpen ε r) |>.measurableSet)
  exact costaRestrictPlaneL2ToUpper.comp Z.toContinuousLinearMap

noncomputable def costaBoundaryChartL2ToUpperPlaneL2
    (ε r : ℝ) :
    Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict
      (costaBoundaryCoordinateBox ε r)) →L[ℝ] costaUpperPlaneL2 :=
  (costaShiftedPlaneL2ToUpperPlaneL2 ε r).comp
    (costaBoundaryChartL2ToShiftedPlaneL2 ε r)

theorem costaBoundaryChartL2ToUpperPlaneL2_coe_ae
    (ε r : ℝ) (u : Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict
      (costaBoundaryCoordinateBox ε r))) :
    (costaBoundaryChartL2ToUpperPlaneL2 ε r u : CoordinatePlane → ℝ) =ᵐ[
      (volume : Measure CoordinatePlane).restrict upperHalfPlane]
      fun x => (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r).indicator
        (fun x => (u : (ℝ × ℝ) → ℝ) ((costaBoundaryChartToUpperPlane ε).symm x)) x := by
  let B := costaBoundaryCoordinateBox ε r
  let T := costaBoundaryChartToUpperPlane ε
  let W := T '' B
  let Z : Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict W) →ₗᵢ[ℝ]
      costaPlaneL2 := RestrictedL2ZeroExtension.zeroExtension volume
    (T.isOpenMap B (costaBoundaryCoordinateBox_isOpen ε r) |>.measurableSet)
  let P := costaBoundaryChartL2ToShiftedPlaneL2 ε r
  let hMP := costaBoundaryChartToUpperPlane_restrictMeasurePreserving ε r
  have hP : (P u : CoordinatePlane → ℝ) =ᵐ[
      (volume : Measure CoordinatePlane).restrict W]
      fun x => (u : (ℝ × ℝ) → ℝ) (T.symm x) := by
    change (Lp.compMeasurePreserving T.symm hMP u : CoordinatePlane → ℝ) =ᵐ[
      (volume : Measure CoordinatePlane).restrict W] _
    exact Lp.coeFn_compMeasurePreserving u hMP
  have hZ : (Z (P u) : CoordinatePlane → ℝ) =ᵐ[volume]
      W.indicator (fun x => (u : (ℝ × ℝ) → ℝ) (T.symm x)) := by
    have hzero := RestrictedL2ZeroExtension.zeroExtension_coe_ae volume
      (T.isOpenMap B (costaBoundaryCoordinateBox_isOpen ε r) |>.measurableSet)
      (P u) Filter.EventuallyEq.rfl
    have hindicator :=
      (ae_eq_restrict_iff_indicator_ae_eq
        (T.isOpenMap B (costaBoundaryCoordinateBox_isOpen ε r) |>.measurableSet)).mp hP
    exact hzero.trans hindicator
  have hdom : (volume : Measure CoordinatePlane).restrict upperHalfPlane ≤
      (1 : ℝ≥0∞) • (volume : Measure CoordinatePlane) := by
    simpa only [one_smul] using
      (Measure.restrict_le_self :
        (volume : Measure CoordinatePlane).restrict upperHalfPlane ≤ volume)
  have hZU := (Measure.absolutelyContinuous_of_le_smul hdom).ae_eq hZ
  have hI := costaRestrictPlaneL2ToUpper_coe_ae (Z (P u))
  change (costaRestrictPlaneL2ToUpper (Z (P u)) : CoordinatePlane → ℝ) =ᵐ[
      (volume : Measure CoordinatePlane).restrict upperHalfPlane] _
  filter_upwards [hI, hZU] with x hIx hZx
  exact hIx.trans hZx


/-- A bounded linear operator from a jet on an actual Costa half-box to the
cutoff jet on the reflected plane. Its three slots are the value and the two
product-rule derivatives, transported by the shifted chart coordinates. -/
noncomputable def costaBoundaryChart_reflectedCutoffJetL2_operator
    (ε r : ℝ) (ψ : CoordinatePlane → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    (Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict
        (costaBoundaryCoordinateBox ε r)) ×
      (Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict
          (costaBoundaryCoordinateBox ε r)) ×
        Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict
          (costaBoundaryCoordinateBox ε r)))) →L[ℝ]
      PlaneWeakJetL2 := by
  let B := costaBoundaryCoordinateBox ε r
  let T := costaBoundaryChartToUpperPlane ε
  let W := T '' B
  let μB := (volume : Measure (ℝ × ℝ)).restrict B
  let μW := (volume : Measure CoordinatePlane).restrict W
  let P := costaBoundaryChartL2ToShiftedPlaneL2 ε r
  let I := costaShiftedPlaneL2ToUpperPlaneL2 ε r
  let hψtop : MemLp ψ ⊤ (volume : Measure CoordinatePlane) :=
    hψ.continuous.memLp_top_of_hasCompactSupport hψc volume
  let Mψ := costaUpperMultiply ψ hψtop
  let dψ₀ : CoordinatePlane → ℝ :=
    fun x => fderiv ℝ ψ x (coordinateAxis 0)
  let dψ₁ : CoordinatePlane → ℝ :=
    fun x => fderiv ℝ ψ x (coordinateAxis 1)
  have hdψ₀cont : Continuous dψ₀ := by
    exact (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdψ₁cont : Continuous dψ₁ := by
    exact (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdψ₀c : HasCompactSupport dψ₀ := by
    exact EuclideanClosable.hasCompactSupport_fderiv_apply hψc (coordinateAxis 0)
  have hdψ₁c : HasCompactSupport dψ₁ := by
    exact EuclideanClosable.hasCompactSupport_fderiv_apply hψc (coordinateAxis 1)
  let hdψ₀top : MemLp dψ₀ ⊤ (volume : Measure CoordinatePlane) :=
    hdψ₀cont.memLp_top_of_hasCompactSupport hdψ₀c volume
  let hdψ₁top : MemLp dψ₁ ⊤ (volume : Measure CoordinatePlane) :=
    hdψ₁cont.memLp_top_of_hasCompactSupport hdψ₁c volume
  let MD₀ := costaUpperMultiply dψ₀ hdψ₀top
  let MD₁ := costaUpperMultiply dψ₁ hdψ₁top
  let X := Lp ℝ 2 μW × (Lp ℝ 2 μW × Lp ℝ 2 μW)
  let fstX : X →L[ℝ] Lp ℝ 2 μW := ContinuousLinearMap.fst ℝ _ _
  let sndX : X →L[ℝ] (Lp ℝ 2 μW × Lp ℝ 2 μW) := ContinuousLinearMap.snd ℝ _ _
  let fstInner := ContinuousLinearMap.fst ℝ (Lp ℝ 2 μW) (Lp ℝ 2 μW)
  let sndInner := ContinuousLinearMap.snd ℝ (Lp ℝ 2 μW) (Lp ℝ 2 μW)
  let grad₀ := fstInner.comp sndX
  let grad₁ := sndInner.comp sndX
  let valMap := (Mψ.comp I).comp fstX
  let d₀Map := (Mψ.comp I).comp grad₀ + (MD₀.comp I).comp fstX
  let d₁Map := (Mψ.comp I).comp grad₁ + (MD₁.comp I).comp fstX
  let cutoffJet : X →L[ℝ] costaUpperWeakJetL2 :=
    valMap.prod (d₀Map.prod d₁Map)
  let XB := Lp ℝ 2 μB × (Lp ℝ 2 μB × Lp ℝ 2 μB)
  let fstXB : XB →L[ℝ] Lp ℝ 2 μB := ContinuousLinearMap.fst ℝ _ _
  let sndXB : XB →L[ℝ] (Lp ℝ 2 μB × Lp ℝ 2 μB) := ContinuousLinearMap.snd ℝ _ _
  let fstInnerB := ContinuousLinearMap.fst ℝ (Lp ℝ 2 μB) (Lp ℝ 2 μB)
  let sndInnerB := ContinuousLinearMap.snd ℝ (Lp ℝ 2 μB) (Lp ℝ 2 μB)
  let pullJet : XB →L[ℝ] X :=
    (P.comp fstXB).prod
      (((P.comp (fstInnerB.comp sndXB))).prod
        (P.comp (sndInnerB.comp sndXB)))
  exact ArticleWeakHEvenReflection.evenWeakJetExtensionLp.comp
    (cutoffJet.comp (pullJet :
      (Lp ℝ 2 μB × (Lp ℝ 2 μB × Lp ℝ 2 μB)) →L[ℝ] X))

/-- The operator reads its output as the explicit even-reflection jet of the
cutoff products, with zero extension outside the transported boundary box. -/
theorem costaBoundaryChart_reflectedCutoffJetL2_operator_coe_ae
    (ε r : ℝ) (ψ : CoordinatePlane → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (u : Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict
        (costaBoundaryCoordinateBox ε r)) ×
      (Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict
          (costaBoundaryCoordinateBox ε r)) ×
        Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict
          (costaBoundaryCoordinateBox ε r)))) :
    (costaBoundaryChart_reflectedCutoffJetL2_operator ε r ψ hψ hψc u).1 =ᵐ[volume]
      evenJetExtension 0 (fun x => ψ x *
        (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r).indicator
          (fun x => (u.1 : (ℝ × ℝ) → ℝ)
            ((costaBoundaryChartToUpperPlane ε).symm x)) x) ∧
    (costaBoundaryChart_reflectedCutoffJetL2_operator ε r ψ hψ hψc u).2.1 =ᵐ[volume]
      evenJetExtension (normalMultiplicity₁ 0) (fun x =>
        ψ x * (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r).indicator
          (fun x => (u.2.1 : (ℝ × ℝ) → ℝ)
            ((costaBoundaryChartToUpperPlane ε).symm x)) x +
        fderiv ℝ ψ x (coordinateAxis 0) *
          (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r).indicator
            (fun x => (u.1 : (ℝ × ℝ) → ℝ)
              ((costaBoundaryChartToUpperPlane ε).symm x)) x) ∧
    (costaBoundaryChart_reflectedCutoffJetL2_operator ε r ψ hψ hψc u).2.2 =ᵐ[volume]
      evenJetExtension (normalMultiplicity₁ 1) (fun x =>
        ψ x * (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r).indicator
          (fun x => (u.2.2 : (ℝ × ℝ) → ℝ)
            ((costaBoundaryChartToUpperPlane ε).symm x)) x +
        fderiv ℝ ψ x (coordinateAxis 1) *
          (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r).indicator
            (fun x => (u.1 : (ℝ × ℝ) → ℝ)
              ((costaBoundaryChartToUpperPlane ε).symm x)) x) := by
  let B := costaBoundaryCoordinateBox ε r
  let T := costaBoundaryChartToUpperPlane ε
  let W := T '' B
  let P := costaBoundaryChartL2ToShiftedPlaneL2 ε r
  let I := costaShiftedPlaneL2ToUpperPlaneL2 ε r
  let hψtop : MemLp ψ ⊤ (volume : Measure CoordinatePlane) :=
    hψ.continuous.memLp_top_of_hasCompactSupport hψc volume
  let dψ₀ : CoordinatePlane → ℝ := fun x => fderiv ℝ ψ x (coordinateAxis 0)
  let dψ₁ : CoordinatePlane → ℝ := fun x => fderiv ℝ ψ x (coordinateAxis 1)
  have hdψ₀cont : Continuous dψ₀ := by
    exact (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdψ₁cont : Continuous dψ₁ := by
    exact (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdψ₀c : HasCompactSupport dψ₀ := by
    exact EuclideanClosable.hasCompactSupport_fderiv_apply hψc (coordinateAxis 0)
  have hdψ₁c : HasCompactSupport dψ₁ := by
    exact EuclideanClosable.hasCompactSupport_fderiv_apply hψc (coordinateAxis 1)
  let hdψ₀top : MemLp dψ₀ ⊤ (volume : Measure CoordinatePlane) :=
    hdψ₀cont.memLp_top_of_hasCompactSupport hdψ₀c volume
  let hdψ₁top : MemLp dψ₁ ⊤ (volume : Measure CoordinatePlane) :=
    hdψ₁cont.memLp_top_of_hasCompactSupport hdψ₁c volume
  let Mψ := costaUpperMultiply ψ hψtop
  let MD₀ := costaUpperMultiply dψ₀ hdψ₀top
  let MD₁ := costaUpperMultiply dψ₁ hdψ₁top
  let X := Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict W) ×
    (Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict W) ×
      Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict W))
  let fstX : X →L[ℝ] Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict W) :=
    ContinuousLinearMap.fst ℝ _ _
  let sndX : X →L[ℝ]
      (Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict W) ×
        Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict W)) :=
    ContinuousLinearMap.snd ℝ _ _
  let fstInner := ContinuousLinearMap.fst ℝ
    (Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict W))
    (Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict W))
  let sndInner := ContinuousLinearMap.snd ℝ
    (Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict W))
    (Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict W))
  let grad₀ := fstInner.comp sndX
  let grad₁ := sndInner.comp sndX
  let valMap := (Mψ.comp I).comp fstX
  let d₀Map := (Mψ.comp I).comp grad₀ + (MD₀.comp I).comp fstX
  let d₁Map := (Mψ.comp I).comp grad₁ + (MD₁.comp I).comp fstX
  let cutoffJet : X →L[ℝ] costaUpperWeakJetL2 :=
    valMap.prod (d₀Map.prod d₁Map)
  let XB := Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict B) ×
    (Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict B) ×
      Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict B))
  let fstXB : XB →L[ℝ] Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict B) :=
    ContinuousLinearMap.fst ℝ _ _
  let sndXB : XB →L[ℝ]
      (Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict B) ×
        Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict B)) :=
    ContinuousLinearMap.snd ℝ _ _
  let fstInnerB := ContinuousLinearMap.fst ℝ
    (Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict B))
    (Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict B))
  let sndInnerB := ContinuousLinearMap.snd ℝ
    (Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict B))
    (Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict B))
  let pullJet : XB →L[ℝ] X :=
    (P.comp fstXB).prod (((P.comp (fstInnerB.comp sndXB))).prod
      (P.comp (sndInnerB.comp sndXB)))
  let M : XB →L[ℝ] PlaneWeakJetL2 :=
    ArticleWeakHEvenReflection.evenWeakJetExtensionLp.comp
      (cutoffJet.comp pullJet)
  have hI₀ := costaBoundaryChartL2ToUpperPlaneL2_coe_ae ε r u.1
  have hI₁ := costaBoundaryChartL2ToUpperPlaneL2_coe_ae ε r u.2.1
  have hI₂ := costaBoundaryChartL2ToUpperPlaneL2_coe_ae ε r u.2.2
  have hMψ₀ := costaUpperMultiply_coe_ae ψ hψtop (I (P u.1))
  have hMψ₁ := costaUpperMultiply_coe_ae ψ hψtop (I (P u.2.1))
  have hMψ₂ := costaUpperMultiply_coe_ae ψ hψtop (I (P u.2.2))
  have hMD₀ := costaUpperMultiply_coe_ae dψ₀ hdψ₀top (I (P u.1))
  have hMD₁ := costaUpperMultiply_coe_ae dψ₁ hdψ₁top (I (P u.1))
  have hI₀' : (I (P u.1) : CoordinatePlane → ℝ) =ᵐ[
      (volume : Measure CoordinatePlane).restrict upperHalfPlane]
      W.indicator (fun x => (u.1 : (ℝ × ℝ) → ℝ) (T.symm x)) := by
    simpa [I, P, costaBoundaryChartL2ToUpperPlaneL2, W, T, B] using hI₀
  have hI₁' : (I (P u.2.1) : CoordinatePlane → ℝ) =ᵐ[
      (volume : Measure CoordinatePlane).restrict upperHalfPlane]
      W.indicator (fun x => (u.2.1 : (ℝ × ℝ) → ℝ) (T.symm x)) := by
    simpa [I, P, costaBoundaryChartL2ToUpperPlaneL2, W, T, B] using hI₁
  have hI₂' : (I (P u.2.2) : CoordinatePlane → ℝ) =ᵐ[
      (volume : Measure CoordinatePlane).restrict upperHalfPlane]
      W.indicator (fun x => (u.2.2 : (ℝ × ℝ) → ℝ) (T.symm x)) := by
    simpa [I, P, costaBoundaryChartL2ToUpperPlaneL2, W, T, B] using hI₂
  have hMψ₀' := by simpa [Mψ] using hMψ₀
  have hMψ₁' := by simpa [Mψ] using hMψ₁
  have hMψ₂' := by simpa [Mψ] using hMψ₂
  have hMD₀' := by simpa [MD₀] using hMD₀
  have hMD₁' := by simpa [MD₁] using hMD₁
  have hvalue : ((cutoffJet (pullJet u)).1 : CoordinatePlane → ℝ) =ᵐ[
      (volume : Measure CoordinatePlane).restrict upperHalfPlane]
      fun x => ψ x * W.indicator (fun x => (u.1 : (ℝ × ℝ) → ℝ) (T.symm x)) x := by
    change (Mψ (I (P u.1)) : CoordinatePlane → ℝ) =ᵐ[
      (volume : Measure CoordinatePlane).restrict upperHalfPlane] _
    filter_upwards [hMψ₀', hI₀'] with x hm hi
    exact hm.trans (by rw [hi])
  have hderiv₀ : ((cutoffJet (pullJet u)).2.1 : CoordinatePlane → ℝ) =ᵐ[
      (volume : Measure CoordinatePlane).restrict upperHalfPlane]
      fun x => ψ x * W.indicator (fun x => (u.2.1 : (ℝ × ℝ) → ℝ)
        (T.symm x)) x + dψ₀ x * W.indicator
          (fun x => (u.1 : (ℝ × ℝ) → ℝ) (T.symm x)) x := by
    change ((costaUpperMultiply ψ hψtop (I (P u.2.1)) +
      costaUpperMultiply dψ₀ hdψ₀top (I (P u.1)) : costaUpperPlaneL2) :
      CoordinatePlane → ℝ) =ᵐ[
        (volume : Measure CoordinatePlane).restrict upperHalfPlane] _
    have hadd := Lp.coeFn_add (Mψ (I (P u.2.1))) (MD₀ (I (P u.1)))
    filter_upwards [hadd, hMψ₁', hMD₀', hI₁', hI₀'] with x hadd hmψ hmd hi₁ hi₀
    dsimp only [Mψ, MD₀] at *
    rw [hadd, Pi.add_apply, hmψ, hmd, hi₁, hi₀]
  have hderiv₁ : ((cutoffJet (pullJet u)).2.2 : CoordinatePlane → ℝ) =ᵐ[
      (volume : Measure CoordinatePlane).restrict upperHalfPlane]
      fun x => ψ x * W.indicator (fun x => (u.2.2 : (ℝ × ℝ) → ℝ)
        (T.symm x)) x + dψ₁ x * W.indicator
          (fun x => (u.1 : (ℝ × ℝ) → ℝ) (T.symm x)) x := by
    change ((costaUpperMultiply ψ hψtop (I (P u.2.2)) +
      costaUpperMultiply dψ₁ hdψ₁top (I (P u.1)) : costaUpperPlaneL2) :
      CoordinatePlane → ℝ) =ᵐ[
        (volume : Measure CoordinatePlane).restrict upperHalfPlane] _
    have hadd := Lp.coeFn_add (Mψ (I (P u.2.2))) (MD₁ (I (P u.1)))
    filter_upwards [hadd, hMψ₂', hMD₁', hI₂', hI₀'] with x hadd hmψ hmd hi₂ hi₀
    dsimp only [Mψ, MD₁] at *
    rw [hadd, Pi.add_apply, hmψ, hmd, hi₂, hi₀]
  have hreflection :=
    ArticleWeakHEvenReflection.evenWeakJetExtensionLp_coe_ae (cutoffJet (pullJet u))
  have hvalue' := ArticleWeakHEvenReflection.evenJetExtension_congr_ae_restrict_upper
    0 hvalue
  have hderiv₀' := ArticleWeakHEvenReflection.evenJetExtension_congr_ae_restrict_upper
    (normalMultiplicity₁ 0) hderiv₀
  have hderiv₁' := ArticleWeakHEvenReflection.evenJetExtension_congr_ae_restrict_upper
    (normalMultiplicity₁ 1) hderiv₁
  change (M u).1 =ᵐ[volume] _ ∧ (M u).2.1 =ᵐ[volume] _ ∧
    (M u).2.2 =ᵐ[volume] _
  exact ⟨hreflection.1.trans hvalue', hreflection.2.1.trans hderiv₀',
    hreflection.2.2.trans hderiv₁'⟩

theorem costaCutoff_mul_indicator_eq_ae_upper
    {ψ f : CoordinatePlane → ℝ} {W : Set CoordinatePlane}
    (hψsupport : tsupport ψ ∩ openUpperHalfPlane ⊆ W) :
    (fun x => ψ x * W.indicator f x) =ᵐ[
      (volume : Measure CoordinatePlane).restrict upperHalfPlane]
      fun x => ψ x * f x := by
  rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
  filter_upwards [ae_restrict_mem measurableSet_openUpperHalfPlane] with x hx
  by_cases hψx : ψ x = 0
  · simp [hψx]
  · have hts : x ∈ tsupport ψ := subset_tsupport _ hψx
    have hxW : x ∈ W := hψsupport ⟨hts, hx⟩
    simp [Set.indicator_of_mem hxW]

/-- If the cutoff is supported on the chart on the open side, the reflected
operator's value is the even extension of the literal chart representative. -/
theorem costaBoundaryChart_reflectedCutoffJetL2_operator_value_coe_ae_of_support
    (ε r : ℝ) (ψ : CoordinatePlane → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (u : Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict
        (costaBoundaryCoordinateBox ε r)) ×
      (Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict
          (costaBoundaryCoordinateBox ε r)) ×
        Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict
          (costaBoundaryCoordinateBox ε r))))
    (hψsupport : tsupport ψ ∩ openUpperHalfPlane ⊆
      costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r) :
    (costaBoundaryChart_reflectedCutoffJetL2_operator ε r ψ hψ hψc u).1 =ᵐ[volume]
      evenExtendValue (fun x => ψ x *
        (u.1 : (ℝ × ℝ) → ℝ) ((costaBoundaryChartToUpperPlane ε).symm x)) := by
  have h := costaBoundaryChart_reflectedCutoffJetL2_operator_coe_ae
    ε r ψ hψ hψc u
  have hcut := costaCutoff_mul_indicator_eq_ae_upper (f := fun x =>
    (u.1 : (ℝ × ℝ) → ℝ) ((costaBoundaryChartToUpperPlane ε).symm x)) hψsupport
  have hext := ArticleWeakHEvenReflection.evenJetExtension_congr_ae_restrict_upper
    0 hcut
  simpa only [evenExtendValue] using h.1.trans hext


/-- The actual completed Costa chart jet followed by the bounded cutoff and
even-reflection operator. This is a continuous linear map on the exact shifted
energy completion. -/
noncomputable def costaCompletedBoundaryChart_reflectedCutoffJetL2_operator
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (r : ℝ) (hr : 0 < r)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψchart : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hclosureV : closure (costaBoundaryCoordinateBox ε r) ⊆ V)
    (hVopen : IsOpen V) (hVtarget : V ⊆ d.target)
    (hψchart : ContDiffOn ℝ (⊤ : ℕ∞) ψchart V)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψchart y) = d.symm y)
    (hbilip : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      ∀ z ∈ costaBoundaryCoordinateBox ε r,
        (c / 2) * ‖y - z‖ ≤ ‖ψchart y - ψchart z‖)
    (hψball : Set.MapsTo ψchart (costaBoundaryCoordinateBox ε r)
      (Metric.ball (ψchart (ε, 0)) (1 / 4 : ℝ)))
    (hjac : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      j₀ ≤ |(fderiv ℝ
        (ψchart ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det|)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε)
    (q₀ : CostaParameterTorus) (hq₀ : q₀ ∈ costaPhysicalHoleDomain ε)
    (ψ : CoordinatePlane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α →L[ℝ]
      costaPlaneWeakJetL2 :=
  (costaBoundaryChart_reflectedCutoffJetL2_operator ε r ψ hψ hψc).comp
    (costaArticlePhysicalHoleCompletedBoundaryChartJetL2_operator
      hHM ε hε ha hn α r hr d V ψchart c j₀ hc hj₀ hboxV hclosureV hVopen
      hVtarget hψchart hprojection hbilip hψball hjac hchartDomain q₀ hq₀)

theorem memLp_supportedProduct_upper
    {f : CoordinatePlane → ℝ} {V : Set CoordinatePlane}
    (hV : MeasurableSet V)
    (hf : MemLp f 2 (volume.restrict V))
    (φ : CoordinatePlane → ℝ) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ)
    (hφV : tsupport φ ∩ openUpperHalfPlane ⊆ V) :
    MemLp (fun x => φ x * f x) 2 (volume.restrict upperHalfPlane) := by
  have hfI : MemLp (V.indicator f) 2 (volume : Measure CoordinatePlane) :=
    (memLp_indicator_iff_restrict hV.nullMeasurableSet).2 hf
  have hφtop : MemLp φ ⊤ (volume : Measure CoordinatePlane) :=
    hφ.memLp_top_of_hasCompactSupport hφc volume
  have hprod : MemLp (fun x => φ x * V.indicator f x) 2
      (volume : Measure CoordinatePlane) := by
    simpa only [mul_comm] using hfI.mul' (r := 2) hφtop
  have hprodOpen : MemLp (fun x => φ x * f x) 2
      ((volume : Measure CoordinatePlane).restrict openUpperHalfPlane) := by
    apply (memLp_congr_ae ?_).mp (hprod.restrict openUpperHalfPlane)
    filter_upwards [ae_restrict_mem measurableSet_openUpperHalfPlane] with x hx
    by_cases hφx : φ x = 0
    · simp [hφx]
    · have hts : x ∈ tsupport φ := subset_tsupport _ hφx
      have hxV : x ∈ V := hφV ⟨hts, hx⟩
      simp [Set.indicator_of_mem hxV]
  rw [restrict_openUpperHalfPlane_eq_upperHalfPlane] at hprodOpen
  exact hprodOpen

theorem memLp_cutoffAndDerivative_upper
    {f g : CoordinatePlane → ℝ} {V : Set CoordinatePlane}
    (hV : MeasurableSet V)
    (hf : MemLp f 2 (volume.restrict V))
    (hg : MemLp g 2 (volume.restrict V))
    (ψ : CoordinatePlane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ)
    (hψV : tsupport ψ ∩ openUpperHalfPlane ⊆ V)
    (i : Fin 2) :
    MemLp (fun x => ψ x * g x + f x * fderiv ℝ ψ x (coordinateAxis i))
      2 (volume.restrict upperHalfPlane) := by
  have hψcontinuous : Continuous ψ := hψ.continuous
  have hfirst := memLp_supportedProduct_upper hV hg ψ hψcontinuous hψc hψV
  have hDcont : Continuous (fun x => fderiv ℝ ψ x (coordinateAxis i)) :=
    (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDc : HasCompactSupport (fun x => fderiv ℝ ψ x (coordinateAxis i)) :=
    EuclideanClosable.hasCompactSupport_fderiv_apply hψc (coordinateAxis i)
  have hDψ : tsupport (fun x => fderiv ℝ ψ x (coordinateAxis i)) ∩
      openUpperHalfPlane ⊆ V := by
    intro x hx
    exact hψV ⟨(tsupport_fderiv_apply_subset ℝ (coordinateAxis i)) hx.1, hx.2⟩
  have hsecond := memLp_supportedProduct_upper hV hf
    (fun x => fderiv ℝ ψ x (coordinateAxis i)) hDcont hDc hDψ
  have hsum : MemLp
      (fun x => ψ x * g x + f x * fderiv ℝ ψ x (coordinateAxis i))
      2 ((volume : Measure CoordinatePlane).restrict openUpperHalfPlane) := by
    have hfirst' : MemLp (fun x => ψ x * g x) 2
        ((volume : Measure CoordinatePlane).restrict openUpperHalfPlane) := by
      rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane] at hfirst
      exact hfirst
    have hsecond' : MemLp (fun x => f x * fderiv ℝ ψ x (coordinateAxis i)) 2
        ((volume : Measure CoordinatePlane).restrict openUpperHalfPlane) := by
      rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane] at hsecond
      simpa only [mul_comm] using hsecond
    exact hfirst'.add hsecond'
  rw [restrict_openUpperHalfPlane_eq_upperHalfPlane] at hsum
  exact hsum

/-- A smooth compact cutoff may meet the Costa boundary seam: after the
actual chart coordinates are shifted to the standard upper half-plane, its
even reflection has a Fourier/Bessel H¹ representative. The two localized
product-rule derivatives are L² consequences of the actual bounded chart jet
on the one-sided box. -/
theorem costaCompletedBoundaryChart_relativeCutoff_evenReflection_memSobolev_one
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (r : ℝ) (hr : 0 < r)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψchart : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hclosureV : closure (costaBoundaryCoordinateBox ε r) ⊆ V)
    (hVopen : IsOpen V) (hVtarget : V ⊆ d.target)
    (hψchart : ContDiffOn ℝ (⊤ : ℕ∞) ψchart V)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψchart y) = d.symm y)
    (hbilip : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      ∀ z ∈ costaBoundaryCoordinateBox ε r,
        (c / 2) * ‖y - z‖ ≤ ‖ψchart y - ψchart z‖)
    (hψball : Set.MapsTo ψchart (costaBoundaryCoordinateBox ε r)
      (Metric.ball (ψchart (ε, 0)) (1 / 4 : ℝ)))
    (hjac : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      j₀ ≤ |(fderiv ℝ
        (ψchart ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det|)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε)
    (q₀ : CostaParameterTorus) (hq₀ : q₀ ∈ costaPhysicalHoleDomain ε)
    (U₀ : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α)
    (ψ : CoordinatePlane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ∩ openUpperHalfPlane ⊆
      costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r) :
    ∃ hf : MemLp
      (evenExtendValue (fun x => ψ x *
        ((costaArticlePhysicalHoleCompletedBoundaryChartJetL2_operator
          hHM ε hε ha hn α r hr d V ψchart c j₀ hc hj₀ hboxV hclosureV hVopen
          hVtarget hψchart hprojection hbilip hψball hjac hchartDomain q₀ hq₀
          U₀).1 ((costaBoundaryChartToUpperPlane ε).symm x))) ∘
          (AffineHaarWeakTransport.affine
            HalfSpaceFiniteReflectionSobolev.planeEquiv (0 :
              HalfSpaceFiniteReflectionSobolev.EuclideanPlane)).symm) 2 volume,
      MemSobolev 1 2 (CompactWeakSchwartz.complexDistribution hf) := by
  let B := costaBoundaryCoordinateBox ε r
  let T := costaBoundaryChartToUpperPlane ε
  let J := costaArticlePhysicalHoleCompletedBoundaryChartJetL2_operator
    hHM ε hε ha hn α r hr d V ψchart c j₀ hc hj₀ hboxV hclosureV hVopen
    hVtarget hψchart hprojection hbilip hψball hjac hchartDomain q₀ hq₀
  let f₀ : ℝ × ℝ → ℝ := (J U₀).1
  let g₀ : ℝ × ℝ → ℝ := (J U₀).2.1
  let g₁ : ℝ × ℝ → ℝ := (J U₀).2.2
  let f : CoordinatePlane → ℝ := f₀ ∘ T.symm
  let g : Fin 2 → CoordinatePlane → ℝ := fun i =>
    if i = 0 then g₀ ∘ T.symm else g₁ ∘ T.symm
  let W : Set CoordinatePlane := T '' B
  have hBmeas : MeasurableSet B := costaBoundaryCoordinateBox_isOpen ε r |>.measurableSet
  have hWopen : IsOpen W := by
    simpa only [W] using T.isOpenMap _ (costaBoundaryCoordinateBox_isOpen ε r)
  have hWmeas : MeasurableSet W := hWopen.measurableSet
  have hfB : MemLp f₀ 2 ((volume : Measure (ℝ × ℝ)).restrict B) := by
    exact Lp.memLp (J U₀).1
  have hg₀B : MemLp g₀ 2 ((volume : Measure (ℝ × ℝ)).restrict B) := by
    exact Lp.memLp (J U₀).2.1
  have hg₁B : MemLp g₁ 2 ((volume : Measure (ℝ × ℝ)).restrict B) := by
    exact Lp.memLp (J U₀).2.2
  have hfW : MemLp f 2 (volume.restrict W) := by
    exact memLp_comp_boundaryChart_restrict ε hBmeas hfB
  have hg₀W : MemLp (g₀ ∘ T.symm) 2 (volume.restrict W) :=
    memLp_comp_boundaryChart_restrict ε hBmeas hg₀B
  have hg₁W : MemLp (g₁ ∘ T.symm) 2 (volume.restrict W) :=
    memLp_comp_boundaryChart_restrict ε hBmeas hg₁B
  have hJet := costaArticlePhysicalHoleCompletedBoundaryChartJetL2_operator_mem_weakW12
    hHM ε hε ha hn α r hr d V ψchart c j₀ hc hj₀ hboxV hclosureV hVopen
    hVtarget hψchart hprojection hbilip hψball hjac hchartDomain q₀ hq₀ U₀
  have hweak₀ := costaWeakLineDerivAtOnLocallyL2_boundaryCoordinates ε hJet.1
  have hweak₁ := costaWeakLineDerivAtOnLocallyL2_boundaryCoordinates ε hJet.2
  have hweak (i : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume f (g i)
      (coordinateAxis i) W := by
    fin_cases i
    · have hd := costaBoundaryChartToUpperPlane_map_fstAxis
      simpa [f, g, W, T, f₀, g₀, J, hd] using hweak₀
    · have hd := costaBoundaryChartToUpperPlane_map_sndAxis
      simpa [f, g, W, T, f₀, g₁, J, hd] using hweak₁
  have hvalue := memLp_supportedProduct_upper hWmeas hfW ψ hψ.continuous hψc
    hψsupport
  have hgW (i : Fin 2) : MemLp (g i) 2 (volume.restrict W) := by
    fin_cases i
    · simpa [g] using hg₀W
    · simpa [g] using hg₁W
  have hfirst (i : Fin 2) := memLp_cutoffAndDerivative_upper hWmeas hfW
    (hgW i) ψ hψ hψc hψsupport i
  have hresult := ArticleWeakHEvenSobolev.relativeUpperCutoff_evenReflection_memSobolev_one
    hweak ψ hψ hψc hψsupport hvalue hfirst
  simpa only [f, f₀, T, J, Function.comp_apply] using hresult

/-- The reflected cutoff value produced by the bounded completed-jet
operator itself belongs to Fourier/Bessel H¹ after the standard Euclidean
coordinate transport. -/
theorem costaCompletedBoundaryChart_reflectedCutoffJetL2_operator_value_memSobolev_one
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (r : ℝ) (hr : 0 < r)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψchart : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hclosureV : closure (costaBoundaryCoordinateBox ε r) ⊆ V)
    (hVopen : IsOpen V) (hVtarget : V ⊆ d.target)
    (hψchart : ContDiffOn ℝ (⊤ : ℕ∞) ψchart V)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψchart y) = d.symm y)
    (hbilip : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      ∀ z ∈ costaBoundaryCoordinateBox ε r,
        (c / 2) * ‖y - z‖ ≤ ‖ψchart y - ψchart z‖)
    (hψball : Set.MapsTo ψchart (costaBoundaryCoordinateBox ε r)
      (Metric.ball (ψchart (ε, 0)) (1 / 4 : ℝ)))
    (hjac : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      j₀ ≤ |(fderiv ℝ
        (ψchart ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det|)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε)
    (q₀ : CostaParameterTorus) (hq₀ : q₀ ∈ costaPhysicalHoleDomain ε)
    (U₀ : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α)
    (ψ : CoordinatePlane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ∩ openUpperHalfPlane ⊆
      costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r) :
    MemSobolev 1 2 (CompactWeakSchwartz.complexDistribution
      (Lp.memLp (transportL2 (volume : Measure CoordinatePlane)
        (volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane)
        HalfSpaceFiniteReflectionSobolev.planeEquiv 0
        ((costaCompletedBoundaryChart_reflectedCutoffJetL2_operator
          hHM ε hε ha hn α r hr d V ψchart c j₀ hc hj₀ hboxV hclosureV hVopen
          hVtarget hψchart hprojection hbilip hψball hjac hchartDomain q₀ hq₀
          ψ hψ hψc) U₀).1))) := by
  let J := costaArticlePhysicalHoleCompletedBoundaryChartJetL2_operator
    hHM ε hε ha hn α r hr d V ψchart c j₀ hc hj₀ hboxV hclosureV hVopen
    hVtarget hψchart hprojection hbilip hψball hjac hchartDomain q₀ hq₀
  let O := costaCompletedBoundaryChart_reflectedCutoffJetL2_operator
    hHM ε hε ha hn α r hr d V ψchart c j₀ hc hj₀ hboxV hclosureV hVopen
    hVtarget hψchart hprojection hbilip hψball hjac hchartDomain q₀ hq₀
    ψ hψ hψc
  let T := costaBoundaryChartToUpperPlane ε
  let A := AffineHaarWeakTransport.affine
    HalfSpaceFiniteReflectionSobolev.planeEquiv
    (0 : HalfSpaceFiniteReflectionSobolev.EuclideanPlane)
  let fReflect : HalfSpaceFiniteReflectionSobolev.EuclideanPlane → ℝ :=
    evenExtendValue (fun x => ψ x * ((J U₀).1 (T.symm x))) ∘ A.symm
  let R := transportL2 (volume : Measure CoordinatePlane)
    (volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane)
    HalfSpaceFiniteReflectionSobolev.planeEquiv 0 (O U₀).1
  obtain ⟨hf, hSob⟩ := costaCompletedBoundaryChart_relativeCutoff_evenReflection_memSobolev_one
    hHM ε hε ha hn α r hr d V ψchart c j₀ hc hj₀ hboxV hclosureV hVopen
    hVtarget hψchart hprojection hbilip hψball hjac hchartDomain q₀ hq₀
    U₀ ψ hψ hψc hψsupport
  have hOut := costaBoundaryChart_reflectedCutoffJetL2_operator_value_coe_ae_of_support
    ε r ψ hψ hψc (J U₀) hψsupport
  have hOutActual : ((O U₀).1 : CoordinatePlane → ℝ) =ᵐ[volume]
      evenExtendValue (fun x => ψ x * ((J U₀).1 (T.symm x))) := by
    simpa [O, costaCompletedBoundaryChart_reflectedCutoffJetL2_operator,
      J, T] using hOut
  have hR : (R : HalfSpaceFiniteReflectionSobolev.EuclideanPlane → ℝ) =ᵐ[volume]
      fReflect := by
    have h := transportL2_coe_ae (volume : Measure CoordinatePlane)
      (volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane)
      HalfSpaceFiniteReflectionSobolev.planeEquiv 0 (O U₀).1 hOutActual
    simpa [R, fReflect, A, Function.comp_apply] using h
  have hDistribution :
      CompactWeakSchwartz.complexDistribution hf =
        CompactWeakSchwartz.complexDistribution (Lp.memLp R) := by
    ext φ
    rw [CompactWeakSchwartz.complexDistribution_apply hf φ,
      CompactWeakSchwartz.complexDistribution_apply (Lp.memLp R) φ]
    apply integral_congr_ae
    filter_upwards [hR] with x hx
    rw [hx]
  rw [← hDistribution]
  exact hSob


/-- For each fixed geometric chart and cutoff, the completed Costa reflection
operator has a bounded lift into the Bessel H¹ frequency class. Its physical
representative is exactly the transported value slot of the reflected jet. -/
theorem costaCompletedBoundaryChart_reflectedCutoffJetL2_operator_value_continuousFrequencyLift
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (r : ℝ) (hr : 0 < r)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψchart : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hclosureV : closure (costaBoundaryCoordinateBox ε r) ⊆ V)
    (hVopen : IsOpen V) (hVtarget : V ⊆ d.target)
    (hψchart : ContDiffOn ℝ (⊤ : ℕ∞) ψchart V)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψchart y) = d.symm y)
    (hbilip : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      ∀ z ∈ costaBoundaryCoordinateBox ε r,
        (c / 2) * ‖y - z‖ ≤ ‖ψchart y - ψchart z‖)
    (hψball : Set.MapsTo ψchart (costaBoundaryCoordinateBox ε r)
      (Metric.ball (ψchart (ε, 0)) (1 / 4 : ℝ)))
    (hjac : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      j₀ ≤ |(fderiv ℝ
        (ψchart ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det|)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε)
    (q₀ : CostaParameterTorus) (hq₀ : q₀ ∈ costaPhysicalHoleDomain ε)
    (ψ : CoordinatePlane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ∩ openUpperHalfPlane ⊆
      costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r) :
    ∃ T : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α →L[ℝ]
        Lp ℂ 2 (GlobalH1FrequencyMeasure.measure
          HalfSpaceFiniteReflectionSobolev.EuclideanPlane),
      (∀ U₀, GlobalH1FrequencyMeasure.toSpatialL2
          HalfSpaceFiniteReflectionSobolev.EuclideanPlane (T U₀) =
        ArticleBesselH1MeasureSobolev.realToComplexLp
          (transportL2 (volume : Measure CoordinatePlane)
            (volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane)
            HalfSpaceFiniteReflectionSobolev.planeEquiv 0
            ((costaCompletedBoundaryChart_reflectedCutoffJetL2_operator
              hHM ε hε ha hn α r hr d V ψchart c j₀ hc hj₀ hboxV hclosureV hVopen
              hVtarget hψchart hprojection hbilip hψball hjac hchartDomain q₀ hq₀
              ψ hψ hψc) U₀).1)) ∧
      TotallyBounded ((fun U₀ ↦ GlobalH1FrequencyMeasure.toSpatialL2
        HalfSpaceFiniteReflectionSobolev.EuclideanPlane (T U₀)) ''
          Metric.closedBall
            (0 : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) 1) := by
  let O := costaCompletedBoundaryChart_reflectedCutoffJetL2_operator
    hHM ε hε ha hn α r hr d V ψchart c j₀ hc hj₀ hboxV hclosureV hVopen
    hVtarget hψchart hprojection hbilip hψball hjac hchartDomain q₀ hq₀
    ψ hψ hψc
  let P : costaPlaneWeakJetL2 →L[ℝ] costaPlaneL2 :=
    ContinuousLinearMap.fst ℝ costaPlaneL2 (costaPlaneL2 × costaPlaneL2)
  let Q := transportL2 (volume : Measure CoordinatePlane)
    (volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane)
    HalfSpaceFiniteReflectionSobolev.planeEquiv 0
  let A := Q.comp (P.comp O)
  have hA (U₀ : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) :
      MemSobolev 1 2 (CompactWeakSchwartz.complexDistribution (Lp.memLp (A U₀))) := by
    have hSob := costaCompletedBoundaryChart_reflectedCutoffJetL2_operator_value_memSobolev_one
      hHM ε hε ha hn α r hr d V ψchart c j₀ hc hj₀ hboxV hclosureV hVopen
      hVtarget hψchart hprojection hbilip hψball hjac hchartDomain q₀ hq₀
      U₀ ψ hψ hψc hψsupport
    simpa [A, Q, P, O,
      costaCompletedBoundaryChart_reflectedCutoffJetL2_operator] using hSob
  obtain ⟨T, hT⟩ := ArticleBesselH1MeasureSobolev.exists_continuous_frequencyLift
    A hA
  refine ⟨T, ?_, ?_⟩
  · intro U₀
    simpa [A, Q, P, O,
      costaCompletedBoundaryChart_reflectedCutoffJetL2_operator] using hT U₀
  · let J := costaArticlePhysicalHoleCompletedBoundaryChartJetL2_operator
      hHM ε hε ha hn α r hr d V ψchart c j₀ hc hj₀ hboxV hclosureV hVopen
      hVtarget hψchart hprojection hbilip hψball hjac hchartDomain q₀ hq₀
    let U := costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r
    let Aref := AffineHaarWeakTransport.affine
      HalfSpaceFiniteReflectionSobolev.planeEquiv
      (0 : HalfSpaceFiniteReflectionSobolev.EuclideanPlane)
    let K := ArticleWeakHEvenReflection.evenReflectedBuffer (tsupport ψ)
    let Kref := Aref '' K
    have hK : IsCompact K :=
      ArticleWeakHEvenReflection.evenReflectedBuffer_isCompact hψc
    have hKref : IsCompact Kref := hK.image Aref.continuous
    have hKrefMeas : MeasurableSet Kref := hKref.measurableSet
    letI : IsFiniteMeasure
        ((volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane).restrict Kref) :=
      isFiniteMeasure_restrict.mpr hKref.measure_lt_top.ne
    obtain ⟨R, hR⟩ := hKref.isBounded.exists_norm_le
    let R₀ := max R 0
    have hR₀ : 0 ≤ R₀ := le_max_right R 0
    have hKrefBound : ∀ x ∈ Kref, ‖x‖ ≤ R₀ := by
      intro x hx
      exact (hR x hx).trans (le_max_left R 0)
    let family : Set (Lp ℂ 2
        (GlobalH1FrequencyMeasure.measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane)) :=
      T '' Metric.closedBall
        (0 : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) 1
    have hfamilyBound : ∀ F ∈ family, ‖F‖ ≤ ‖T‖ := by
      rintro F ⟨U₀, hU₀, rfl⟩
      have hU₀norm : ‖U₀‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hU₀
      calc
        ‖T U₀‖ ≤ ‖T‖ * ‖U₀‖ := T.le_opNorm U₀
        _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hU₀norm (norm_nonneg T)
        _ = ‖T‖ := mul_one _
    have hfamilySupport : ∀ F ∈ family,
        ∀ᵐ x ∂(volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane),
          x ∉ Kref → GlobalH1FrequencyMeasure.toSpatialL2
            HalfSpaceFiniteReflectionSobolev.EuclideanPlane F x = 0 := by
      rintro F ⟨U₀, hU₀, rfl⟩
      let q : CoordinatePlane → ℝ := fun x ↦
        ψ x * (J U₀).1 ((costaBoundaryChartToUpperPlane ε).symm x)
      have hq : tsupport q ⊆ tsupport ψ := by
        exact tsupport_mul_subset_left
      have hqBuffer : tsupport (evenExtendValue q) ⊆ K := by
        simpa only [evenExtendValue] using
          ArticleWeakHEvenReflection.evenJetExtension_tsupport_subset_buffer
            0 (isClosed_tsupport ψ) hq
      have hOut := costaBoundaryChart_reflectedCutoffJetL2_operator_value_coe_ae_of_support
        ε r ψ hψ hψc (J U₀) hψsupport
      have hOutActual : ((O U₀).1 : CoordinatePlane → ℝ) =ᵐ[volume]
          evenExtendValue q := by
        simpa [O, costaCompletedBoundaryChart_reflectedCutoffJetL2_operator,
          J, U, q] using hOut
      let Rval := transportL2 (volume : Measure CoordinatePlane)
        (volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane)
        HalfSpaceFiniteReflectionSobolev.planeEquiv
        (0 : HalfSpaceFiniteReflectionSobolev.EuclideanPlane) (O U₀).1
      have hRval : (Rval : HalfSpaceFiniteReflectionSobolev.EuclideanPlane → ℝ) =ᵐ[volume]
          fun x ↦ evenExtendValue q (Aref.symm x) := by
        have h := transportL2_coe_ae (volume : Measure CoordinatePlane)
          (volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane)
          HalfSpaceFiniteReflectionSobolev.planeEquiv
          (0 : HalfSpaceFiniteReflectionSobolev.EuclideanPlane) (O U₀).1 hOutActual
        simpa [Rval, Aref, Function.comp_def] using h
      have hcomplex :
          (ArticleBesselH1MeasureSobolev.realToComplexLp Rval :
            HalfSpaceFiniteReflectionSobolev.EuclideanPlane → ℂ) =ᵐ[volume]
            fun x ↦ (Rval x : ℂ) := by
        simpa [ArticleBesselH1MeasureSobolev.realToComplexLp] using
          (ContinuousLinearMap.coeFn_compLpL (@RCLike.ofRealCLM ℂ _) Rval)
      have hread :
          (GlobalH1FrequencyMeasure.toSpatialL2
            HalfSpaceFiniteReflectionSobolev.EuclideanPlane (T U₀) :
              HalfSpaceFiniteReflectionSobolev.EuclideanPlane → ℂ) =ᵐ[volume]
            ArticleBesselH1MeasureSobolev.realToComplexLp Rval := by
        exact Lp.ext_iff.mp (by
          simpa [A, Q, P, O, Rval,
            costaCompletedBoundaryChart_reflectedCutoffJetL2_operator] using hT U₀)
      have hzero (x : HalfSpaceFiniteReflectionSobolev.EuclideanPlane)
          (hx : x ∉ Kref) : evenExtendValue q (Aref.symm x) = 0 := by
        by_contra hne
        apply hx
        refine ⟨Aref.symm x, hqBuffer (subset_tsupport _ hne), ?_⟩
        simp [Aref]
      filter_upwards [hread, hcomplex, hRval] with x hreadx hcomplexx hRvalx
      intro hx
      rw [hreadx, hcomplexx, hRvalx]
      simp [hzero x hx]
    have hTB := ArticleLocalRellich.totallyBounded_toSpatialL2_of_supportedBounded
      hKrefMeas hR₀ hKrefBound family ‖T‖ (norm_nonneg T)
      hfamilyBound hfamilySupport
    simpa only [family, Set.image_image, Function.comp_apply] using hTB

noncomputable def costaBoundaryShiftedBoxL2Restriction (ε r : ℝ) :
    Lp ℝ 2 (volume : Measure CoordinatePlane) →L[ℝ]
      Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict
        (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r)) := by
  let W := costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r
  let hdom : (volume : Measure CoordinatePlane).restrict W ≤
      (1 : ℝ≥0∞) • (volume : Measure CoordinatePlane) := by
    simpa only [one_smul] using
      (Measure.restrict_le_self : (volume : Measure CoordinatePlane).restrict W ≤ volume)
  exact Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) hdom

/-- Pull the reflected plane value back through the affine half-box shift and
restrict it to the actual Costa boundary chart image. -/
noncomputable def costaReflectedPlaneL2ToShiftedBox (ε r : ℝ) :
    Lp ℝ 2 (volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane) →L[ℝ]
      Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict
        (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r)) :=
  (costaBoundaryShiftedBoxL2Restriction ε r).comp
    (transportL2 (volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane)
      (volume : Measure CoordinatePlane)
      HalfSpaceFiniteReflectionSobolev.planeEquiv.symm 0)

noncomputable def costaReflectedComplexL2ToShiftedBox (ε r : ℝ) :
    Lp ℂ 2 (volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane) →L[ℝ]
      Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict
        (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r)) :=
  (costaReflectedPlaneL2ToShiftedBox ε r).comp
    (Complex.reCLM.compLpL 2
      (volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane))

theorem costaRealPart_realToComplexLp
    (f : Lp ℝ 2
      (volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane)) :
    Complex.reCLM.compLpL 2
      (volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane)
      (ArticleBesselH1MeasureSobolev.realToComplexLp f) = f := by
  apply Lp.ext
  have hcomp := Complex.reCLM.coeFn_compLpL
    (ArticleBesselH1MeasureSobolev.realToComplexLp f)
  have hto := ContinuousLinearMap.coeFn_compLpL
    (@RCLike.ofRealCLM ℂ _) f
  filter_upwards [hcomp, hto] with x hx hy
  have hy' : (ArticleBesselH1MeasureSobolev.realToComplexLp f :
      HalfSpaceFiniteReflectionSobolev.EuclideanPlane → ℂ) x = (f x : ℂ) := by
    simpa [ArticleBesselH1MeasureSobolev.realToComplexLp] using hy
  rw [hx, hy']
  rfl

theorem costaBoundaryShiftedBoxRestriction_coe_ae
    (ε r : ℝ) (f : Lp ℝ 2 (volume : Measure CoordinatePlane)) :
    (costaBoundaryShiftedBoxL2Restriction ε r f : CoordinatePlane → ℝ) =ᵐ[
      (volume : Measure CoordinatePlane).restrict
        (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r)]
      (f : CoordinatePlane → ℝ) := by
  let W := costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r
  let hdom : (volume : Measure CoordinatePlane).restrict W ≤
      (1 : ℝ≥0∞) • (volume : Measure CoordinatePlane) := by
    simpa only [one_smul] using
      (Measure.restrict_le_self : (volume : Measure CoordinatePlane).restrict W ≤ volume)
  have hR := Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp) hdom f
  exact hR.trans ((Measure.absolutelyContinuous_of_le_smul hdom).ae_eq
    Filter.EventuallyEq.rfl)

theorem costaReflectedPlaneL2ToShiftedBox_transport_inverse
    (f : Lp ℝ 2 (volume : Measure CoordinatePlane)) :
    transportL2 (volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane)
        (volume : Measure CoordinatePlane) HalfSpaceFiniteReflectionSobolev.planeEquiv.symm
        0
        (transportL2 (volume : Measure CoordinatePlane)
          (volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane)
          HalfSpaceFiniteReflectionSobolev.planeEquiv 0 f) = f := by
  simpa using (transportL2_inverse
    (μ := (volume : Measure CoordinatePlane))
    (ν := (volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane))
    (L := HalfSpaceFiniteReflectionSobolev.planeEquiv) (a := 0) f)

/-- Boundary-chart Rellich compactness descends to the actual Costa half-box
in its shifted Euclidean coordinates. The resulting class is exactly the
cutoff times the completed physical value read through the chart. -/
theorem costaCompletedBoundaryChart_cutoffValue_totallyBounded_on_actualBox
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (r : ℝ) (hr : 0 < r)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψchart : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hclosureV : closure (costaBoundaryCoordinateBox ε r) ⊆ V)
    (hVopen : IsOpen V) (hVtarget : V ⊆ d.target)
    (hψchart : ContDiffOn ℝ (⊤ : ℕ∞) ψchart V)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψchart y) = d.symm y)
    (hbilip : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      ∀ z ∈ costaBoundaryCoordinateBox ε r,
        (c / 2) * ‖y - z‖ ≤ ‖ψchart y - ψchart z‖)
    (hψball : Set.MapsTo ψchart (costaBoundaryCoordinateBox ε r)
      (Metric.ball (ψchart (ε, 0)) (1 / 4 : ℝ)))
    (hjac : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      j₀ ≤ |(fderiv ℝ
        (ψchart ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det|)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε)
    (q₀ : CostaParameterTorus) (hq₀ : q₀ ∈ costaPhysicalHoleDomain ε)
    (ψ : CoordinatePlane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ∩ openUpperHalfPlane ⊆
      costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r) :
    ∃ T : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α →L[ℝ]
        Lp ℂ 2 (GlobalH1FrequencyMeasure.measure
          HalfSpaceFiniteReflectionSobolev.EuclideanPlane),
      TotallyBounded ((fun U₀ ↦ costaReflectedComplexL2ToShiftedBox ε r
        (GlobalH1FrequencyMeasure.toSpatialL2
          HalfSpaceFiniteReflectionSobolev.EuclideanPlane (T U₀))) ''
          Metric.closedBall
            (0 : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) 1) ∧
      ∀ U₀, (costaReflectedComplexL2ToShiftedBox ε r
        (GlobalH1FrequencyMeasure.toSpatialL2
          HalfSpaceFiniteReflectionSobolev.EuclideanPlane (T U₀)) :
            CoordinatePlane → ℝ) =ᵐ[
          (volume : Measure CoordinatePlane).restrict
            (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r)]
        fun x ↦ ψ x *
          ((costaArticlePhysicalHoleCompletedBoundaryChartJetL2_operator
            hHM ε hε ha hn α r hr d V ψchart c j₀ hc hj₀ hboxV hclosureV
            hVopen hVtarget hψchart hprojection hbilip hψball hjac hchartDomain
            q₀ hq₀ U₀).1 : (ℝ × ℝ) → ℝ)
              ((costaBoundaryChartToUpperPlane ε).symm x) := by
  let O := costaCompletedBoundaryChart_reflectedCutoffJetL2_operator
    hHM ε hε ha hn α r hr d V ψchart c j₀ hc hj₀ hboxV hclosureV hVopen
    hVtarget hψchart hprojection hbilip hψball hjac hchartDomain q₀ hq₀
    ψ hψ hψc
  let J := costaArticlePhysicalHoleCompletedBoundaryChartJetL2_operator
    hHM ε hε ha hn α r hr d V ψchart c j₀ hc hj₀ hboxV hclosureV hVopen
    hVtarget hψchart hprojection hbilip hψball hjac hchartDomain q₀ hq₀
  obtain ⟨T, hT, hTB⟩ :=
    costaCompletedBoundaryChart_reflectedCutoffJetL2_operator_value_continuousFrequencyLift
      hHM ε hε ha hn α r hr d V ψchart c j₀ hc hj₀ hboxV hclosureV hVopen
      hVtarget hψchart hprojection hbilip hψball hjac hchartDomain q₀ hq₀
      ψ hψ hψc hψsupport
  refine ⟨T, ?_, ?_⟩
  · have himage :
        (fun U₀ ↦ costaReflectedComplexL2ToShiftedBox ε r
          (GlobalH1FrequencyMeasure.toSpatialL2
            HalfSpaceFiniteReflectionSobolev.EuclideanPlane (T U₀))) ''
            Metric.closedBall
              (0 : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) 1 =
          costaReflectedComplexL2ToShiftedBox ε r ''
            ((fun U₀ ↦ GlobalH1FrequencyMeasure.toSpatialL2
              HalfSpaceFiniteReflectionSobolev.EuclideanPlane (T U₀)) ''
              Metric.closedBall
                (0 : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) 1) := by
      ext f
      constructor
      · rintro ⟨U₀, hU₀, rfl⟩
        exact ⟨GlobalH1FrequencyMeasure.toSpatialL2
          HalfSpaceFiniteReflectionSobolev.EuclideanPlane (T U₀), ⟨U₀, hU₀, rfl⟩, rfl⟩
      · rintro ⟨g, ⟨U₀, hU₀, rfl⟩, rfl⟩
        exact ⟨U₀, hU₀, rfl⟩
    rw [himage]
    have hL : LipschitzWith ‖costaReflectedComplexL2ToShiftedBox ε r‖₊
        (costaReflectedComplexL2ToShiftedBox ε r) :=
      ContinuousLinearMap.lipschitzWith_of_opNorm_le
        (f := costaReflectedComplexL2ToShiftedBox ε r)
        (K := ‖costaReflectedComplexL2ToShiftedBox ε r‖₊) (by simp)
    exact hTB.image hL.uniformContinuous
  · intro U₀
    let Q := transportL2 (volume : Measure CoordinatePlane)
      (volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane)
      HalfSpaceFiniteReflectionSobolev.planeEquiv 0
    have hreal :
        Complex.reCLM.compLpL 2
          (volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane)
          (GlobalH1FrequencyMeasure.toSpatialL2
            HalfSpaceFiniteReflectionSobolev.EuclideanPlane (T U₀)) =
          Q (O U₀).1 := by
      rw [hT U₀]
      exact costaRealPart_realToComplexLp (Q (O U₀).1)
    have hback := congrArg
      (transportL2 (volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane)
        (volume : Measure CoordinatePlane)
        HalfSpaceFiniteReflectionSobolev.planeEquiv.symm 0) hreal
    have hsource :
        transportL2 (volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane)
          (volume : Measure CoordinatePlane)
          HalfSpaceFiniteReflectionSobolev.planeEquiv.symm 0
          (Complex.reCLM.compLpL 2
            (volume : Measure HalfSpaceFiniteReflectionSobolev.EuclideanPlane)
            (GlobalH1FrequencyMeasure.toSpatialL2
              HalfSpaceFiniteReflectionSobolev.EuclideanPlane (T U₀))) =
        (O U₀).1 := by
      simpa [Q] using hback.trans
        (costaReflectedPlaneL2ToShiftedBox_transport_inverse (O U₀).1)
    have hsource' := congrArg (costaBoundaryShiftedBoxL2Restriction ε r) hsource
    have hsourceRead := congrArg
      (fun f : Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict
          (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r)) =>
        (f : CoordinatePlane → ℝ)) hsource'
    have hlocal := costaBoundaryShiftedBoxRestriction_coe_ae ε r (O U₀).1
    have hoperator := costaBoundaryChart_reflectedCutoffJetL2_operator_value_coe_ae_of_support
      ε r ψ hψ hψc (J U₀) hψsupport
    let W := costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r
    have hrestrict : (volume : Measure CoordinatePlane).restrict W ≤ volume :=
      Measure.restrict_le_self
    have hW := hoperator.filter_mono (ae_mono hrestrict)
    have hW' : ((O U₀).1 : CoordinatePlane → ℝ) =ᵐ[
        (volume : Measure CoordinatePlane).restrict W]
        evenExtendValue (fun x ↦ ψ x * (J U₀).1
          ((costaBoundaryChartToUpperPlane ε).symm x)) := by
      simpa [O, costaCompletedBoundaryChart_reflectedCutoffJetL2_operator,
        ContinuousLinearMap.comp_apply] using hW
    have hWmeas : MeasurableSet W := by
      exact (costaBoundaryChartToUpperPlane ε).isOpenMap _
        (costaBoundaryCoordinateBox_isOpen ε r) |>.measurableSet
    have hupper (x : CoordinatePlane) (hx : x ∈ W) : x ∈ upperHalfPlane := by
      rcases hx with ⟨y, hy, rfl⟩
      change 0 ≤ costaBoundaryChartToUpperPlane ε y 0
      have hybox : y ∈ Ioo ε (ε + r) ×ˢ Ioo (-r) r := by
        simpa [costaBoundaryCoordinateBox] using hy
      have hcoord : costaBoundaryChartToUpperPlane ε y 0 = y.1 - ε := by
        simp [costaBoundaryChartToUpperPlane,
          AffineHaarWeakTransport.affine_apply,
          ContinuousLinearEquiv.finTwoArrow_symm_apply]
        change y.1 + (-ε) = y.1 - ε
        rw [sub_eq_add_neg]
      rw [hcoord]
      exact (sub_nonneg.mpr hybox.1.1.le)
    have hrep : ((O U₀).1 : CoordinatePlane → ℝ) =ᵐ[
        (volume : Measure CoordinatePlane).restrict W]
        fun x ↦ ψ x * (J U₀).1 ((costaBoundaryChartToUpperPlane ε).symm x) := by
      filter_upwards [hW', ae_restrict_mem hWmeas] with x hx hxW
      simpa only [evenExtendValue,
        evenJetExtension_of_mem_upper 0 _ (hupper x hxW)] using hx
    have hfinal := hlocal.trans hrep
    change (costaReflectedComplexL2ToShiftedBox ε r
      (GlobalH1FrequencyMeasure.toSpatialL2
        HalfSpaceFiniteReflectionSobolev.EuclideanPlane (T U₀)) :
          CoordinatePlane → ℝ) =ᵐ[
        (volume : Measure CoordinatePlane).restrict
          (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r)] _
    exact hsourceRead ▸ hfinal


end SteklovLean.Costa
