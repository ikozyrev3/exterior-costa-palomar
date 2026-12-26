module

public import SteklovLean.Costa.PhysicalHoleSymmetryAction
public import SteklovLean.Costa.PlaneLogCancellation
public import SteklovLean.Costa.WeightedHoleJacobiReading

@[expose] public section

/-! The genuine affine-plane lifts of the article symmetries preserve the
open lift on which the physical-hole source jets are differentiated. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1600000
namespace SteklovLean.Costa
open Set
open Complex
open scoped Topology ComplexConjugate NNReal

local instance physicalHoleCovectorNormedAddCommGroup :
    NormedAddCommGroup (ℂ →L[ℝ] ℝ) := inferInstance
local instance physicalHoleCovectorNormedSpace :
    NormedSpace ℝ (ℂ →L[ℝ] ℝ) := inferInstance
local instance physicalHoleHessianNormedAddCommGroup :
    NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := inferInstance
local instance physicalHoleHessianNormedSpace :
    NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := inferInstance

lemma costaPlaneQuarterTurnIsometry_apply (z : ℂ) :
    costaPlaneQuarterTurnIsometry z = I * z := by
  rfl

lemma costaPlaneQuarterTurnIsometry_pow_apply (n : ℕ) (z : ℂ) :
    (costaPlaneQuarterTurnIsometry ^ n) z = I ^ n * z := by
  induction n generalizing z with
  | zero => simp [costaPlaneQuarterTurnIsometry]
  | succ n ih =>
    simp only [pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [ih, costaPlaneQuarterTurnIsometry_apply]
    ring

/-- The plane lift of the article's dihedral action, bundled with its true
Euclidean linear isometry. -/
def costaPhysicalHolePlaneIsometry (e : costaArticleSymmetryGroup) :
  ℂ ≃ₗᵢ[ℝ] ℂ :=
  match costaArticleDihedralEquiv.symm e with
  | .r i => costaPlaneQuarterTurnIsometry ^ i.val
  | .sr i => (costaPlaneQuarterTurnIsometry ^ i.val).trans Complex.conjLIE

lemma costaPhysicalHolePlaneIsometry_apply (e : costaArticleSymmetryGroup) (z : ℂ) :
    costaPhysicalHolePlaneIsometry e z =
      costaPlaneDihedralMap (costaArticleDihedralEquiv.symm e) z := by
  cases h : costaArticleDihedralEquiv.symm e with
  | r i =>
    simp only [costaPhysicalHolePlaneIsometry, h, costaPlaneDihedralMap]
    exact costaPlaneQuarterTurnIsometry_pow_apply i.val z
  | sr i =>
    simp only [costaPhysicalHolePlaneIsometry, h,
      LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply, costaPlaneDihedralMap]
    rw [costaPlaneQuarterTurnIsometry_pow_apply]

lemma costaPhysicalHolePlaneIsometry_projection (e : costaArticleSymmetryGroup) (z : ℂ) :
    costaTorusProjection (costaPhysicalHolePlaneIsometry e z) =
      costaArticleFullTorusAction e (costaTorusProjection z) := by
  rw [costaPhysicalHolePlaneIsometry_apply]
  change ((costaPlaneDihedralMap (costaArticleDihedralEquiv.symm e) z : ℂ) : CostaParameterTorus) = _
  rw [← costaFullTorusDihedralMap_coe]
  rfl

lemma costaPhysicalHolePlaneIsometry_one (z : ℂ) :
    costaPhysicalHolePlaneIsometry 1 z = z := by
  rw [costaPhysicalHolePlaneIsometry_apply]
  have h := costaArticleDihedralEquiv.symm.map_one
  change costaArticleDihedralEquiv.symm 1 = 1 at h
  rw [h, DihedralGroup.one_def]
  simp [costaPlaneDihedralMap]

lemma costaPhysicalHolePlaneIsometry_mul (e f : costaArticleSymmetryGroup) (z : ℂ) :
    costaPhysicalHolePlaneIsometry (e * f) z =
      costaPhysicalHolePlaneIsometry e (costaPhysicalHolePlaneIsometry f z) := by
  have h := costaArticleDihedralEquiv.symm.map_mul e f
  change costaArticleDihedralEquiv.symm (e * f) =
    costaArticleDihedralEquiv.symm e * costaArticleDihedralEquiv.symm f at h
  rw [costaPhysicalHolePlaneIsometry_apply, costaPhysicalHolePlaneIsometry_apply,
    costaPhysicalHolePlaneIsometry_apply, h]
  exact costaPlaneDihedralMap_mul _ _ _

/-- The plane isometry restricts to an actual self-map of the open lift used
by the derivative graph. -/
def costaPhysicalHoleInteriorLiftAction (ε : ℝ) (e : costaArticleSymmetryGroup)
    (z : costaPhysicalHoleInteriorLift ε) : costaPhysicalHoleInteriorLift ε :=
  ⟨costaPhysicalHolePlaneIsometry e z.val, by
    change costaTorusProjection (costaPhysicalHolePlaneIsometry e z.val) ∈
      interior (costaPhysicalHoleDomain ε)
    rw [costaPhysicalHolePlaneIsometry_projection]
    let H := (costaArticleFullTorusAction e).toHomeomorph
    change H (costaTorusProjection z.val) ∈ interior (costaPhysicalHoleDomain ε)
    have hset : H ⁻¹' costaPhysicalHoleDomain ε = costaPhysicalHoleDomain ε := by
      ext q
      exact costaPhysicalHoleDomain_invariant ε e q
    have hinterior := H.preimage_interior (costaPhysicalHoleDomain ε)
    have hz : costaTorusProjection z.val ∈ H ⁻¹'
        interior (costaPhysicalHoleDomain ε) := by
      rw [hinterior, hset]
      exact z.property
    exact hz⟩


lemma costaPhysicalHoleInteriorReading_action (ε : ℝ) (e : costaArticleSymmetryGroup)
    (z : costaPhysicalHoleInteriorLift ε) :
    costaPhysicalHoleInteriorReading ε (costaPhysicalHoleInteriorLiftAction ε e z) =
      costaPhysicalHoleAction ε e (costaPhysicalHoleInteriorReading ε z) := by
  apply Subtype.ext
  exact costaPhysicalHolePlaneIsometry_projection e z.val

/-- The actual derivative of the pulled-back source value is the original
gradient composed with the plane isometry differential. -/
lemma costaPhysicalHoleSourceValuePullback_hasFDerivAt
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (z : costaPhysicalHoleInteriorLift ε) :
    HasFDerivAt
      (openLiftReading (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε)
        (costaPhysicalHoleContinuousPullback ε e
          (costaWeightedSourceValueContinuousOperator hHM ε hε α u)))
      ((u.val.2.1 (costaPhysicalHoleInteriorReading ε
          (costaPhysicalHoleInteriorLiftAction ε e z))).comp
        (costaPhysicalHolePlaneIsometry e).toContinuousLinearMap) z.val := by
  let v := costaWeightedSourceValueContinuousOperator hHM ε hε α u
  let f := openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε) v
  let g := openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε) (costaPhysicalHoleContinuousPullback ε e v)
  let A := costaPhysicalHolePlaneIsometry e
  have hderiv := weightedOpenC2Graph_first_derivative α _ _ _ _ u
    (costaPhysicalHoleInteriorLiftAction ε e z)
  have hcomp := hderiv.comp z.val A.toContinuousLinearMap.hasFDerivAt
  have hlocal : g =ᶠ[𝓝 z.val] (fun x : ℂ => f (A x)) := by
    filter_upwards [(costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds z.property] with x hx
    change openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (costaPhysicalHoleContinuousPullback ε e v) x = _
    rw [openLiftReading_mem _ _ _ ⟨x, hx⟩]
    change v (costaPhysicalHoleAction ε e
      (costaPhysicalHoleInteriorReading ε ⟨x, hx⟩)) = f (A x)
    rw [← costaPhysicalHoleInteriorReading_action ε e ⟨x, hx⟩]
    change v (costaPhysicalHoleInteriorReading ε
      (costaPhysicalHoleInteriorLiftAction ε e ⟨x, hx⟩)) =
      openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε) v (A x)
    have hAx : A x = (costaPhysicalHoleInteriorLiftAction ε e ⟨x, hx⟩).val := rfl
    rw [hAx]
    rw [openLiftReading_mem _ _ _ (costaPhysicalHoleInteriorLiftAction ε e ⟨x, hx⟩)]
  change HasFDerivAt g _ z.val
  exact hcomp.congr_of_eventuallyEq hlocal

/-- Pull a gradient covector back by precomposition with the plane
isometry. -/
def costaPhysicalHoleGradientPostcomposition (e : costaArticleSymmetryGroup) :
    (ℂ →L[ℝ] ℝ) →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip
    (costaPhysicalHolePlaneIsometry e).toContinuousLinearMap

/-- The corresponding pullback of a bilinear Hessian tensor. -/
def costaPhysicalHoleHessianPullback (e : costaArticleSymmetryGroup)
    (H : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (costaPhysicalHoleGradientPostcomposition e).comp
    (H.comp (costaPhysicalHolePlaneIsometry e).toContinuousLinearMap)

lemma costaPhysicalHoleHessianPullback_apply (e : costaArticleSymmetryGroup)
    (H : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) (v w : ℂ) :
    costaPhysicalHoleHessianPullback e H v w =
      H (costaPhysicalHolePlaneIsometry e v) (costaPhysicalHolePlaneIsometry e w) := by
  simp [costaPhysicalHoleHessianPullback, costaPhysicalHoleGradientPostcomposition,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]

lemma costaPhysicalHoleGradientPostcomposition_norm_le (e : costaArticleSymmetryGroup)
    (L : ℂ →L[ℝ] ℝ) :
    ‖costaPhysicalHoleGradientPostcomposition e L‖ ≤ ‖L‖ := by
  have hA : ‖(costaPhysicalHolePlaneIsometry e).toContinuousLinearMap‖ = 1 :=
    (costaPhysicalHolePlaneIsometry e).norm_toContinuousLinearMap
  change ‖L.comp (costaPhysicalHolePlaneIsometry e).toContinuousLinearMap‖ ≤ ‖L‖
  calc
    ‖L.comp (costaPhysicalHolePlaneIsometry e).toContinuousLinearMap‖ ≤
        ‖L‖ * ‖(costaPhysicalHolePlaneIsometry e).toContinuousLinearMap‖ :=
      L.opNorm_comp_le _
    _ = ‖L‖ := by rw [hA, mul_one]

def costaPhysicalHoleHessianPullbackCLM (e : costaArticleSymmetryGroup) :
    (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) →L[ℝ] (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) :=
  ((ContinuousLinearMap.compL ℝ ℂ (ℂ →L[ℝ] ℝ) (ℂ →L[ℝ] ℝ))
      (costaPhysicalHoleGradientPostcomposition e)).comp
    ((ContinuousLinearMap.compL ℝ ℂ ℂ (ℂ →L[ℝ] ℝ)).flip
      (costaPhysicalHolePlaneIsometry e).toContinuousLinearMap)

lemma costaPhysicalHoleHessianPullbackCLM_norm_le (e : costaArticleSymmetryGroup) :
    ‖costaPhysicalHoleHessianPullbackCLM e‖ ≤ 1 := by
  let P := costaPhysicalHoleGradientPostcomposition e
  let A := (costaPhysicalHolePlaneIsometry e).toContinuousLinearMap
  let B₁ := ContinuousLinearMap.compL ℝ ℂ (ℂ →L[ℝ] ℝ) (ℂ →L[ℝ] ℝ)
  let B₂ := ContinuousLinearMap.compL ℝ ℂ ℂ (ℂ →L[ℝ] ℝ)
  have hA : ‖A‖ = 1 := (costaPhysicalHolePlaneIsometry e).norm_toContinuousLinearMap
  have hP : ‖P‖ ≤ 1 := by
    apply P.opNorm_le_bound (by norm_num)
    intro L
    calc
      ‖P L‖ ≤ ‖L‖ := costaPhysicalHoleGradientPostcomposition_norm_le e L
      _ = 1 * ‖L‖ := by simp
  have hpost : ‖B₁ P‖ ≤ 1 := by
    calc
      ‖B₁ P‖ ≤ ‖B₁‖ * ‖P‖ := B₁.le_opNorm P
      _ ≤ 1 * 1 := mul_le_mul (ContinuousLinearMap.norm_compL_le _ _ _ _) hP
        (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hpre : ‖B₂.flip A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro L
    change ‖L.comp A‖ ≤ 1 * ‖L‖
    simpa [hA] using L.opNorm_comp_le A
  change ‖(B₁ P).comp (B₂.flip A)‖ ≤ 1
  calc
    ‖(B₁ P).comp (B₂.flip A)‖ ≤ ‖B₁ P‖ * ‖B₂.flip A‖ := (B₁ P).opNorm_comp_le _
    _ ≤ 1 * 1 := mul_le_mul hpost hpre (norm_nonneg _) (by norm_num)
    _ = 1 := by norm_num

lemma costaPhysicalHoleHessianPullbackCLM_apply (e : costaArticleSymmetryGroup)
    (H : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) (v w : ℂ) :
    costaPhysicalHoleHessianPullbackCLM e H v w =
      H (costaPhysicalHolePlaneIsometry e v) (costaPhysicalHolePlaneIsometry e w) :=
  by simp [costaPhysicalHoleHessianPullbackCLM, costaPhysicalHoleGradientPostcomposition,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply]

lemma costaPhysicalHoleHessianPullbackCLM_eq (e : costaArticleSymmetryGroup)
    (H : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) :
    costaPhysicalHoleHessianPullbackCLM e H = costaPhysicalHoleHessianPullback e H := by
  ext v w
  rw [costaPhysicalHoleHessianPullbackCLM_apply,
    costaPhysicalHoleHessianPullback_apply]

lemma costaPhysicalHoleHessianPullbackCLM_left_inverse (e : costaArticleSymmetryGroup)
    (H : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) :
    costaPhysicalHoleHessianPullbackCLM e⁻¹
      (costaPhysicalHoleHessianPullbackCLM e H) = H := by
  ext v w
  rw [costaPhysicalHoleHessianPullbackCLM_apply,
    costaPhysicalHoleHessianPullbackCLM_apply]
  have hv : costaPhysicalHolePlaneIsometry e (costaPhysicalHolePlaneIsometry e⁻¹ v) = v := by
    calc
      _ = costaPhysicalHolePlaneIsometry (e * e⁻¹) v :=
        (costaPhysicalHolePlaneIsometry_mul e e⁻¹ v).symm
      _ = costaPhysicalHolePlaneIsometry 1 v := by rw [mul_inv_cancel]
      _ = v := costaPhysicalHolePlaneIsometry_one v
  have hw : costaPhysicalHolePlaneIsometry e (costaPhysicalHolePlaneIsometry e⁻¹ w) = w := by
    calc
      _ = costaPhysicalHolePlaneIsometry (e * e⁻¹) w :=
        (costaPhysicalHolePlaneIsometry_mul e e⁻¹ w).symm
      _ = costaPhysicalHolePlaneIsometry 1 w := by rw [mul_inv_cancel]
      _ = w := costaPhysicalHolePlaneIsometry_one w
  rw [hv, hw]

def costaPhysicalHoleHessianPullbackContinuous (ε : ℝ) (e : costaArticleSymmetryGroup)
    (H : C(CostaPhysicalHoleCarrier ε, ℂ →L[ℝ] (ℂ →L[ℝ] ℝ))) :
    C(CostaPhysicalHoleCarrier ε, ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) :=
  ⟨fun q => costaPhysicalHoleHessianPullbackCLM e
      (H (costaPhysicalHoleAction ε e q)),
    (costaPhysicalHoleHessianPullbackCLM e).continuous.comp
      (H.continuous.comp (costaPhysicalHoleAction_isometry ε e).continuous)⟩

lemma costaPhysicalHoleHessianPullbackContinuous_apply
    (ε : ℝ) (e : costaArticleSymmetryGroup)
    (H : C(CostaPhysicalHoleCarrier ε, ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)))
    (q : CostaPhysicalHoleCarrier ε) :
    costaPhysicalHoleHessianPullbackContinuous ε e H q =
      costaPhysicalHoleHessianPullbackCLM e (H (costaPhysicalHoleAction ε e q)) := rfl

lemma costaPhysicalHoleHessianPullbackContinuous_difference
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup)
    (H : C(CostaPhysicalHoleCarrier ε, ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)))
    (p : LocalWeightedHolderPairs (CostaPhysicalHoleCarrier ε)
      (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))) :
    localWeightedHolderDifference α
      (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
      (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))
      (costaPhysicalHoleHessianPullbackContinuous ε e H) p =
    costaPhysicalHoleHessianPullbackCLM e
      (localWeightedHolderDifference α
        (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
        (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi)) H
        (costaPhysicalHoleHolderPairAction hHM ε e p)) := by
  change localWeightedHolderDifference α _ _ (fun q =>
    costaPhysicalHoleHessianPullbackCLM e (H (costaPhysicalHoleAction ε e q))) p = _
  calc
    _ = costaPhysicalHoleHessianPullbackCLM e
        (localWeightedHolderDifference α
          (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
          (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))
          (fun q => H (costaPhysicalHoleAction ε e q)) p) :=
      localWeightedHolderDifference_post α
        (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
        (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))
        (costaPhysicalHoleHessianPullbackCLM e)
        (fun q => H (costaPhysicalHoleAction ε e q)) p
    _ = _ := congrArg (costaPhysicalHoleHessianPullbackCLM e)
      (costaPhysicalHoleHolderDifference_action hHM ε α e H p)

lemma costaPhysicalHoleHessianPullbackContinuous_member
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (H : ScaledLocalHolderSpace (F := ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) α
      (costaPhysicalHoleWeight hHM ε)) :
    LocalWeightedHolderMember α
      (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
      (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))
      (costaPhysicalHoleHessianPullbackContinuous ε e
        (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε) H)) := by
  have hH := (scaledLocalHolderSpace_norm_iff α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) H ‖H‖ (norm_nonneg H)).mp le_rfl
  apply (LocalWeightedHolderMember_iff_bound α _ _ _).mpr
  refine ⟨‖H‖, norm_nonneg H, ?_⟩
  intro p
  rw [costaPhysicalHoleHessianPullbackContinuous_difference hHM ε α e
    (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) H) p]
  calc
    ‖costaPhysicalHoleHessianPullbackCLM e (localWeightedHolderDifference α
        (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
        (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))
        (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε) H)
        (costaPhysicalHoleHolderPairAction hHM ε e p))‖ ≤
      ‖costaPhysicalHoleHessianPullbackCLM e‖ * ‖localWeightedHolderDifference α
        (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
        (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))
        (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε) H)
        (costaPhysicalHoleHolderPairAction hHM ε e p)‖ :=
      (costaPhysicalHoleHessianPullbackCLM e).le_opNorm _
    _ ≤ 1 * ‖localWeightedHolderDifference α
        (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
        (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))
        (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε) H)
        (costaPhysicalHoleHolderPairAction hHM ε e p)‖ :=
      mul_le_mul_of_nonneg_right (costaPhysicalHoleHessianPullbackCLM_norm_le e)
        (norm_nonneg _)
    _ = ‖localWeightedHolderDifference α
        (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
        (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))
        (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε) H)
        (costaPhysicalHoleHolderPairAction hHM ε e p)‖ := one_mul _
    _ ≤ ‖H‖ := hH.2 (costaPhysicalHoleHolderPairAction hHM ε e p)

def costaPhysicalHoleHessianHolderPullbackValue
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (H : ScaledLocalHolderSpace (F := ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) α
      (costaPhysicalHoleWeight hHM ε)) :
    ScaledLocalHolderSpace (F := ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) α
      (costaPhysicalHoleWeight hHM ε) :=
  localWeightedHolderOfMember α (costaPhysicalHoleWeight hHM ε)
    (fun q => (costaPhysicalHoleWeight_pos hHM ε hε q).ne')
    (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
    (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))
    (costaPhysicalHoleHessianPullbackContinuous ε e
      (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) H))
    (costaPhysicalHoleHessianPullbackContinuous_member hHM ε hε α e H)

lemma costaPhysicalHoleHessianHolderPullbackValue_read
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (H : ScaledLocalHolderSpace (F := ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) α
      (costaPhysicalHoleWeight hHM ε)) :
    scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε)
      (costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e H) =
    costaPhysicalHoleHessianPullbackContinuous ε e
      (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) H) :=
  localWeightedHolderOfMember_toContinuous _ _ _ _ _ _ _

lemma costaPhysicalHoleHessianHolderPullbackValue_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (H : ScaledLocalHolderSpace (F := ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) α
      (costaPhysicalHoleWeight hHM ε)) :
    ‖costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e H‖ ≤ ‖H‖ := by
  have hH := (scaledLocalHolderSpace_norm_iff α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) H ‖H‖ (norm_nonneg H)).mp le_rfl
  apply (scaledLocalHolderSpace_norm_iff α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε)
    (costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e H)
    ‖H‖ (norm_nonneg H)).mpr
  rw [costaPhysicalHoleHessianHolderPullbackValue_read]
  constructor
  · intro q
    rw [costaPhysicalHoleHessianPullbackContinuous_apply]
    have hTcontract (x : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) :
        ‖costaPhysicalHoleHessianPullbackCLM e x‖ ≤ ‖x‖ := by
      calc
        ‖costaPhysicalHoleHessianPullbackCLM e x‖ ≤
            ‖costaPhysicalHoleHessianPullbackCLM e‖ * ‖x‖ :=
          (costaPhysicalHoleHessianPullbackCLM e).le_opNorm _
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right
          (costaPhysicalHoleHessianPullbackCLM_norm_le e) (norm_nonneg _)
        _ = ‖x‖ := one_mul _
    calc
      costaPhysicalHoleWeight hHM ε q *
          ‖costaPhysicalHoleHessianPullbackCLM e
            (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
              (costaPhysicalHoleWeight_pos hHM ε hε) H
          (costaPhysicalHoleAction ε e q))‖ ≤
        costaPhysicalHoleWeight hHM ε q *
          ‖scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
            (costaPhysicalHoleWeight_pos hHM ε hε) H
            (costaPhysicalHoleAction ε e q)‖ :=
          mul_le_mul_of_nonneg_left (hTcontract _) (costaPhysicalHoleWeight_pos hHM ε hε q).le
      _ = costaPhysicalHoleWeight hHM ε (costaPhysicalHoleAction ε e q) *
          ‖scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
            (costaPhysicalHoleWeight_pos hHM ε hε) H
            (costaPhysicalHoleAction ε e q)‖ := by
          exact congrArg (fun t : ℝ => t * ‖scaledLocalHolderToContinuous α
            (costaPhysicalHoleWeight hHM ε) (costaPhysicalHoleWeight_pos hHM ε hε) H
            (costaPhysicalHoleAction ε e q)‖)
            (costaPhysicalHoleWeight_action hHM ε e q).symm
      _ ≤ ‖H‖ := hH.1 (costaPhysicalHoleAction ε e q)
  · intro p
    rw [costaPhysicalHoleHessianPullbackContinuous_difference hHM ε α e
      (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) H) p]
    calc
      ‖costaPhysicalHoleHessianPullbackCLM e (localWeightedHolderDifference α
          (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
          (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))
          (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
            (costaPhysicalHoleWeight_pos hHM ε hε) H)
          (costaPhysicalHoleHolderPairAction hHM ε e p))‖ ≤
        ‖costaPhysicalHoleHessianPullbackCLM e‖ * ‖localWeightedHolderDifference α
          (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
          (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))
          (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
            (costaPhysicalHoleWeight_pos hHM ε hε) H)
          (costaPhysicalHoleHolderPairAction hHM ε e p)‖ :=
        (costaPhysicalHoleHessianPullbackCLM e).le_opNorm _
      _ ≤ 1 * ‖localWeightedHolderDifference α
          (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
          (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))
          (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
            (costaPhysicalHoleWeight_pos hHM ε hε) H)
          (costaPhysicalHoleHolderPairAction hHM ε e p)‖ :=
        mul_le_mul_of_nonneg_right (costaPhysicalHoleHessianPullbackCLM_norm_le e)
          (norm_nonneg _)
      _ = ‖localWeightedHolderDifference α
          (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
          (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))
          (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
            (costaPhysicalHoleWeight_pos hHM ε hε) H)
          (costaPhysicalHoleHolderPairAction hHM ε e p)‖ := one_mul _
      _ ≤ ‖H‖ := hH.2 (costaPhysicalHoleHolderPairAction hHM ε e p)

lemma costaPhysicalHoleHessianHolderPullbackValue_left_inverse
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (H : ScaledLocalHolderSpace (F := ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) α
      (costaPhysicalHoleWeight hHM ε)) :
    costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e⁻¹
      (costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e H) = H := by
  apply scaledLocalHolderToContinuous_injective α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε)
  rw [costaPhysicalHoleHessianHolderPullbackValue_read,
    costaPhysicalHoleHessianHolderPullbackValue_read]
  apply ContinuousMap.ext
  intro q
  rw [costaPhysicalHoleHessianPullbackContinuous_apply,
    costaPhysicalHoleHessianPullbackContinuous_apply]
  change costaPhysicalHoleHessianPullbackCLM e⁻¹
    (costaPhysicalHoleHessianPullbackCLM e
      (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) H
        (costaPhysicalHoleAction ε e (costaPhysicalHoleAction ε e⁻¹ q)))) = _
  rw [← costaPhysicalHoleAction_mul ε e e⁻¹ q, mul_inv_cancel,
    costaPhysicalHoleAction_one]
  exact costaPhysicalHoleHessianPullbackCLM_left_inverse e _

lemma costaPhysicalHoleHessianHolderPullbackValue_norm_eq
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (H : ScaledLocalHolderSpace (F := ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) α
      (costaPhysicalHoleWeight hHM ε)) :
    ‖costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e H‖ = ‖H‖ := by
  apply le_antisymm (costaPhysicalHoleHessianHolderPullbackValue_norm_le hHM ε hε α e H)
  have h := costaPhysicalHoleHessianHolderPullbackValue_norm_le hHM ε hε α e⁻¹
    (costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e H)
  rw [costaPhysicalHoleHessianHolderPullbackValue_left_inverse hHM ε hε α e H] at h
  exact h

def costaPhysicalHoleHessianHolderPullback (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) (e : costaArticleSymmetryGroup) :
    ScaledLocalHolderSpace (F := ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) α
      (costaPhysicalHoleWeight hHM ε) →L[ℝ]
    ScaledLocalHolderSpace (F := ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) α
      (costaPhysicalHoleWeight hHM ε) :=
  LinearMap.mkContinuous
    { toFun := costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e
      map_add' := by
        intro H K
        apply scaledLocalHolderToContinuous_injective α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε)
        rw [map_add, costaPhysicalHoleHessianHolderPullbackValue_read,
          costaPhysicalHoleHessianHolderPullbackValue_read,
          costaPhysicalHoleHessianHolderPullbackValue_read]
        ext q
        simp [costaPhysicalHoleHessianPullbackContinuous, map_add]
      map_smul' := by
        intro t H
        apply scaledLocalHolderToContinuous_injective α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε)
        rw [map_smul, costaPhysicalHoleHessianHolderPullbackValue_read,
          costaPhysicalHoleHessianHolderPullbackValue_read]
        ext q
        simp [costaPhysicalHoleHessianPullbackContinuous, map_smul] }
    1 (by
      intro H
      change ‖costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e H‖ ≤ 1 * ‖H‖
      simpa only [one_mul] using
        costaPhysicalHoleHessianHolderPullbackValue_norm_le hHM ε hε α e H)

lemma costaPhysicalHoleHessianHolderPullback_apply
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (H : ScaledLocalHolderSpace (F := ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) α
      (costaPhysicalHoleWeight hHM ε)) :
    costaPhysicalHoleHessianHolderPullback hHM ε hε α e H =
      costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e H := rfl


lemma costaPhysicalHoleHessianHolderPullbackValue_map_add
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (H K : ScaledLocalHolderSpace (F := ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) α
      (costaPhysicalHoleWeight hHM ε)) :
    costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e (H + K) =
      costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e H +
        costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e K := by
  rw [← costaPhysicalHoleHessianHolderPullback_apply hHM ε hε α e (H + K), map_add,
    costaPhysicalHoleHessianHolderPullback_apply,
    costaPhysicalHoleHessianHolderPullback_apply]

lemma costaPhysicalHoleHessianHolderPullbackValue_smul
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup) (t : ℝ)
    (H : ScaledLocalHolderSpace (F := ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) α
      (costaPhysicalHoleWeight hHM ε)) :
    costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e (t • H) =
      t • costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e H := by
  rw [← costaPhysicalHoleHessianHolderPullback_apply hHM ε hε α e (t • H), map_smul,
    costaPhysicalHoleHessianHolderPullback_apply]

def costaPhysicalHoleGradientPullbackValue (ε : ℝ) (e : costaArticleSymmetryGroup)
    (D : C(CostaPhysicalHoleCarrier ε, ℂ →L[ℝ] ℝ)) :
    C(CostaPhysicalHoleCarrier ε, ℂ →L[ℝ] ℝ) :=
  ⟨fun q => costaPhysicalHoleGradientPostcomposition e
      (D (costaPhysicalHoleAction ε e q)),
    (costaPhysicalHoleGradientPostcomposition e).continuous.comp
      (D.continuous.comp (costaPhysicalHoleAction_isometry ε e).continuous)⟩

lemma costaPhysicalHoleGradientPullbackValue_apply
    (ε : ℝ) (e : costaArticleSymmetryGroup)
    (D : C(CostaPhysicalHoleCarrier ε, ℂ →L[ℝ] ℝ))
    (q : CostaPhysicalHoleCarrier ε) :
    costaPhysicalHoleGradientPullbackValue ε e D q =
      costaPhysicalHoleGradientPostcomposition e
        (D (costaPhysicalHoleAction ε e q)) := rfl

lemma costaPhysicalHoleGradientPullbackValue_left_inverse
    (ε : ℝ) (e : costaArticleSymmetryGroup)
    (D : C(CostaPhysicalHoleCarrier ε, ℂ →L[ℝ] ℝ)) :
    costaPhysicalHoleGradientPullbackValue ε e⁻¹
      (costaPhysicalHoleGradientPullbackValue ε e D) = D := by
  apply ContinuousMap.ext
  intro q
  rw [costaPhysicalHoleGradientPullbackValue_apply,
    costaPhysicalHoleGradientPullbackValue_apply]
  have hq : costaPhysicalHoleAction ε e (costaPhysicalHoleAction ε e⁻¹ q) = q := by
    rw [← costaPhysicalHoleAction_mul, mul_inv_cancel, costaPhysicalHoleAction_one]
  have hv (v : ℂ) : costaPhysicalHolePlaneIsometry e
      (costaPhysicalHolePlaneIsometry e⁻¹ v) = v := by
    calc
      _ = costaPhysicalHolePlaneIsometry (e * e⁻¹) v :=
        (costaPhysicalHolePlaneIsometry_mul e e⁻¹ v).symm
      _ = costaPhysicalHolePlaneIsometry 1 v := by rw [mul_inv_cancel]
      _ = v := costaPhysicalHolePlaneIsometry_one v
  apply ContinuousLinearMap.ext
  intro v
  simp [costaPhysicalHoleGradientPostcomposition, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, hq, hv]

lemma costaPhysicalHoleGradientPullbackValue_norm_le
    (ε : ℝ) (e : costaArticleSymmetryGroup)
    (D : C(CostaPhysicalHoleCarrier ε, ℂ →L[ℝ] ℝ)) :
    ‖costaPhysicalHoleGradientPullbackValue ε e D‖ ≤ ‖D‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg D)).mpr
  intro q
  calc
    ‖costaPhysicalHoleGradientPullbackValue ε e D q‖ ≤
        ‖D (costaPhysicalHoleAction ε e q)‖ := by
      rw [costaPhysicalHoleGradientPullbackValue_apply]
      exact costaPhysicalHoleGradientPostcomposition_norm_le e _
    _ ≤ ‖D‖ := D.norm_coe_le_norm _

lemma costaPhysicalHoleGradientPullbackValue_norm_eq
    (ε : ℝ) (e : costaArticleSymmetryGroup)
    (D : C(CostaPhysicalHoleCarrier ε, ℂ →L[ℝ] ℝ)) :
    ‖costaPhysicalHoleGradientPullbackValue ε e D‖ = ‖D‖ := by
  apply le_antisymm (costaPhysicalHoleGradientPullbackValue_norm_le ε e D)
  have h := costaPhysicalHoleGradientPullbackValue_norm_le ε e⁻¹
    (costaPhysicalHoleGradientPullbackValue ε e D)
  rw [costaPhysicalHoleGradientPullbackValue_left_inverse ε e D] at h
  exact h

lemma costaPhysicalHoleGradientPullbackValue_map_add
    (ε : ℝ) (e : costaArticleSymmetryGroup)
    (D E : C(CostaPhysicalHoleCarrier ε, ℂ →L[ℝ] ℝ)) :
    costaPhysicalHoleGradientPullbackValue ε e (D + E) =
      costaPhysicalHoleGradientPullbackValue ε e D +
        costaPhysicalHoleGradientPullbackValue ε e E := by
  apply ContinuousMap.ext
  intro q
  rw [costaPhysicalHoleGradientPullbackValue_apply]
  simp only [ContinuousMap.add_apply, costaPhysicalHoleGradientPullbackValue_apply,
    map_add]

lemma costaPhysicalHoleGradientPullbackValue_smul
    (ε : ℝ) (e : costaArticleSymmetryGroup) (t : ℝ)
    (D : C(CostaPhysicalHoleCarrier ε, ℂ →L[ℝ] ℝ)) :
    costaPhysicalHoleGradientPullbackValue ε e (t • D) =
      t • costaPhysicalHoleGradientPullbackValue ε e D := by
  apply ContinuousMap.ext
  intro q
  rw [costaPhysicalHoleGradientPullbackValue_apply]
  simp only [ContinuousMap.smul_apply, costaPhysicalHoleGradientPullbackValue_apply,
    map_smul]

/-- The transformed source gradient has an actual derivative on the open
lift, and its derivative is the original Hessian acted on both tangent slots. -/
lemma costaPhysicalHoleSourceGradientPullback_hasFDerivAt
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (z : costaPhysicalHoleInteriorLift ε) :
    HasFDerivAt
      (openLiftReading (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε)
        (costaPhysicalHoleGradientPullbackValue ε e u.val.2.1))
      (costaPhysicalHoleHessianPullback e
        (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
          (costaPhysicalHoleInteriorReading ε (costaPhysicalHoleInteriorLiftAction ε e z))))
      z.val := by
  let q' := costaPhysicalHoleInteriorLiftAction ε e z
  let A := costaPhysicalHolePlaneIsometry e
  let P := costaPhysicalHoleGradientPostcomposition e
  let D := u.val.2.1
  let f := openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε) D
  let g := openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε) (costaPhysicalHoleGradientPullbackValue ε e D)
  have hderiv := weightedOpenC2Graph_second_derivative α
    (costaPhysicalHoleWeight hHM ε) (costaPhysicalHoleWeight_pos hHM ε hε)
    (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε) u q'
  have hcomp := hderiv.comp z.val A.toContinuousLinearMap.hasFDerivAt
  have hpost := P.hasFDerivAt.comp z.val hcomp
  have hlocal : g =ᶠ[𝓝 z.val] (fun x : ℂ => P (f (A x))) := by
    filter_upwards [(costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds z.property] with x hx
    change openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (costaPhysicalHoleGradientPullbackValue ε e D) x = _
    rw [openLiftReading_mem _ _ _ ⟨x, hx⟩]
    rw [costaPhysicalHoleGradientPullbackValue_apply]
    change P (D (costaPhysicalHoleAction ε e
      (costaPhysicalHoleInteriorReading ε ⟨x, hx⟩))) = P (f (A x))
    rw [← costaPhysicalHoleInteriorReading_action ε e ⟨x, hx⟩]
    change P (D (costaPhysicalHoleInteriorReading ε
      (costaPhysicalHoleInteriorLiftAction ε e ⟨x, hx⟩))) =
      P (openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε) D (A x))
    have hAx : A x = (costaPhysicalHoleInteriorLiftAction ε e ⟨x, hx⟩).val := rfl
    rw [hAx, openLiftReading_mem _ _ _
      (costaPhysicalHoleInteriorLiftAction ε e ⟨x, hx⟩)]
  change HasFDerivAt g _ z.val
  exact hpost.congr_of_eventuallyEq hlocal

lemma costaPhysicalHoleWeightedSourceValuePullback_eq
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleContinuousPullback ε e u.val.1) =
    costaPhysicalHoleContinuousPullback ε e
      (costaWeightedSourceValueContinuousOperator hHM ε hε α u) := by
  ext q
  change costaPhysicalHoleWeight hHM ε q *
      u.val.1 (costaPhysicalHoleAction ε e q) =
    costaWeightedSourceValueContinuousOperator hHM ε hε α u
      (costaPhysicalHoleAction ε e q)
  rw [costaWeightedSourceValueContinuousOperator_apply,
    localWeightedHolderScalarMultiplier_apply]
  rw [costaPhysicalHoleWeight_action]
  simp only [smul_eq_mul]

/-- The full weighted two-jet source carries the actual article symmetry.
The value, covector, and Holder Hessian are all transformed on their native
carriers, and membership follows from the two genuine derivative graphs. -/
def costaPhysicalHoleWeightedSourcePullbackValue
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    CostaPhysicalHoleWeightedSource hHM ε hε α := by
  let f := costaPhysicalHoleContinuousPullback ε e u.val.1
  let D := costaPhysicalHoleGradientPullbackValue ε e u.val.2.1
  let H := costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e u.val.2.2
  refine ⟨(f, (D, H)), ?_⟩
  change (∀ z : costaPhysicalHoleInteriorLift ε,
      HasFDerivAt
        (openLiftReading (costaPhysicalHoleInteriorLift ε)
          (costaPhysicalHoleInteriorReading ε)
          (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) f))
        (D (costaPhysicalHoleInteriorReading ε z)) z.val) ∧
    (∀ z : costaPhysicalHoleInteriorLift ε,
      HasFDerivAt
        (openLiftReading (costaPhysicalHoleInteriorLift ε)
          (costaPhysicalHoleInteriorReading ε) D)
        (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε) H
          (costaPhysicalHoleInteriorReading ε z)) z.val)
  constructor
  · intro z
    have hvalue := costaPhysicalHoleWeightedSourceValuePullback_eq hHM ε hε α e u
    have hD : D (costaPhysicalHoleInteriorReading ε z) =
        (u.val.2.1 (costaPhysicalHoleInteriorReading ε
          (costaPhysicalHoleInteriorLiftAction ε e z))).comp
          (costaPhysicalHolePlaneIsometry e).toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro v
      rw [costaPhysicalHoleGradientPullbackValue_apply,
        ← costaPhysicalHoleInteriorReading_action]
      rfl
    rw [hvalue, hD]
    exact costaPhysicalHoleSourceValuePullback_hasFDerivAt hHM ε hε α e u z
  · intro z
    have hH : scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) H
        (costaPhysicalHoleInteriorReading ε z) =
      costaPhysicalHoleHessianPullback e
        (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
          (costaPhysicalHoleInteriorReading ε
            (costaPhysicalHoleInteriorLiftAction ε e z))) := by
      rw [costaPhysicalHoleHessianHolderPullbackValue_read,
        costaPhysicalHoleHessianPullbackContinuous_apply,
        ← costaPhysicalHoleInteriorReading_action]
      exact (costaPhysicalHoleHessianPullbackCLM_eq e _).symm
    rw [hH]
    exact costaPhysicalHoleSourceGradientPullback_hasFDerivAt hHM ε hε α e u z

lemma costaPhysicalHoleWeightedSourcePullbackValue_map_add
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaPhysicalHoleWeightedSourcePullbackValue hHM ε hε α e (u + v) =
      costaPhysicalHoleWeightedSourcePullbackValue hHM ε hε α e u +
        costaPhysicalHoleWeightedSourcePullbackValue hHM ε hε α e v := by
  apply Subtype.ext
  change
    (costaPhysicalHoleContinuousPullback ε e (u.val.1 + v.val.1),
      (costaPhysicalHoleGradientPullbackValue ε e (u.val.2.1 + v.val.2.1),
        costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e
          (u.val.2.2 + v.val.2.2))) =
    (costaPhysicalHoleContinuousPullback ε e u.val.1 +
        costaPhysicalHoleContinuousPullback ε e v.val.1,
      (costaPhysicalHoleGradientPullbackValue ε e u.val.2.1 +
          costaPhysicalHoleGradientPullbackValue ε e v.val.2.1,
        costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e u.val.2.2 +
          costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e v.val.2.2))
  apply Prod.ext
  · exact map_add (costaPhysicalHoleContinuousPullback ε e) _ _
  · apply Prod.ext
    · exact costaPhysicalHoleGradientPullbackValue_map_add ε e _ _
    · exact costaPhysicalHoleHessianHolderPullbackValue_map_add hHM ε hε α e _ _

lemma costaPhysicalHoleWeightedSourcePullbackValue_smul
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup) (t : ℝ)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaPhysicalHoleWeightedSourcePullbackValue hHM ε hε α e (t • u) =
      t • costaPhysicalHoleWeightedSourcePullbackValue hHM ε hε α e u := by
  apply Subtype.ext
  change
    (costaPhysicalHoleContinuousPullback ε e (t • u.val.1),
      (costaPhysicalHoleGradientPullbackValue ε e (t • u.val.2.1),
        costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e (t • u.val.2.2))) =
    (t • costaPhysicalHoleContinuousPullback ε e u.val.1,
      (t • costaPhysicalHoleGradientPullbackValue ε e u.val.2.1,
        t • costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e u.val.2.2))
  apply Prod.ext
  · exact map_smul (costaPhysicalHoleContinuousPullback ε e) t _
  · apply Prod.ext
    · exact costaPhysicalHoleGradientPullbackValue_smul ε e t _
    · exact costaPhysicalHoleHessianHolderPullbackValue_smul hHM ε hε α e t _

lemma costaPhysicalHoleWeightedSourcePullbackValue_norm_eq
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    ‖costaPhysicalHoleWeightedSourcePullbackValue hHM ε hε α e u‖ = ‖u‖ := by
  change max ‖costaPhysicalHoleContinuousPullback ε e u.val.1‖
      (max ‖costaPhysicalHoleGradientPullbackValue ε e u.val.2.1‖
        ‖costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e u.val.2.2‖) =
    max ‖u.val.1‖ (max ‖u.val.2.1‖ ‖u.val.2.2‖)
  rw [costaPhysicalHoleContinuousPullback_norm_eq]
  rw [costaPhysicalHoleGradientPullbackValue_norm_eq]
  exact congrArg (fun r : ℝ => max ‖u.val.1‖ (max ‖u.val.2.1‖ r))
    (costaPhysicalHoleHessianHolderPullbackValue_norm_eq hHM ε hε α e u.val.2.2)

/-- The full source-space symmetry is a bounded linear operator on the actual
weighted two-jet subtype. Its operator norm is one, and it preserves the
source norm exactly. -/
def costaPhysicalHoleWeightedSourcePullback
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup) :
    CostaPhysicalHoleWeightedSource hHM ε hε α →L[ℝ]
      CostaPhysicalHoleWeightedSource hHM ε hε α :=
  LinearMap.mkContinuous
    { toFun := costaPhysicalHoleWeightedSourcePullbackValue hHM ε hε α e
      map_add' := costaPhysicalHoleWeightedSourcePullbackValue_map_add hHM ε hε α e
      map_smul' := by
        intro t u
        exact costaPhysicalHoleWeightedSourcePullbackValue_smul hHM ε hε α e t u }
    1 (by
      intro u
      change ‖costaPhysicalHoleWeightedSourcePullbackValue hHM ε hε α e u‖ ≤
        1 * ‖u‖
      rw [costaPhysicalHoleWeightedSourcePullbackValue_norm_eq]
      exact le_of_eq (one_mul ‖u‖).symm)

@[simp] lemma costaPhysicalHoleWeightedSourcePullback_apply
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u =
      costaPhysicalHoleWeightedSourcePullbackValue hHM ε hε α e u := rfl


lemma costaPhysicalHoleWeightedSourcePullbackValue_left_inverse
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaPhysicalHoleWeightedSourcePullbackValue hHM ε hε α e⁻¹
      (costaPhysicalHoleWeightedSourcePullbackValue hHM ε hε α e u) = u := by
  apply Subtype.ext
  change
    (costaPhysicalHoleContinuousPullback ε e⁻¹
        (costaPhysicalHoleContinuousPullback ε e u.val.1),
      (costaPhysicalHoleGradientPullbackValue ε e⁻¹
          (costaPhysicalHoleGradientPullbackValue ε e u.val.2.1),
        costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e⁻¹
          (costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e u.val.2.2))) =
      (u.val.1, u.val.2)
  apply Prod.ext
  · apply ContinuousMap.ext
    intro q
    change u.val.1 (costaPhysicalHoleAction ε e
      (costaPhysicalHoleAction ε e⁻¹ q)) = u.val.1 q
    rw [← costaPhysicalHoleAction_mul ε e e⁻¹ q, mul_inv_cancel,
      costaPhysicalHoleAction_one]
  · apply Prod.ext
    · exact costaPhysicalHoleGradientPullbackValue_left_inverse ε e u.val.2.1
    · exact costaPhysicalHoleHessianHolderPullbackValue_left_inverse hHM ε hε α e u.val.2.2


/-- Raw source pullback is contravariant, as expected from precomposition.
The Hessian term uses the same plane composition law on both tensor slots. -/
lemma costaPhysicalHoleWeightedSourcePullbackValue_mul
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e f : costaArticleSymmetryGroup)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaPhysicalHoleWeightedSourcePullbackValue hHM ε hε α e
      (costaPhysicalHoleWeightedSourcePullbackValue hHM ε hε α f u) =
    costaPhysicalHoleWeightedSourcePullbackValue hHM ε hε α (f * e) u := by
  apply Subtype.ext
  change
    (costaPhysicalHoleContinuousPullback ε e
        (costaPhysicalHoleContinuousPullback ε f u.val.1),
      (costaPhysicalHoleGradientPullbackValue ε e
          (costaPhysicalHoleGradientPullbackValue ε f u.val.2.1),
        costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α e
          (costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α f u.val.2.2))) =
      (costaPhysicalHoleContinuousPullback ε (f * e) u.val.1,
        (costaPhysicalHoleGradientPullbackValue ε (f * e) u.val.2.1,
          costaPhysicalHoleHessianHolderPullbackValue hHM ε hε α (f * e) u.val.2.2))
  apply Prod.ext
  · apply ContinuousMap.ext
    intro q
    change u.val.1 (costaPhysicalHoleAction ε f
      (costaPhysicalHoleAction ε e q)) = u.val.1 (costaPhysicalHoleAction ε (f * e) q)
    rw [← costaPhysicalHoleAction_mul ε f e q]
  · apply Prod.ext
    · apply ContinuousMap.ext
      intro q
      apply ContinuousLinearMap.ext
      intro v
      change u.val.2.1 (costaPhysicalHoleAction ε f
          (costaPhysicalHoleAction ε e q))
          (costaPhysicalHolePlaneIsometry f (costaPhysicalHolePlaneIsometry e v)) =
        u.val.2.1 (costaPhysicalHoleAction ε (f * e) q)
          (costaPhysicalHolePlaneIsometry (f * e) v)
      rw [← costaPhysicalHoleAction_mul ε f e q,
        ← costaPhysicalHolePlaneIsometry_mul f e v]
    · apply scaledLocalHolderToContinuous_injective α
        (costaPhysicalHoleWeight hHM ε) (costaPhysicalHoleWeight_pos hHM ε hε)
      rw [costaPhysicalHoleHessianHolderPullbackValue_read,
        costaPhysicalHoleHessianHolderPullbackValue_read,
        costaPhysicalHoleHessianHolderPullbackValue_read]
      apply ContinuousMap.ext
      intro q
      rw [costaPhysicalHoleHessianPullbackContinuous_apply,
        costaPhysicalHoleHessianPullbackContinuous_apply]
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousLinearMap.ext
      intro w
      rw [costaPhysicalHoleHessianPullbackCLM_apply,
        costaPhysicalHoleHessianPullbackCLM_apply]
      change scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
          (costaPhysicalHoleAction ε f (costaPhysicalHoleAction ε e q))
          (costaPhysicalHolePlaneIsometry f (costaPhysicalHolePlaneIsometry e v))
          (costaPhysicalHolePlaneIsometry f (costaPhysicalHolePlaneIsometry e w)) =
        scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
          (costaPhysicalHoleAction ε (f * e) q)
          (costaPhysicalHolePlaneIsometry (f * e) v)
          (costaPhysicalHolePlaneIsometry (f * e) w)
      rw [← costaPhysicalHoleAction_mul ε f e q,
        ← costaPhysicalHolePlaneIsometry_mul f e v,
        ← costaPhysicalHolePlaneIsometry_mul f e w]

lemma costaPhysicalHoleWeightedSourcePullback_mul
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e f : costaArticleSymmetryGroup)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaPhysicalHoleWeightedSourcePullback hHM ε hε α e
      (costaPhysicalHoleWeightedSourcePullback hHM ε hε α f u) =
    costaPhysicalHoleWeightedSourcePullback hHM ε hε α (f * e) u := by
  rw [costaPhysicalHoleWeightedSourcePullback_apply,
    costaPhysicalHoleWeightedSourcePullback_apply,
    costaPhysicalHoleWeightedSourcePullback_apply]
  exact costaPhysicalHoleWeightedSourcePullbackValue_mul hHM ε hε α e f u

@[simp] lemma costaPhysicalHoleWeightedSourcePullbackValue_one
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaPhysicalHoleWeightedSourcePullbackValue hHM ε hε α 1 u = u := by
  have hmul := costaPhysicalHoleWeightedSourcePullbackValue_mul
    hHM ε hε α 1 1 u
  rw [one_mul] at hmul
  have hinv := costaPhysicalHoleWeightedSourcePullbackValue_left_inverse
    hHM ε hε α 1 u
  calc
    costaPhysicalHoleWeightedSourcePullbackValue hHM ε hε α 1 u =
        costaPhysicalHoleWeightedSourcePullbackValue hHM ε hε α 1
          (costaPhysicalHoleWeightedSourcePullbackValue hHM ε hε α 1 u) := hmul.symm
    _ = u := hinv

@[simp] lemma costaPhysicalHoleWeightedSourcePullback_one
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaPhysicalHoleWeightedSourcePullback hHM ε hε α 1 u = u := by
  rw [costaPhysicalHoleWeightedSourcePullback_apply]
  exact costaPhysicalHoleWeightedSourcePullbackValue_one hHM ε hε α u


end SteklovLean.Costa
