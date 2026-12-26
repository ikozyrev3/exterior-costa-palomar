module

public import SteklovLean.Costa.BoundarySymmetryAction
public import SteklovLean.Costa.PhysicalHoleLiftSymmetry

@[expose] public section

/-! Boundary readings of the actual weighted-source action. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2000000
namespace SteklovLean.Costa
open Set Manifold Bundle
open scoped Topology ContDiff Manifold NNReal

def complexCovectorGradientVector (B : ℂ →L[ℝ] ℝ) : ℂ :=
  (B 1 : ℂ) + (B Complex.I : ℂ) * Complex.I

lemma complexCovectorGradientVector_apply (B : ℂ →L[ℝ] ℝ) (z : ℂ) :
    B z = inner ℝ (complexCovectorGradientVector B) z := by
  rw [complexCovector_apply_re_im]
  simp [complexCovectorGradientVector, real_inner_eq_re_inner ℂ,
    RCLike.inner_apply, Complex.mul_re, Complex.mul_im]

lemma complexCovectorRotated_eq_I_mul_gradient (B : ℂ →L[ℝ] ℝ) :
    complexCovectorRotated B = Complex.I * complexCovectorGradientVector B := by
  apply Complex.ext
  · simp [complexCovectorRotated, complexCovectorGradientVector,
      Complex.mul_re, Complex.mul_im]
  · simp [complexCovectorRotated, complexCovectorGradientVector,
      Complex.mul_re, Complex.mul_im]

lemma complexCovectorUnitOutward_eq_neg_gradient (B : ℂ →L[ℝ] ℝ) :
    complexCovectorUnitOutward B =
      (-‖complexCovectorGradientVector B‖⁻¹ : ℝ) • complexCovectorGradientVector B := by
  rw [complexCovectorUnitOutward, complexCovectorUnitTangent,
    complexCovectorRotated_eq_I_mul_gradient, norm_mul, Complex.norm_I, one_mul]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im]
  · simp [Complex.mul_re, Complex.mul_im]

lemma complexCovectorGradientVector_comp_isometry
    (S : ℂ ≃ₗᵢ[ℝ] ℂ) (B : ℂ →L[ℝ] ℝ) :
    complexCovectorGradientVector (B.comp S.symm.toContinuousLinearMap) =
      S (complexCovectorGradientVector B) := by
  have heval (z : ℂ) :
      inner ℝ (complexCovectorGradientVector
        (B.comp S.symm.toContinuousLinearMap)) z =
      inner ℝ (S (complexCovectorGradientVector B)) z := by
    calc
      _ = (B.comp S.symm.toContinuousLinearMap) z :=
        (complexCovectorGradientVector_apply _ _).symm
      _ = B (S.symm z) := rfl
      _ = inner ℝ (complexCovectorGradientVector B) (S.symm z) :=
        complexCovectorGradientVector_apply _ _
      _ = _ := (S.inner_map_eq_flip _ _).symm
  apply Complex.ext
  · have h := heval 1
    simpa [real_inner_eq_re_inner ℂ, RCLike.inner_apply] using h
  · have h := heval Complex.I
    simpa [real_inner_eq_re_inner ℂ, RCLike.inner_apply] using h

lemma complexCovectorUnitOutward_comp_isometry
    (S : ℂ ≃ₗᵢ[ℝ] ℂ) (B : ℂ →L[ℝ] ℝ) :
    complexCovectorUnitOutward (B.comp S.symm.toContinuousLinearMap) =
      S (complexCovectorUnitOutward B) := by
  rw [complexCovectorUnitOutward_eq_neg_gradient,
    complexCovectorUnitOutward_eq_neg_gradient,
    complexCovectorGradientVector_comp_isometry, S.norm_map]
  simp only [map_smul]

lemma costaPhysicalHoleAction_boundaryToHole
    (ε : ℝ) (e : costaArticleSymmetryGroup) (q : CostaPhysicalHoleBoundary ε) :
    costaPhysicalHoleAction ε e (costaPhysicalBoundaryToHole ε q) =
      costaPhysicalBoundaryToHole ε (costaPhysicalBoundaryAction ε e q) := by
  apply Subtype.ext
  rfl

lemma costaWeightedSourceBoundaryValue_pullback_apply
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleBoundary ε) :
    costaWeightedSourceBoundaryValue hHM ε hε α
        (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u) q =
      costaWeightedSourceBoundaryValue hHM ε hε α u
        (costaPhysicalBoundaryAction ε e q) := by
  have hvalue := congrArg (fun f : C(CostaPhysicalHoleCarrier ε, ℝ) =>
      f (costaPhysicalBoundaryToHole ε q))
    (costaPhysicalHoleWeightedSourceValuePullback_eq hHM ε hε α e u)
  change costaPhysicalHoleWeight hHM ε (costaPhysicalBoundaryToHole ε q) *
      (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u).val.1
        (costaPhysicalBoundaryToHole ε q) =
    costaPhysicalHoleWeight hHM ε (costaPhysicalHoleAction ε e
      (costaPhysicalBoundaryToHole ε q)) * u.val.1
        (costaPhysicalHoleAction ε e (costaPhysicalBoundaryToHole ε q))
  rw [costaPhysicalHoleWeightedSourcePullback_apply,
    costaPhysicalHoleWeightedSourcePullbackValue]
  change costaPhysicalHoleWeight hHM ε (costaPhysicalBoundaryToHole ε q) *
      (costaPhysicalHoleContinuousPullback ε e u.val.1)
        (costaPhysicalBoundaryToHole ε q) = _
  rw [costaPhysicalHoleContinuousPullback, ContinuousMap.compCLM_apply,
    ContinuousMap.comp_apply]
  rw [costaPhysicalHoleAction_boundaryToHole]
  exact hvalue

lemma costaWeightedSourceBoundaryGradient_pullback_apply
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleBoundary ε) :
    costaWeightedSourceBoundaryGradient hHM ε hε α
        (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u) q =
      costaPhysicalHoleGradientPostcomposition e
        (costaWeightedSourceBoundaryGradient hHM ε hε α u
          (costaPhysicalBoundaryAction ε e q)) := by
  change (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u).val.2.1
      (costaPhysicalBoundaryToHole ε q) =
    costaPhysicalHoleGradientPostcomposition e
      (u.val.2.1 (costaPhysicalBoundaryToHole ε
        (costaPhysicalBoundaryAction ε e q)))
  rw [costaPhysicalHoleWeightedSourcePullback_apply,
    costaPhysicalHoleWeightedSourcePullbackValue,
    costaPhysicalHoleGradientPullbackValue_apply,
    ← costaPhysicalHoleAction_boundaryToHole]

lemma costaBoundaryFlatLevelCovector_pullback
    (ε : ℝ) (hε : 0 < ε) (e : costaArticleSymmetryGroup)
    (q : CostaPhysicalHoleBoundary ε) :
    costaBoundaryFlatLevelCovector ε (costaPhysicalBoundaryAction ε e q) =
      (costaBoundaryFlatLevelCovector ε q).comp
        (costaPhysicalHolePlaneIsometry e⁻¹).toContinuousLinearMap := by
  let S := costaPhysicalHolePlaneIsometry e
  let F : ℂ → ℝ := costaInvariantTorusSaddleScale ∘ costaTorusProjection
  let q' := costaPhysicalBoundaryAction ε e q
  let z := Quotient.out q.val
  have hz : costaTorusProjection z = q.val := Quotient.out_eq q.val
  have hSz : costaTorusProjection (S z) = q'.val := by
    change costaTorusProjection (costaPhysicalHolePlaneIsometry e z) = _
    rw [costaPhysicalHolePlaneIsometry_projection, hz]
    rfl
  have hinv : F ∘ S = F := by
    funext w
    change costaInvariantTorusSaddleScale
        (costaTorusProjection (costaPhysicalHolePlaneIsometry e w)) = _
    rw [costaPhysicalHolePlaneIsometry_projection]
    exact costaInvariantTorusSaddleScale_invariant e (costaTorusProjection w)
  have hlevelq : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)
      ∞ costaInvariantTorusSaddleScale (costaTorusProjection z) :=
    hz.symm ▸ costaPhysicalBoundary_level_contMDiffAt ε hε q
  have hlevelq' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)
      ∞ costaInvariantTorusSaddleScale (costaTorusProjection (S z)) :=
    hSz.symm ▸ costaPhysicalBoundary_level_contMDiffAt ε hε q'
  have hFq : DifferentiableAt ℝ F z :=
    ((hlevelq.comp z (contMDiff_costaTorusProjection z)).contDiffAt).differentiableAt (by simp)
  have hFq' : DifferentiableAt ℝ F (S z) :=
    ((hlevelq'.comp (S z) (contMDiff_costaTorusProjection (S z))).contDiffAt).differentiableAt (by simp)
  have hSder : HasFDerivAt (fun w : ℂ => S w) S.toContinuousLinearMap z :=
    S.toContinuousLinearMap.hasFDerivAt (x := z)
  have hS : DifferentiableAt ℝ (fun w : ℂ => S w) z := hSder.differentiableAt
  have hSder' : fderiv ℝ (fun w : ℂ => S w) z = S.toContinuousLinearMap := hSder.fderiv
  have hinvDer := congrArg (fun g : ℂ → ℝ => fderiv ℝ g z) hinv
  rw [fderiv_comp z hFq' hS, hSder'] at hinvDer
  have hlevel : fderiv ℝ F (S z) = (fderiv ℝ F z).comp
      S.symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    have hv := congrArg (fun L : ℂ →L[ℝ] ℝ => L (S.symm v)) hinvDer
    change fderiv ℝ F (S z) (S (S.symm v)) = _ at hv
    rw [S.apply_symm_apply] at hv
    exact hv
  rw [costaBoundaryFlatLevelCovector_eq_lift_derivative ε hε q' (S z) hSz,
    costaBoundaryFlatLevelCovector_eq_lift_derivative ε hε q z hz]
  have hSInv : costaPhysicalHolePlaneIsometry e⁻¹ = S.symm := by
    apply LinearIsometryEquiv.ext
    intro w
    have hm := costaPhysicalHolePlaneIsometry_mul e⁻¹ e (S.symm w)
    rw [inv_mul_cancel, costaPhysicalHolePlaneIsometry_one] at hm
    rw [S.apply_symm_apply] at hm
    exact hm.symm
  rw [hSInv]
  exact hlevel

lemma costaBoundaryFlatOutwardNormal_pullback
    (ε : ℝ) (hε : 0 < ε) (e : costaArticleSymmetryGroup)
    (q : CostaPhysicalHoleBoundary ε) :
    costaBoundaryFlatOutwardNormal ε (costaPhysicalBoundaryAction ε e q) =
      costaPhysicalHolePlaneIsometry e (costaBoundaryFlatOutwardNormal ε q) := by
  let S := costaPhysicalHolePlaneIsometry e
  change complexCovectorUnitOutward
      (costaBoundaryFlatLevelCovector ε (costaPhysicalBoundaryAction ε e q)) = _
  rw [costaBoundaryFlatLevelCovector_pullback ε hε e q]
  have hSInv : costaPhysicalHolePlaneIsometry e⁻¹ = S.symm := by
    apply LinearIsometryEquiv.ext
    intro w
    have hm := costaPhysicalHolePlaneIsometry_mul e⁻¹ e (S.symm w)
    rw [inv_mul_cancel, costaPhysicalHolePlaneIsometry_one] at hm
    rw [S.apply_symm_apply] at hm
    exact hm.symm
  rw [hSInv, complexCovectorUnitOutward_comp_isometry]
  rfl

lemma costaWeightedSourceBoundaryFlatNormalReading_pullback_apply
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleBoundary ε) :
    costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α
        (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u) q =
      costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u
        (costaPhysicalBoundaryAction ε e q) := by
  change costaWeightedSourceBoundaryGradient hHM ε hε α
      (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u) q
        (costaBoundaryFlatOutwardNormal ε q) =
    costaWeightedSourceBoundaryGradient hHM ε hε α u
      (costaPhysicalBoundaryAction ε e q)
        (costaBoundaryFlatOutwardNormal ε (costaPhysicalBoundaryAction ε e q))
  rw [costaWeightedSourceBoundaryGradient_pullback_apply,
    costaBoundaryFlatOutwardNormal_pullback ε hε e q]
  rfl

lemma costaEuclideanCover_plane_action (e : costaArticleSymmetryGroup)
    {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaEuclideanCover (costaPhysicalHolePlaneIsometry e z) =
      e.val (costaEuclideanCover z) := by
  let q : costaRegularTorusOpen :=
    ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hz⟩
  have hSz : costaPhysicalHolePlaneIsometry e z ∈ costaRegularParameters := by
    apply (mem_costaRegularTorusDomain _).mp
    change costaTorusProjection (costaPhysicalHolePlaneIsometry e z) ∈ _
    rw [costaPhysicalHolePlaneIsometry_projection]
    exact (costaArticleFullTorusAction_regular e (costaTorusProjection z)).2 q.property
  let q' : costaRegularTorusOpen :=
    ⟨costaTorusProjection (costaPhysicalHolePlaneIsometry e z),
      (mem_costaRegularTorusDomain _).mpr hSz⟩
  have hq' : q' = costaArticleSourceAction e q := by
    apply Subtype.ext
    change costaTorusProjection (costaPhysicalHolePlaneIsometry e z) = _
    rw [costaPhysicalHolePlaneIsometry_projection]
    exact costaArticleFullTorusAction_restrict e q
  calc
    costaEuclideanCover (costaPhysicalHolePlaneIsometry e z) = costaEuclideanTorusMap q' :=
      (costaEuclideanTorusMap_lift hSz).symm
    _ = costaEuclideanTorusMap (costaArticleSourceAction e q) := by rw [hq']
    _ = e.val (costaEuclideanTorusMap q) := costaArticleSourceAction_position e q
    _ = e.val (costaEuclideanCover z) := by
      simpa [q, costaTorusProjection] using congrArg e.val (costaEuclideanTorusMap_lift hz)

lemma costaEuclideanCover_plane_action_fderiv (e : costaArticleSymmetryGroup)
    {z : ℂ} (hz : z ∈ costaRegularParameters) :
    (fderiv ℝ costaEuclideanCover (costaPhysicalHolePlaneIsometry e z)).comp
        (costaPhysicalHolePlaneIsometry e).toContinuousLinearMap =
      e.val.toContinuousLinearMap.comp (fderiv ℝ costaEuclideanCover z) := by
  let S := costaPhysicalHolePlaneIsometry e
  let E := e.val.toContinuousLinearMap
  have hSz : S z ∈ costaRegularParameters := by
    apply (mem_costaRegularTorusDomain _).mp
    change costaTorusProjection (S z) ∈ _
    rw [costaPhysicalHolePlaneIsometry_projection]
    exact (costaArticleFullTorusAction_regular e (costaTorusProjection z)).2
      ((mem_costaRegularTorusDomain z).mpr hz)
  have heq : (fun w : ℂ => costaEuclideanCover (S w)) =ᶠ[𝓝 z]
      (fun w => E (costaEuclideanCover w)) := by
    filter_upwards [isOpen_costaRegularParameters.mem_nhds hz] with w hw
    exact costaEuclideanCover_plane_action e hw
  have hS : HasFDerivAt (fun w : ℂ => S w) S.toContinuousLinearMap z :=
    S.toContinuousLinearMap.hasFDerivAt (x := z)
  have hleft := (hasFDerivAt_costaEuclideanCover hSz).comp z hS
  have hright := E.hasFDerivAt.comp z (hasFDerivAt_costaEuclideanCover hz)
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (costaEuclideanCover ∘ S) z =
    fderiv ℝ (E ∘ costaEuclideanCover) z at hd
  rw [hleft.fderiv, hright.fderiv] at hd
  rw [fderiv_costaEuclideanCover hSz, fderiv_costaEuclideanCover hz]
  simpa [S, E] using hd

lemma costaConformalMetricFactor_lift (z : ℂ) (hz : z ∈ costaRegularParameters) :
    costaConformalMetricFactor
        ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hz⟩ =
      dotProduct (saddleRealDifferential z 1) (saddleRealDifferential z 1) := by
  let z' := Quotient.out (costaTorusProjection z)
  have hp : z' - z ∈ squareLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq (costaTorusProjection z))
  have hl : z + (⟨z' - z, hp⟩ : squareLattice) = z' := by
    dsimp [z']
    ring
  have hperiod := saddleDifferential_add_period ⟨z' - z, hp⟩ z
  rw [hl] at hperiod
  have hreal : saddleRealDifferential z' = saddleRealDifferential z := by
    unfold saddleRealDifferential
    rw [hperiod]
  change dotProduct (saddleRealDifferential z' 1) (saddleRealDifferential z' 1) = _
  rw [hreal]

lemma costaEuclideanDifferential_norm_sq (z v : ℂ) :
    ‖costaEuclideanDifferential z v‖ ^ 2 =
      dotProduct (saddleRealDifferential z v) (saddleRealDifferential z v) := by
  change ‖costaAmbientCoordinates (saddleRealDifferential z v)‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq]
  exact inner_costaAmbientCoordinates _ _

lemma costaConformalMetricFactor_lift_norm_sq (z : ℂ) (hz : z ∈ costaRegularParameters) :
    costaConformalMetricFactor
        ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hz⟩ =
      ‖costaEuclideanDifferential z 1‖ ^ 2 := by
  rw [costaConformalMetricFactor_lift z hz, ← costaEuclideanDifferential_norm_sq]

lemma costaConformalMetricFactor_sourceAction
    (e : costaArticleSymmetryGroup) (q : costaRegularTorusOpen) :
    costaConformalMetricFactor (costaArticleSourceAction e q) =
      costaConformalMetricFactor q := by
  let z := Quotient.out (q : CostaParameterTorus)
  let S := costaPhysicalHolePlaneIsometry e
  have hz : z ∈ costaRegularParameters := costa_chart_center_regular q
  have hqz : costaTorusProjection z = q.val := Quotient.out_eq (q : CostaParameterTorus)
  have hSz : S z ∈ costaRegularParameters := by
    apply (mem_costaRegularTorusDomain _).mp
    change costaTorusProjection (S z) ∈ _
    rw [costaPhysicalHolePlaneIsometry_projection]
    rw [hqz]
    exact (costaArticleFullTorusAction_regular e q.val).2 q.property
  have qlift :
      (⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hz⟩ : costaRegularTorusOpen) = q := by
    apply Subtype.ext
    exact Quotient.out_eq (q : CostaParameterTorus)
  have qSlift :
      (⟨costaTorusProjection (S z), (mem_costaRegularTorusDomain (S z)).mpr hSz⟩ :
        costaRegularTorusOpen) = costaArticleSourceAction e q := by
    apply Subtype.ext
    change costaTorusProjection (S z) = _
    rw [costaPhysicalHolePlaneIsometry_projection]
    rw [hqz, costaArticleFullTorusAction_restrict]
  have hSunit : (S (1 : ℂ)).re * (S 1).re + (S 1).im * (S 1).im = 1 := by
    have hn : Complex.normSq (S (1 : ℂ)) = (1 : ℝ) := by
      rw [Complex.normSq_eq_norm_sq, S.norm_map]
      norm_num
    simpa only [Complex.normSq_apply] using hn
  have hmetric :
      ‖costaEuclideanDifferential (S z) (S 1)‖ ^ 2 =
        ‖costaEuclideanDifferential (S z) 1‖ ^ 2 := by
    rw [costaEuclideanDifferential_norm_sq, costaEuclideanDifferential_norm_sq]
    have hA := costaRealDifferential_metric hSz (S 1) (S 1)
    rw [hSunit] at hA
    simpa only [mul_one] using hA
  have hder := costaEuclideanCover_plane_action_fderiv e hz
  have hder1 := congrArg (fun L : ℂ →L[ℝ] CostaAmbient => L 1) hder
  change fderiv ℝ costaEuclideanCover (S z) (S 1) =
    e.val (fderiv ℝ costaEuclideanCover z 1) at hder1
  have hnormDer := congrArg (fun v : CostaAmbient => ‖v‖) hder1
  rw [e.val.norm_map] at hnormDer
  have hmetric' :
      ‖fderiv ℝ costaEuclideanCover (S z) (S 1)‖ ^ 2 =
        ‖fderiv ℝ costaEuclideanCover (S z) 1‖ ^ 2 := by
    simpa only [fderiv_costaEuclideanCover hSz] using hmetric
  have hnorm : ‖fderiv ℝ costaEuclideanCover (S z) 1‖ =
      ‖fderiv ℝ costaEuclideanCover z 1‖ := by
    nlinarith [hmetric', hnormDer, norm_nonneg (fderiv ℝ costaEuclideanCover (S z) 1),
      norm_nonneg (fderiv ℝ costaEuclideanCover z 1)]
  have hnorm' : ‖costaEuclideanDifferential (S z) 1‖ =
      ‖costaEuclideanDifferential z 1‖ := by
    simpa only [fderiv_costaEuclideanCover hSz, fderiv_costaEuclideanCover hz] using hnorm
  rw [← qSlift, ← qlift,
    costaConformalMetricFactor_lift_norm_sq z hz,
    costaConformalMetricFactor_lift_norm_sq (S z) hSz]
  exact congrArg (fun r : ℝ => r ^ 2) hnorm'

lemma costaPhysicalBoundaryToRegular_action
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hερ : ε < costaBoundaryAtlasRadius hHM) (e : costaArticleSymmetryGroup)
    (q : CostaPhysicalHoleBoundary ε) :
    costaPhysicalBoundaryToRegular hHM ε hερ (costaPhysicalBoundaryAction ε e q) =
      costaArticleSourceAction e (costaPhysicalBoundaryToRegular hHM ε hερ q) := by
  apply Subtype.ext
  change costaArticleFullTorusAction e q.val =
    (costaArticleSourceAction e (costaPhysicalBoundaryToRegular hHM ε hερ q)).val
  exact costaArticleFullTorusAction_restrict e (costaPhysicalBoundaryToRegular hHM ε hερ q)

lemma costaBoundaryConormalScale_action
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hερ : ε < costaBoundaryAtlasRadius hHM) (e : costaArticleSymmetryGroup)
    (q : CostaPhysicalHoleBoundary ε) :
    costaBoundaryConormalScale hHM ε hερ (costaPhysicalBoundaryAction ε e q) =
      costaBoundaryConormalScale hHM ε hερ q := by
  unfold costaBoundaryConormalScale
  rw [costaPhysicalBoundaryToRegular_action hHM ε hερ e q,
    costaConformalMetricFactor_sourceAction]

lemma costaWeightedSourceBoundaryMNormalReading_pullback_apply
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleBoundary ε) :
    costaWeightedSourceBoundaryMNormalReading hHM ε hε hεatlas α
        (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u) q =
      costaWeightedSourceBoundaryMNormalReading hHM ε hε hεatlas α u
        (costaPhysicalBoundaryAction ε e q) := by
  unfold costaWeightedSourceBoundaryMNormalReading
  rw [← costaBoundaryConormalScale_action hHM ε hεatlas e q,
    costaWeightedSourceBoundaryFlatNormalReading_pullback_apply]

lemma costaWeightedSourceBoundaryRobinReading_pullback_apply
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleBoundary ε) :
    costaWeightedSourceBoundaryRobinReading hHM ε hε hεatlas α
        (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u) q =
      costaWeightedSourceBoundaryRobinReading hHM ε hε hεatlas α u
        (costaPhysicalBoundaryAction ε e q) := by
  unfold costaWeightedSourceBoundaryRobinReading
  rw [costaWeightedSourceBoundaryMNormalReading_pullback_apply,
    costaWeightedSourceBoundaryValue_pullback_apply]


universe u

end SteklovLean.Costa
