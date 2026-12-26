module

public import SteklovLean.Costa.BoundaryLevelNormal
public import SteklovLean.Costa.FlatBoundaryCurveLength

@[expose] public section

/-! Canonical normalized tangent directions from the actual level covector. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Set Manifold Bundle
open scoped Topology ContDiff Manifold Bundle

lemma complexCovector_apply_re_im (B : ℂ →L[ℝ] ℝ) (z : ℂ) :
    B z = z.re * B 1 + z.im * B Complex.I := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm
  calc
    B z = B (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg B hz
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]

def complexCovectorRotated (B : ℂ →L[ℝ] ℝ) : ℂ :=
  -(B Complex.I : ℂ) + (B 1 : ℂ) * Complex.I

lemma complexCovectorRotated_mem_kernel (B : ℂ →L[ℝ] ℝ) :
    B (complexCovectorRotated B) = 0 := by
  rw [complexCovector_apply_re_im]
  simp only [complexCovectorRotated, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, Complex.add_im, Complex.neg_im,
    Complex.mul_im, add_zero, zero_add, neg_zero]
  ring

lemma complexCovectorRotated_ne_zero (B : ℂ →L[ℝ] ℝ) (hB : B ≠ 0) :
    complexCovectorRotated B ≠ 0 := by
  intro h
  have ha : B 1 = 0 := by
    have hi := congrArg Complex.im h
    simpa [complexCovectorRotated] using hi
  have hb : B Complex.I = 0 := by
    have hr := congrArg Complex.re h
    simp [complexCovectorRotated] at hr
    linarith
  apply hB
  apply ContinuousLinearMap.ext
  intro z
  rw [complexCovector_apply_re_im, ha, hb]
  simp

def complexCovectorUnitTangent (B : ℂ →L[ℝ] ℝ) : ℂ :=
  ‖complexCovectorRotated B‖⁻¹ • complexCovectorRotated B

lemma complexCovectorUnitTangent_mem_kernel (B : ℂ →L[ℝ] ℝ) :
    B (complexCovectorUnitTangent B) = 0 := by
  rw [complexCovectorUnitTangent, map_smul, complexCovectorRotated_mem_kernel, smul_zero]

lemma complexCovectorUnitTangent_norm (B : ℂ →L[ℝ] ℝ) (hB : B ≠ 0) :
    ‖complexCovectorUnitTangent B‖ = 1 := by
  rw [complexCovectorUnitTangent, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (complexCovectorRotated_ne_zero B hB))]

lemma complexCovectorRotated_contDiff :
    ContDiff ℝ ∞ complexCovectorRotated := by
  have h₁ : ContDiff ℝ ∞ (fun B : ℂ →L[ℝ] ℝ => (B 1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff
  have hI : ContDiff ℝ ∞ (fun B : ℂ →L[ℝ] ℝ => (B Complex.I : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff
  exact hI.neg.add (h₁.mul contDiff_const)

lemma complexCovectorUnitTangent_contDiffAt (B : ℂ →L[ℝ] ℝ) (hB : B ≠ 0) :
    ContDiffAt ℝ ∞ complexCovectorUnitTangent B := by
  have hT := complexCovectorRotated_contDiff.contDiffAt (x := B)
  have hne := complexCovectorRotated_ne_zero B hB
  exact ((hT.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hT

def costaBoundaryFlatLevelCovector (ε : ℝ) (q : CostaPhysicalHoleBoundary ε) : ℂ →L[ℝ] ℝ :=
  (costaBoundaryLevelCovector ε q).comp
    (SteklovLean.ImmersionPullbackMetric.tangentModelEquiv (I := 𝓘(ℝ, ℂ)) q.val).symm.toContinuousLinearMap

lemma costaBoundaryFlatLevelCovector_ne_zero
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) (q : CostaPhysicalHoleBoundary ε) :
    costaBoundaryFlatLevelCovector ε q ≠ 0 := by
  intro h
  apply costaBoundaryLevelCovector_ne_zero hHM ε hε hερ q
  apply ContinuousLinearMap.ext
  intro v
  let T := SteklovLean.ImmersionPullbackMetric.tangentModelEquiv (I := 𝓘(ℝ, ℂ)) q.val
  calc
    costaBoundaryLevelCovector ε q v = costaBoundaryFlatLevelCovector ε q (T v) := by
      change _ = costaBoundaryLevelCovector ε q (T.symm (T v))
      rw [T.symm_apply_apply]
    _ = 0 := by rw [h]; rfl

def costaBoundaryAmbientUnitTangent (ε : ℝ) (q : CostaPhysicalHoleBoundary ε) :
    TangentSpace 𝓘(ℝ, ℂ) q.val :=
  (SteklovLean.ImmersionPullbackMetric.tangentModelEquiv (I := 𝓘(ℝ, ℂ)) q.val).symm
    (complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε q))

lemma costaBoundaryAmbientUnitTangent_mem_kernel (ε : ℝ) (q : CostaPhysicalHoleBoundary ε) :
    costaBoundaryLevelCovector ε q (costaBoundaryAmbientUnitTangent ε q) = 0 :=
  complexCovectorUnitTangent_mem_kernel (costaBoundaryFlatLevelCovector ε q)

lemma costaBoundary_exists_unique_canonical_tangent
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    ∀ q : CostaPhysicalHoleBoundary ε, ∃! v : TangentSpace 𝓘(ℝ, ℝ) q,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
        (Subtype.val : CostaPhysicalHoleBoundary ε → CostaParameterTorus) q v =
          costaBoundaryAmbientUnitTangent ε q := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  change ∀ q, _
  intro q
  have hmem : costaBoundaryAmbientUnitTangent ε q ∈
      LinearMap.ker (costaBoundaryLevelCovector ε q).toLinearMap :=
    costaBoundaryAmbientUnitTangent_mem_kernel ε q
  have he := costaBoundary_tangent_range_eq_level_kernel hHM ε hε hερ q
  have hrange : costaBoundaryAmbientUnitTangent ε q ∈
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
        (Subtype.val : CostaPhysicalHoleBoundary ε → CostaParameterTorus) q).toLinearMap := he.symm ▸ hmem
  obtain ⟨v, hv⟩ := hrange
  refine ⟨v, hv, fun w hw => ?_⟩
  exact (costaPhysicalBoundary_inclusion_mfderiv_injective hHM ε hε hεatlas q) (hw.trans hv.symm)

def costaBoundaryCanonicalTangent
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    (q : CostaPhysicalHoleBoundary ε) → TangentSpace 𝓘(ℝ, ℝ) q := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
    (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
  change (q : CostaPhysicalHoleBoundary ε) → TangentSpace 𝓘(ℝ, ℝ) q
  intro q
  exact Classical.choose (costaBoundary_exists_unique_canonical_tangent hHM ε hε hερ q)

lemma costaBoundaryCanonicalTangent_image
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    ∀ q : CostaPhysicalHoleBoundary ε,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
        (Subtype.val : CostaPhysicalHoleBoundary ε → CostaParameterTorus) q
        (costaBoundaryCanonicalTangent hHM ε hε hερ q) = costaBoundaryAmbientUnitTangent ε q := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
    (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
  change ∀ q, _
  intro q
  exact (Classical.choose_spec (costaBoundary_exists_unique_canonical_tangent hHM ε hε hερ q)).1

lemma costaBoundaryCanonicalTangent_flat_image
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    ∀ q : CostaPhysicalHoleBoundary ε,
      costaBoundaryFlatDifferential hHM ε hε (hερ.trans_le (costaBoundaryNormalRadius_le hHM)) q
        (costaBoundaryCanonicalTangent hHM ε hε hερ q) =
          complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε q) := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
    (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
  change ∀ q, _
  intro q
  let T := SteklovLean.ImmersionPullbackMetric.tangentModelEquiv (I := 𝓘(ℝ, ℂ)) q.val
  change T (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
    (Subtype.val : CostaPhysicalHoleBoundary ε → CostaParameterTorus) q
      (costaBoundaryCanonicalTangent hHM ε hε hερ q)) = _
  rw [costaBoundaryCanonicalTangent_image hHM ε hε hερ q]
  exact T.apply_symm_apply _

lemma costaBoundaryCanonicalTangent_norm
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let := costaBoundaryFlatRiemannianBundle hHM ε hε (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    ∀ q : CostaPhysicalHoleBoundary ε, ‖costaBoundaryCanonicalTangent hHM ε hε hερ q‖ = 1 := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ q, _
  intro q
  have he := norm_costaBoundaryFlatDifferential hHM ε hε hεatlas q
    (costaBoundaryCanonicalTangent hHM ε hε hερ q)
  have him := costaBoundaryCanonicalTangent_flat_image hHM ε hε hερ q
  exact he.symm.trans ((congrArg norm him).trans
    (complexCovectorUnitTangent_norm _ (costaBoundaryFlatLevelCovector_ne_zero hHM ε hε hερ q)))

end SteklovLean.Costa
