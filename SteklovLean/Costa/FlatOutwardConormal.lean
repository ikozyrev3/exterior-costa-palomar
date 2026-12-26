module

public import SteklovLean.Costa.SmoothCanonicalBoundaryTangent

@[expose] public section

/-! The negative flat gradient direction of the actual boundary level. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Set Manifold Bundle
open scoped Topology ContDiff Manifold Bundle

def complexCovectorUnitOutward (B : ℂ →L[ℝ] ℝ) : ℂ :=
  Complex.I * complexCovectorUnitTangent B

lemma complexCovector_rotated_inner (B : ℂ →L[ℝ] ℝ) (z : ℂ) :
    inner ℝ (Complex.I * complexCovectorRotated B) z = -B z := by
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply, complexCovector_apply_re_im]
  simp [complexCovectorRotated, Complex.mul_re, Complex.mul_im]

lemma complexCovector_rotated_normal_evaluation (B : ℂ →L[ℝ] ℝ) :
    B (Complex.I * complexCovectorRotated B) = -‖complexCovectorRotated B‖ ^ 2 := by
  rw [complexCovector_apply_re_im, Complex.sq_norm, Complex.normSq_apply]
  simp [complexCovectorRotated, Complex.mul_re, Complex.mul_im]

lemma complexCovectorUnitOutward_norm (B : ℂ →L[ℝ] ℝ) (hB : B ≠ 0) :
    ‖complexCovectorUnitOutward B‖ = 1 := by
  rw [complexCovectorUnitOutward, norm_mul, Complex.norm_I, complexCovectorUnitTangent_norm B hB, one_mul]

lemma complexCovectorUnitOutward_evaluation (B : ℂ →L[ℝ] ℝ) (hB : B ≠ 0) :
    B (complexCovectorUnitOutward B) = -‖complexCovectorRotated B‖ := by
  rw [complexCovectorUnitOutward, complexCovectorUnitTangent, mul_smul_comm,
    map_smul, smul_eq_mul, complexCovector_rotated_normal_evaluation]
  have hn := norm_ne_zero_iff.mpr (complexCovectorRotated_ne_zero B hB)
  field_simp [hn]

lemma complexCovectorUnitOutward_orthogonal (B : ℂ →L[ℝ] ℝ) (z : ℂ) (hz : B z = 0) :
    inner ℝ (complexCovectorUnitOutward B) z = 0 := by
  rw [complexCovectorUnitOutward, complexCovectorUnitTangent, mul_smul_comm,
    real_inner_smul_left, complexCovector_rotated_inner, hz, neg_zero, mul_zero]

lemma complexCovectorUnitOutward_contDiffAt (B : ℂ →L[ℝ] ℝ) (hB : B ≠ 0) :
    ContDiffAt ℝ ∞ complexCovectorUnitOutward B :=
  contDiffAt_const.mul (complexCovectorUnitTangent_contDiffAt B hB)

def costaBoundaryFlatOutwardNormal (ε : ℝ) (q : CostaPhysicalHoleBoundary ε) : ℂ :=
  complexCovectorUnitOutward (costaBoundaryFlatLevelCovector ε q)

lemma costaBoundaryFlatOutwardNormal_norm
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) (q : CostaPhysicalHoleBoundary ε) :
    ‖costaBoundaryFlatOutwardNormal ε q‖ = 1 :=
  complexCovectorUnitOutward_norm _ (costaBoundaryFlatLevelCovector_ne_zero hHM ε hε hερ q)

lemma costaBoundaryFlatOutwardNormal_level_negative
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) (q : CostaPhysicalHoleBoundary ε) :
    costaBoundaryFlatLevelCovector ε q (costaBoundaryFlatOutwardNormal ε q) < 0 := by
  have hB := costaBoundaryFlatLevelCovector_ne_zero hHM ε hε hερ q
  rw [costaBoundaryFlatOutwardNormal, complexCovectorUnitOutward_evaluation _ hB]
  exact neg_neg_of_pos (norm_pos_iff.mpr (complexCovectorRotated_ne_zero _ hB))

lemma contMDiff_costaBoundaryFlatOutwardNormal
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (costaBoundaryFlatOutwardNormal ε) := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (costaBoundaryFlatOutwardNormal ε)
  intro q
  exact ((complexCovectorUnitOutward_contDiffAt _
    (costaBoundaryFlatLevelCovector_ne_zero hHM ε hε hερ q)).contMDiffAt).comp q
      ((contMDiff_costaBoundaryFlatLevelCovector hHM ε hε hεatlas) q)


lemma hasDerivAt_neg_eventually_lt_right
    {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) (hd : d < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo 0 δ, f t < f 0 := by
  have hneg : ∀ᶠ t in 𝓝[≠] (0 : ℝ), slope f 0 t < 0 :=
    hf.tendsto_slope.eventually (isOpen_Iio.mem_nhds hd)
  rw [eventually_nhdsWithin_iff] at hneg
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hneg
  refine ⟨δ, hδ, ?_⟩
  intro t ht
  have hmem : t ∈ Metric.ball 0 δ := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1] using ht.2
  have hs := hball hmem (show t ∈ ({0} : Set ℝ)ᶜ from ne_of_gt ht.1)
  have hdiv : (f t - f 0) / t < 0 := by
    simpa only [slope_def_field, sub_zero] using hs
  have hsub := (div_lt_iff₀ ht.1).mp hdiv
  linarith


end SteklovLean.Costa
