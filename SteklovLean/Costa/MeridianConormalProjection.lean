module

public import Mathlib.Analysis.Normed.Module.Normalize
public import SteklovLean.Costa.BoundaryRegularDifferential
public import SteklovLean.Costa.ChallengeClosedRegularity
public import SteklovLean.Costa.ConformalMetricDerivatives
public import SteklovLean.Costa.NormalAngleRange

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold
open scoped Manifold ContDiff RealInnerProductSpace
set_option maxHeartbeats 1400000

/-- The actual level covector paired with a flat vector measures radial
motion of the immersion. -/
theorem costaBoundary_radial_pairing (H : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hat : ε < costaBoundaryAtlasRadius H)
    (q : CostaPhysicalHoleBoundary ε) (v : ℂ) :
    inner ℝ (costaChallengePosition q.val) (costaEuclideanDifferential (Quotient.out q.val) v) =
      ε * costaBoundaryFlatLevelCovector ε q v := by
  let z := Quotient.out q.val
  have hz : costaTorusProjection z = q.val := Quotient.out_eq q.val
  have hr : z ∈ costaRegularParameters := costa_chart_center_regular
    (costaPhysicalBoundaryToRegular H ε hat q)
  have hx : costaChallengePosition q.val = costaEuclideanCover z := by
    rw [← hz]
    exact costaChallenge_position_lift hr
  let F := fun w => ‖costaEuclideanCover w‖
  have hg := costaBoundary_scale_lift_position_germ H ε hat q z hz
  have he : F z = ε := by
    rw [show F z = _ from hg.eq_of_nhds.symm,Function.comp_apply,hz,costaPhysicalBoundary_scale_eq]
  have hd : DifferentiableAt ℝ F z :=
    (hasFDerivAt_costaEuclideanCover hr).differentiableAt.norm ℝ
      (norm_pos_iff.mp (show 0 < F z by rw [he]; exact hε))
  have hd₂ := (hasFDerivAt_costaEuclideanCover hr).norm_sq
  have hm := hd.hasFDerivAt.mul hd.hasFDerivAt
  have heq : (fun w => ‖costaEuclideanCover w‖ ^ 2) = fun w => F w * F w :=
    funext fun _ => sq _
  rw [heq] at hd₂
  have hh := DFunLike.congr_fun (hd₂.unique hm) v
  rw [hx,costaBoundaryFlatLevelCovector_eq_lift_derivative ε hε q z hz,hg.fderiv_eq]
  change inner ℝ _ (costaEuclideanDifferential z v) = ε * fderiv ℝ F z v
  simp [he,smul_eq_mul,two_smul] at hh
  linarith

theorem costaBoundary_conormal_projection (H : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hn : ε < costaBoundaryNormalRadius H)
    (q : CostaPhysicalHoleBoundary ε) :
    let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
    let X := costaChallengePosition q.val
    let n := costaTorusGaussNormal q.val
    let Y := X - inner ℝ n X • n
    let N : ℂ := costaBoundaryMUnitConormal H ε hat q
    costaEuclideanDifferential (Quotient.out q.val) N = -NormedSpace.normalize Y := by
  intro hat X n Y N
  let z := Quotient.out q.val
  let p := costaPhysicalBoundaryToRegular H ε hat q
  let A := costaEuclideanDifferential z
  let m := costaConformalMetricFactor p
  let B := costaBoundaryFlatLevelCovector ε q
  let R := complexCovectorRotated B
  have hR : 0 < ‖R‖ := norm_pos_iff.mpr
    (complexCovectorRotated_ne_zero B (costaBoundaryFlatLevelCovector_ne_zero H ε hε hn q))
  have hm : 0 < m := costaConformalMetricFactor_pos p
  have hr : z ∈ costaRegularParameters := costa_chart_center_regular p
  have hA (v w : ℂ) : inner ℝ (A v) (A w) = m * inner ℝ v w := by
    have h := costaEuclideanCover_conformal_metric hr v w
    rw [fderiv_costaEuclideanCover hr] at h
    exact h
  have ho (v : ℂ) : inner ℝ n (A v) = 0 := by
    unfold n
    rw [costaTorusGaussNormal_eq_out]
    exact costaGaussNormal_orthogonal hr v
  have hu : ‖n‖ = 1 := costaTorusGaussNormal_norm _
  obtain ⟨u,hu'⟩ := (surface_mem_differential_range_iff (by simp) A
    (costaEuclideanDifferential_injective hr) n Y hu ho).mpr (by
      unfold Y
      rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
      ring)
  change A u = Y at hu'
  have hY (v : ℂ) : inner ℝ Y (A v) = ε * B v := by
    unfold Y
    rw [inner_sub_left,real_inner_smul_left,ho,mul_zero,sub_zero]
    exact costaBoundary_radial_pairing H ε hε hat q v
  have hN (v : ℂ) : inner ℝ N v = m.sqrt⁻¹ * (‖R‖⁻¹ * -B v) := by
    change inner ℝ (m.sqrt⁻¹ • (Complex.I * (‖R‖⁻¹ • R))) v = _
    rw [mul_smul_comm,real_inner_smul_left,real_inner_smul_left]
    rw [show inner ℝ (Complex.I * R) v = -B v from complexCovector_rotated_inner B v]
  have hNu : ‖N‖ = m.sqrt⁻¹ := by
    change ‖m.sqrt⁻¹ • costaBoundaryFlatOutwardNormal ε q‖ = _
    rw [norm_smul,costaBoundaryFlatOutwardNormal_norm H ε hε hn,Real.norm_eq_abs,
      abs_of_pos (by positivity),mul_one]
  have hunit : ‖A N‖ = 1 := by
    have hh := hA N N
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hNu,inv_pow,
      Real.sq_sqrt hm.le,mul_inv_cancel₀ hm.ne'] at hh
    nlinarith [norm_nonneg (A N)]
  let k := m * m.sqrt⁻¹ * ‖R‖⁻¹ / ε
  have hk : 0 < k := by unfold k; positivity
  have hpair (v : ℂ) : inner ℝ (A N + k • Y) (A v) = 0 := by
    rw [inner_add_left,real_inner_smul_left,hA,hN,hY]
    unfold k
    field_simp
    ring
  have he : A N + k • Y = 0 := by
    have hh := hpair (N + k • u)
    rw [map_add,map_smul,hu',real_inner_self_eq_norm_sq] at hh
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
  have hn' : k • Y = -(A N) := eq_neg_of_add_eq_zero_right he
  have hh := NormedSpace.normalize_smul_of_pos hk Y
  rw [hn',NormedSpace.normalize_neg,NormedSpace.normalize_eq_self_of_norm_eq_one hunit] at hh
  exact neg_eq_iff_eq_neg.mp hh

theorem costaMeridian_exterior_position_readout (H : HoffmanMeeks1985CostaEmbeddedness)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (s : ℝ) (hs : 0 < s) (hr : s < costaExteriorAtlasRadius H) :
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    ∀ (p : costaRegularExteriorSet s) (v : Plane),
      let X := fun q : costaRegularExteriorSet s => D.position q.val
      let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
        (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) p v
      costaEuclideanDifferential (Quotient.out p.val) V = mvfderiv SurfaceModel X p v := by
  let := costaExteriorChartedSpace H s hs hr
  let := costaExteriorChartedSpace_isManifold H s hs hr
  intro p v X V
  let j := fun q : costaRegularExteriorSet s => (⟨q.val,q.property.1⟩ : costaRegularTorusOpen)
  have hj : ContMDiff SurfaceModel 𝓘(ℝ, ℂ) ∞ j :=
    (ContMDiff.subtypeVal_comp_iff costaRegularTorusOpen _).mp
      (costaChallenge_exterior_inclusion_smooth H s hr hs)
  have he : X = costaEuclideanTorusMap ∘ j := by unfold X; rw [ha.1]; rfl
  have hi := (hj p).mdifferentiableAt (by simp)
  have hsub : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (Subtype.val : costaRegularTorusOpen → CostaParameterTorus) := contMDiff_subtype_val
  have hd := mfderiv_comp (g := (Subtype.val : costaRegularTorusOpen → CostaParameterTorus)) p
    ((hsub _).mdifferentiableAt (by simp)) hi
  have hv : V = (show ℂ from mfderiv SurfaceModel 𝓘(ℝ, ℂ) j p v) :=
    (congrArg (fun L => (show ℂ from L v)) hd).trans (costaRegularSubtype_mfderiv_readout _ _)
  rw [he,hv]
  have hc := mfderiv_comp_apply (g := costaEuclideanTorusMap) p
    ((contMDiff_costaEuclideanTorusMap (j p)).mdifferentiableAt (by simp)) hi v
  exact (DFunLike.congr_fun (ambientDifferential_costaTorus (j p)) _).symm.trans hc.symm


end SteklovLean.Costa
