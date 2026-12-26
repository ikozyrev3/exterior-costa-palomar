module

public import SteklovLean.Costa.BoundaryInclusion

@[expose] public section

/-! Canonical level covectors on the actual physical Costa boundary.
The covector acts on the AMBIENT torus tangent space, not the boundary tangent line. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Manifold Bundle
open scoped Topology ContDiff Manifold Bundle

lemma costaPhysicalBoundary_scale_eq (ε : ℝ) (q : CostaPhysicalHoleBoundary ε) :
    costaInvariantTorusSaddleScale q.val = ε :=
  (frontier_le_subset_eq continuous_const costaInvariantTorusSaddleScale_continuous q.property).symm

lemma costaPhysicalBoundary_ne_saddle (ε : ℝ) (hε : 0 < ε) (q : CostaPhysicalHoleBoundary ε) :
    q.val ≠ costaTorusProjection omega := by
  intro h
  have he := costaPhysicalBoundary_scale_eq ε q
  rw [h, costaInvariantTorusSaddleScale_saddle] at he
  linarith

lemma costaPhysicalBoundary_level_contMDiffAt (ε : ℝ) (hε : 0 < ε)
    (q : CostaPhysicalHoleBoundary ε) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ costaInvariantTorusSaddleScale q.val :=
  costaInvariantTorusSaddleScale_contMDiffAt q.val (costaPhysicalBoundary_ne_saddle ε hε q)

def costaBoundaryLevelCovector (ε : ℝ) (q : CostaPhysicalHoleBoundary ε) :
    TangentSpace 𝓘(ℝ, ℂ) q.val →L[ℝ] ℝ :=
  mvfderiv 𝓘(ℝ, ℂ) costaInvariantTorusSaddleScale q.val

lemma costaBoundary_scale_lift_position_germ
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hερ : ε < costaBoundaryAtlasRadius hHM) (q : CostaPhysicalHoleBoundary ε)
    (z : ℂ) (hz : costaTorusProjection z = q.val) :
    (costaInvariantTorusSaddleScale ∘ costaTorusProjection) =ᶠ[𝓝 z]
      (fun w => ‖costaEuclideanCover w‖) := by
  have hεA : ε < costaArticleScaleRadius hHM := hερ.trans_le
    ((costaBoundaryAtlasRadius_le hHM).trans (costaPhysicalHoleFrontierRadius_le hHM))
  have hlt : costaInvariantTorusSaddleScale q.val < 6 * costaArticleScaleRadius hHM := by
    rw [costaPhysicalBoundary_scale_eq ε q]
    linarith [costaArticleScaleRadius_pos hHM]
  have hsmall : ∀ᶠ p in 𝓝 q.val, costaInvariantTorusSaddleScale p < 6 * costaArticleScaleRadius hHM :=
    costaInvariantTorusSaddleScale_continuous.continuousAt.eventually (gt_mem_nhds hlt)
  have ht : Tendsto costaTorusProjection (𝓝 z) (𝓝 q.val) := by
    rw [← hz]
    exact isCoveringMap_costaTorusProjection.continuous.tendsto z
  filter_upwards [ht.eventually hsmall] with w hw
  have hs := costaArticleScaleRadius_weight hHM (costaTorusProjection w) hw.le
  have hreg : w ∈ costaRegularParameters := (mem_costaRegularTorusDomain w).mp hs.2.1
  exact hs.2.2.trans (costaTorusPositionNorm_coe hreg)

lemma costaBoundaryLevelCovector_annihilates_tangent
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    ∀ (q : CostaPhysicalHoleBoundary ε) (v : TangentSpace 𝓘(ℝ, ℝ) q),
      costaBoundaryLevelCovector ε q
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
          (Subtype.val : CostaPhysicalHoleBoundary ε → CostaParameterTorus) q v) = 0 := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
  change ∀ q v, _
  intro q v
  have hf := (costaPhysicalBoundary_level_contMDiffAt ε hε q).mdifferentiableAt (by simp)
  have hi := (contMDiff_costaPhysicalBoundary_inclusion hHM ε hε hερ q).mdifferentiableAt (by simp)
  have he := mvfderiv_comp_apply (g := costaInvariantTorusSaddleScale)
    (f := (Subtype.val : CostaPhysicalHoleBoundary ε → CostaParameterTorus)) q hf hi v
  have hc : costaInvariantTorusSaddleScale ∘
      (Subtype.val : CostaPhysicalHoleBoundary ε → CostaParameterTorus) = fun _ => ε :=
    funext (costaPhysicalBoundary_scale_eq ε)
  have hz : mvfderiv 𝓘(ℝ, ℝ) (costaInvariantTorusSaddleScale ∘
      (Subtype.val : CostaPhysicalHoleBoundary ε → CostaParameterTorus)) q v = 0 := by
    rw [hc]
    unfold mvfderiv
    rw [mfderiv_const]
    rfl
  exact he.symm.trans hz

lemma costaBoundaryLevelCovector_ne_zero_of_lift
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) (q : CostaPhysicalHoleBoundary ε)
    (z : ℂ) (hz : costaTorusProjection z = q.val)
    (hcrit : fderiv ℝ (fun w => ‖costaEuclideanCover w‖) z ≠ 0) :
    costaBoundaryLevelCovector ε q ≠ 0 := by
  intro hn
  have hf := (costaPhysicalBoundary_level_contMDiffAt ε hε q).mdifferentiableAt (by simp)
  have hf' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) costaInvariantTorusSaddleScale
      (costaTorusProjection z) := hz.symm ▸ hf
  have hp := (contMDiff_costaTorusProjection z).mdifferentiableAt (by simp)
  have he := mvfderiv_comp (g := costaInvariantTorusSaddleScale) z hf' hp
  have hnormal : mvfderiv 𝓘(ℝ, ℂ) costaInvariantTorusSaddleScale (costaTorusProjection z) = 0 := by
    rw [hz]
    exact hn
  have hzero : mvfderiv 𝓘(ℝ, ℂ) (costaInvariantTorusSaddleScale ∘ costaTorusProjection) z = 0 := by
    rw [he, hnormal, ContinuousLinearMap.zero_comp]
  unfold mvfderiv at hzero
  rw [mfderiv_eq_fderiv] at hzero
  exact hcrit ((costaBoundary_scale_lift_position_germ hHM ε hερ q z hz).fderiv_eq.symm.trans hzero)

lemma costa_exists_boundary_nonzero_level_covector_radius
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ costaBoundaryAtlasRadius hHM ∧
      ∀ ε : ℝ, 0 < ε → ε < ρ → ∀ q : CostaPhysicalHoleBoundary ε,
        costaBoundaryLevelCovector ε q ≠ 0 := by
  obtain ⟨r, hr, _, hb⟩ := costa_exists_physical_radial_regular_radius hHM
  let ρ := min (costaBoundaryAtlasRadius hHM) r
  refine ⟨ρ, lt_min (costaBoundaryAtlasRadius_pos hHM) hr, min_le_left _ _, ?_⟩
  intro ε hε hερ q
  have hεatlas : ε < costaBoundaryAtlasRadius hHM := hερ.trans_le (min_le_left _ _)
  have hs := costaPhysicalHoleDomain_frontier_subset_sphere hHM ε
    (hεatlas.trans_le ((costaBoundaryAtlasRadius_le hHM).trans
      (costaPhysicalHoleFrontierRadius_le hHM))) q.property
  let qreg : costaRegularTorusOpen := ⟨q.val, hs.1⟩
  have hnorm : ‖costaEuclideanTorusMap qreg‖ = ε := hs.2
  have hεr : ε ≤ 4 * r := by
    have : ρ ≤ r := min_le_right _ _
    linarith
  obtain ⟨z, hz, _, _, _, hcrit⟩ := hb qreg (hnorm ▸ hε) (hnorm ▸ hεr)
  exact costaBoundaryLevelCovector_ne_zero_of_lift hHM ε hε hεatlas q z hz hcrit

def costaBoundaryNormalRadius (hHM : HoffmanMeeks1985CostaEmbeddedness) : ℝ :=
  (costa_exists_boundary_nonzero_level_covector_radius hHM).choose

lemma costaBoundaryNormalRadius_pos (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    0 < costaBoundaryNormalRadius hHM :=
  (costa_exists_boundary_nonzero_level_covector_radius hHM).choose_spec.1

lemma costaBoundaryNormalRadius_le (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    costaBoundaryNormalRadius hHM ≤ costaBoundaryAtlasRadius hHM :=
  (costa_exists_boundary_nonzero_level_covector_radius hHM).choose_spec.2.1

lemma costaBoundaryLevelCovector_ne_zero
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) (q : CostaPhysicalHoleBoundary ε) :
    costaBoundaryLevelCovector ε q ≠ 0 :=
  (costa_exists_boundary_nonzero_level_covector_radius hHM).choose_spec.2.2 ε hε hερ q

lemma costaBoundary_tangent_range_eq_level_kernel
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    ∀ q : CostaPhysicalHoleBoundary ε,
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
        (Subtype.val : CostaPhysicalHoleBoundary ε → CostaParameterTorus) q).toLinearMap =
      LinearMap.ker (costaBoundaryLevelCovector ε q).toLinearMap := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  change ∀ q, _
  intro q
  let A := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
    (Subtype.val : CostaPhysicalHoleBoundary ε → CostaParameterTorus) q
  let B := (costaBoundaryLevelCovector ε q).toLinearMap
  have hle : LinearMap.range A.toLinearMap ≤ B.ker := by
    rintro w ⟨v, rfl⟩
    exact costaBoundaryLevelCovector_annihilates_tangent hHM ε hε hεatlas q v
  have hB : B ≠ 0 := by
    intro h
    apply costaBoundaryLevelCovector_ne_zero hHM ε hε hερ q
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) q.val →ₗ[ℝ] ℝ => L v) h
  have hS : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) q) = 1 := by
    change Module.finrank ℝ ℝ = 1
    exact Module.finrank_self ℝ
  have hT : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℂ) q.val) = 2 := by
    change Module.finrank ℝ ℂ = 2
    exact Complex.finrank_real_complex
  let : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℂ) q.val) :=
    FiniteDimensional.of_finrank_pos (by rw [hT]; norm_num)
  have hrange := LinearMap.finrank_range_of_inj (f := A.toLinearMap)
    (costaPhysicalBoundary_inclusion_mfderiv_injective hHM ε hε hεatlas q)
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hB
  rw [hS] at hrange
  rw [hT] at hker
  apply Submodule.eq_of_le_of_finrank_eq hle
  omega

end SteklovLean.Costa
