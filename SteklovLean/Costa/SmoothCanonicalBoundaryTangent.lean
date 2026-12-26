module

public import SteklovLean.Costa.CanonicalBoundaryTangent

@[expose] public section

/-! Smoothness of canonical normal and tangent readings on the actual boundary. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace SteklovLean.Costa
open Filter Set Manifold Bundle
open scoped Topology ContDiff Manifold Bundle

lemma costaBoundaryFlatLevelCovector_eq_lift_derivative
    (ε : ℝ) (hε : 0 < ε) (q : CostaPhysicalHoleBoundary ε)
    (z : ℂ) (hz : costaTorusProjection z = q.val) :
    costaBoundaryFlatLevelCovector ε q =
      fderiv ℝ (costaInvariantTorusSaddleScale ∘ costaTorusProjection) z := by
  have hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) costaInvariantTorusSaddleScale
      (costaTorusProjection z) := hz.symm ▸
    (costaPhysicalBoundary_level_contMDiffAt ε hε q).mdifferentiableAt (by simp)
  have hp := (contMDiff_costaTorusProjection z).mdifferentiableAt (by simp)
  apply ContinuousLinearMap.ext
  intro v
  have he := mvfderiv_comp_apply (g := costaInvariantTorusSaddleScale) z hf hp v
  unfold mvfderiv at he
  rw [mfderiv_eq_fderiv, mfderiv_costaTorusProjection_id] at he
  rw [hz] at he
  exact he.symm

lemma contMDiff_costaBoundaryFlatLevelCovector
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ →L[ℝ] ℝ) ∞ (costaBoundaryFlatLevelCovector ε) := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
  change ∀ q, _
  intro q
  obtain ⟨U, hU, hq, L, hL, hproj, _, _⟩ :=
    costaPhysicalBoundary_exists_smooth_isometric_lift hHM ε hε hερ q
  have hF : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ costaInvariantTorusSaddleScale
      (costaTorusProjection (L q)) := (hproj q hq).symm ▸
    costaPhysicalBoundary_level_contMDiffAt ε hε q
  have hcover : ContDiffAt ℝ ∞ (costaInvariantTorusSaddleScale ∘ costaTorusProjection) (L q) :=
    (hF.comp (L q) (contMDiff_costaTorusProjection (L q))).contDiffAt
  have hd := hcover.fderiv_right (show (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞) by simp)
  have hcomp := hd.contMDiffAt.comp q (hL.contMDiffAt (hU.mem_nhds hq))
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hq] with p hp
  exact costaBoundaryFlatLevelCovector_eq_lift_derivative ε hε p (L p) (hproj p hp)

lemma contMDiff_costaBoundaryCanonicalFlatTangent
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
      (fun q => complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε q)) := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  change ∀ q, _
  intro q
  exact (complexCovectorUnitTangent_contDiffAt _
    (costaBoundaryFlatLevelCovector_ne_zero hHM ε hε hερ q)).contMDiffAt.comp q
      (contMDiff_costaBoundaryFlatLevelCovector hHM ε hε hεatlas q)

section Coordinates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ M] [IsManifold 𝓘(ℝ, ℝ) ∞ M]

lemma curveComplexDifferential_apply_trivialization
    (L : M → ℂ) (p₀ p : M) (v : TangentSpace 𝓘(ℝ, ℝ) p)
    (hp : p ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀).baseSet) :
    curveComplexDifferentialInCoordinates L p₀ p
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀) ⟨p, v⟩).2 = mvfderiv 𝓘(ℝ, ℝ) L p v := by
  change (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) (L p₀)).continuousLinearMapAt ℝ (L p)
    ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) L p)
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀).symmL ℝ p
        ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀) ⟨p, v⟩).2)) = _
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hp v,
    Bundle.Trivialization.symmL_continuousLinearMapAt _ hp v]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (by exact mem_univ _) _]
  rw [trivializationAt_model_space_apply]
  rfl

end Coordinates
lemma complex_line_coefficient (A : ℝ →L[ℝ] ℂ) (u : ℂ) (x : ℝ)
    (hu : ‖u‖ = 1) (hx : A x = u) :
    A 1 ≠ 0 ∧ x = inner ℝ (A 1) u / inner ℝ (A 1) (A 1) := by
  have hw : A x = x • A 1 := by
    simpa only [smul_eq_mul, mul_one] using A.map_smul x (1 : ℝ)
  have hA : A 1 ≠ 0 := by
    intro h
    have hz : u = 0 := hx.symm.trans (hw.trans (by rw [h, smul_zero]))
    rw [hz, norm_zero] at hu
    norm_num at hu
  refine ⟨hA, (eq_div_iff (real_inner_self_pos.mpr hA).ne').mpr ?_⟩
  rw [← hx, hw, real_inner_smul_right]

set_option maxHeartbeats 1600000 in
lemma contMDiff_costaBoundaryCanonicalTangent
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun p => TotalSpace.mk' ℝ p (costaBoundaryCanonicalTangent hHM ε hε hερ p)) := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  change ∀ q, _
  intro q
  rw [Bundle.contMDiffAt_section]
  obtain ⟨U, hU, hq, L, hL, hproj, _, _⟩ :=
    costaPhysicalBoundary_exists_smooth_isometric_lift hHM ε hε hεatlas q
  let e := trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) q
  let A := curveComplexDifferentialInCoordinates L q
  let V := fun p : CostaPhysicalHoleBoundary ε =>
    complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε p)
  let w := fun p : CostaPhysicalHoleBoundary ε =>
    (e ⟨p, costaBoundaryCanonicalTangent hHM ε hε hερ p⟩).2
  have hread : ∀ p ∈ U, p ∈ e.baseSet → A p 1 ≠ 0 ∧
      w p = inner ℝ (A p 1) (V p) / inner ℝ (A p 1) (A p 1) := by
    intro p hp he
    have hLAt := hL.contMDiffAt (hU.mem_nhds hp)
    have hprojAt : ∀ᶠ r in 𝓝 p, costaTorusProjection (L r) = r.val := by
      filter_upwards [hU.mem_nhds hp] with r hr
      exact hproj r hr
    have hEq := costaBoundaryFlatDifferential_eq_lift hHM ε hε hεatlas p L hLAt hprojAt
    have him : mvfderiv 𝓘(ℝ, ℝ) L p (costaBoundaryCanonicalTangent hHM ε hε hερ p) = V p := by
      rw [← hEq]
      exact costaBoundaryCanonicalTangent_flat_image hHM ε hε hερ p
    have hcoord : A p (w p) = V p :=
      (curveComplexDifferential_apply_trivialization L q p
        (costaBoundaryCanonicalTangent hHM ε hε hερ p) he).trans him
    exact complex_line_coefficient (A p) (V p) (w p)
      (complexCovectorUnitTangent_norm _ (costaBoundaryFlatLevelCovector_ne_zero hHM ε hε hερ p)) hcoord
  have hqt : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  have hA : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℂ) ∞ A q :=
    (hL.contMDiffAt (hU.mem_nhds hq)).mfderiv_const (by simp)
  have ha : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun p => A p 1) q :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.contDiffAt.contMDiffAt.comp q hA
  have hV : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ V q :=
    contMDiff_costaBoundaryCanonicalFlatTangent hHM ε hε hερ q
  have hi : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ →L[ℝ] ℝ) ∞
      (fun p => (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (A p 1)) q :=
    (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).contDiff.contDiffAt.contMDiffAt.comp q ha
  have hn := hi.clm_apply hV
  have hd := hi.clm_apply ha
  have hden : inner ℝ (A q 1) (A q 1) ≠ 0 :=
    (real_inner_self_pos.mpr (hread q hq hqt).1).ne'
  have hquot := hn.div₀ hd hden
  apply hquot.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hq, e.open_baseSet.mem_nhds hqt] with p hp he
  exact (hread p hp he).2


end SteklovLean.Costa
