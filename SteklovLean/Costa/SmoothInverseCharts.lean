module

public import SteklovLean.Costa.EuclideanParametrization

@[expose] public section

/-! C² inverse charts for the actual normal augmentation, on explicit open domains. -/
noncomputable section
namespace SteklovLean.Costa
open Set Filter Manifold
open scoped Topology Manifold ContDiff

/-- Smooth local inverse charts from a smooth map with invertible derivative.
The regularity order is kept at `∞` throughout, including on both restricted
open charts. -/
lemma exists_smooth_inverse_chart {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {x : E} (B : E ≃L[ℝ] F)
    (U : Set E) (hU : IsOpen U) (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hd : HasFDerivAt f B.toContinuousLinearMap x) :
    ∃ e : OpenPartialHomeomorph E F, x ∈ e.source ∧ (e : E → F) = f ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hc : ContDiffAt ℝ ∞ f x :=
    (hf.contDiffWithinAt hx).contDiffAt (hU.mem_nhds hx)
  let e₀ := hc.toOpenPartialHomeomorph f hd (by norm_num)
  have hxe₀ : x ∈ e₀.source := hc.mem_toOpenPartialHomeomorph_source hd (by norm_num)
  have he₀ : (e₀ : E → F) = f := hc.toOpenPartialHomeomorph_coe hd (by norm_num)
  have hDf : ContinuousOn (fderiv ℝ f) U :=
    hf.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hDx : fderiv ℝ f x = B.toContinuousLinearMap := hd.fderiv
  have hEquivNhds :
      Set.range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) ∈
        𝓝 (fderiv ℝ f x) := by
    rw [hDx]
    exact ContinuousLinearEquiv.nhds B
  have hInvDerivNhds :
      {p | fderiv ℝ f p ∈ Set.range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F)} ∈ 𝓝 x :=
    (hDf.continuousAt (hU.mem_nhds hx)).preimage_mem_nhds hEquivNhds
  obtain ⟨V, hVsub, hVopen, hxV⟩ :=
    mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx) hInvDerivNhds)
  let e := e₀.restrOpen V hVopen
  have hxe : x ∈ e.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hxe₀, hxV⟩
  have he : (e : E → F) = f := by
    simpa [e] using he₀
  have hsourceU : e.source ⊆ U := by
    intro p hp
    rw [OpenPartialHomeomorph.restrOpen_source] at hp
    exact hVsub hp.2 |>.1
  have hsourceInv : ∀ p ∈ e.source,
      fderiv ℝ f p ∈ Set.range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) := by
    intro p hp
    rw [OpenPartialHomeomorph.restrOpen_source] at hp
    exact hVsub hp.2 |>.2
  refine ⟨e, hxe, he, ?_, ?_⟩
  · exact (hf.mono hsourceU).congr fun p _ => congrFun he p
  · have hinverseAt : ∀ y ∈ e.target, ContDiffAt ℝ ∞ (e.symm : F → E) y := by
      intro y hy
      let p := e.symm y
      have hp : p ∈ e.source := e.map_target hy
      have hpU : p ∈ U := hsourceU hp
      have hregular := hsourceInv p hp
      obtain ⟨D, hD⟩ := hregular
      have hfAt : ContDiffAt ℝ ∞ f p :=
        (hf.contDiffWithinAt hpU).contDiffAt (hU.mem_nhds hpU)
      have hderiv : HasFDerivAt f (D : E →L[ℝ] F) p := by
        have h := (hfAt.differentiableAt (by norm_num)).hasFDerivAt
        rw [← hD] at h
        exact h
      exact e.contDiffAt_symm hy hderiv hfAt
    rw [contDiffOn_infty]
    intro n y hy
    exact ((hinverseAt y hy).of_le (by norm_num)).contDiffWithinAt

lemma exists_c2_inverse_chart {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (B : E ≃L[ℝ] F)
    (hc : ContDiffAt ℝ 2 f x) (hd : HasFDerivAt f B.toContinuousLinearMap x) :
    ∃ e : OpenPartialHomeomorph E F, x ∈ e.source ∧ (e : E → F) = f ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target := by
  let e := hc.toOpenPartialHomeomorph f hd (by norm_num)
  have hx : x ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hd (by norm_num)
  have hi : ContDiffAt ℝ 2 (e.symm : F → E) (f x) := hc.to_localInverse hd (by norm_num)
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.mp (hc.eventually (by norm_num))
  obtain ⟨V, hV, hVo, hfxV⟩ := mem_nhds_iff.mp (hi.eventually (by norm_num))
  let e' := (e.restrOpen U hUo).trans (OpenPartialHomeomorph.ofSet V hVo)
  refine ⟨e', ?_, ?_, ?_, ?_⟩
  · change (x ∈ e.source ∧ x ∈ U) ∧ e x ∈ V
    exact ⟨⟨hx, hxU⟩, hfxV⟩
  · rfl
  · intro y hy
    have hyU : y ∈ U := hy.1.2
    exact (show ContDiffAt ℝ 2 f y from hU hyU).contDiffWithinAt
  · intro y hy
    have hyV : y ∈ V := hy.1
    exact (show ContDiffAt ℝ 2 (e.symm : F → E) y from hV hyV).contDiffWithinAt

lemma exists_costa_c2_normal_chart {z : ℂ} (hz : z ∈ costaRegularParameters) :
    ∃ B : (ℂ × ℝ) ≃L[ℝ] CostaAmbient,
      (∀ v : ℂ, B (v, 0) = costaEuclideanDifferential z v) ∧
      ∃ e : OpenPartialHomeomorph (ℂ × ℝ) CostaAmbient,
        (z, 0) ∈ e.source ∧ (e : (ℂ × ℝ) → CostaAmbient) = costaNormalAugmentation B ∧
        ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target := by
  obtain ⟨B, hB⟩ := exists_costa_tangent_extension hz
  obtain ⟨e, he, hf, hc, hi⟩ := exists_c2_inverse_chart B
    ((contDiffAt_costaNormalAugmentation hz B).of_le (by simp))
    (hasFDerivAt_costaNormalAugmentation hz B hB)
  exact ⟨B, hB, e, he, hf, hc, hi⟩

lemma exists_costa_smooth_normal_chart {z : ℂ} (hz : z ∈ costaRegularParameters) :
    ∃ B : (ℂ × ℝ) ≃L[ℝ] CostaAmbient,
      (∀ v : ℂ, B (v, 0) = costaEuclideanDifferential z v) ∧
      ∃ e : OpenPartialHomeomorph (ℂ × ℝ) CostaAmbient,
        (z, 0) ∈ e.source ∧ (e : (ℂ × ℝ) → CostaAmbient) = costaNormalAugmentation B ∧
        ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨B, hB⟩ := exists_costa_tangent_extension hz
  let U : Set (ℂ × ℝ) := Prod.fst ⁻¹' costaRegularParameters
  have hU : IsOpen U := isOpen_costaRegularParameters.preimage continuous_fst
  have hzU : (z, 0) ∈ U := by simpa [U] using hz
  have hnormal : ContDiffOn ℝ ∞ (costaNormalAugmentation B) U := by
    intro p hp
    exact (contDiffAt_costaNormalAugmentationAt hp B).contDiffWithinAt
  obtain ⟨e, he, hf, hc, hi⟩ := exists_smooth_inverse_chart B
    U hU hzU hnormal
    (hasFDerivAt_costaNormalAugmentation hz B hB)
  exact ⟨B, hB, e, he, hf, hc, hi⟩

lemma costa_normal_chart_surface_readout (B : (ℂ × ℝ) ≃L[ℝ] CostaAmbient)
    (e : OpenPartialHomeomorph (ℂ × ℝ) CostaAmbient)
    (he : (e : (ℂ × ℝ) → CostaAmbient) = costaNormalAugmentation B)
    {w : ℂ} (hw : (w, (0 : ℝ)) ∈ e.source) :
    e.symm (costaEuclideanCover w) = (w, 0) := by
  have h := e.left_inv hw
  simpa only [he, costaNormalAugmentation, Prod.mk_zero_zero, map_zero, add_zero] using h

def costaStraighteningChart (B : (ℂ × ℝ) ≃L[ℝ] CostaAmbient)
    (e : OpenPartialHomeomorph (ℂ × ℝ) CostaAmbient) :
    OpenPartialHomeomorph CostaAmbient CostaAmbient :=
  e.symm.trans B.toHomeomorph.toOpenPartialHomeomorph

lemma costaStraighteningChart_mem_maximalAtlas (B : (ℂ × ℝ) ≃L[ℝ] CostaAmbient)
    (e : OpenPartialHomeomorph (ℂ × ℝ) CostaAmbient)
    (hc : ContDiffOn ℝ 2 e e.source) (hi : ContDiffOn ℝ 2 e.symm e.target) :
    costaStraighteningChart B e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CostaAmbient) 2 CostaAmbient := by
  have h₁ : ContDiffOn ℝ 2 (B ∘ e.symm) e.target :=
    B.contDiff.contDiffOn.comp hi (mapsTo_univ _ _)
  have h₂ : ContDiffOn ℝ 2 (e ∘ B.symm) (B.symm ⁻¹' e.source) :=
    hc.comp B.symm.contDiff.contDiffOn (mapsTo_preimage _ _)
  rw [IsManifold.mem_maximalAtlas_iff]
  apply StructureGroupoid.mem_maximalAtlas_of_mem_groupoid
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  constructor
  · simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      costaStraighteningChart, Function.comp] using h₁
  · simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      costaStraighteningChart, Function.comp] using h₂

lemma costaStraighteningChart_surface_readout (B : (ℂ × ℝ) ≃L[ℝ] CostaAmbient)
    (e : OpenPartialHomeomorph (ℂ × ℝ) CostaAmbient)
    (he : (e : (ℂ × ℝ) → CostaAmbient) = costaNormalAugmentation B)
    {w : ℂ} (hw : (w, (0 : ℝ)) ∈ e.source) :
    costaStraighteningChart B e (costaEuclideanCover w) = B (w, 0) := by
  change B (e.symm (costaEuclideanCover w)) = _
  rw [costa_normal_chart_surface_readout B e he hw]

end SteklovLean.Costa
