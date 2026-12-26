module

public import SteklovLean.Costa.SmoothInverseCharts
public import SteklovLean.ImmersionCoordinates

@[expose] public section

/-! A genuine C² immersion of the actual three-punctured square torus.
The source-chart restriction follows the existing local-thickening pattern
in FraserSargentLocalThickening.lean (Igor Kozyrev, Apache 2.0).
-/
noncomputable section
namespace SteklovLean.Costa
open Complex Set Manifold
open scoped Topology Manifold ContDiff

lemma costa_source_chart_center (q : costaRegularTorusOpen) :
    chartAt ℂ q q = Quotient.out (q : CostaParameterTorus) :=
  costaTorusChart_apply q

lemma costa_source_chart_inverse_projection (q : costaRegularTorusOpen) {w : ℂ}
    (hw : w ∈ (chartAt ℂ q).target) :
    (((chartAt ℂ q).symm w : costaRegularTorusOpen) : CostaParameterTorus) = costaTorusProjection w := by
  have h := (costaTorusChart (q : CostaParameterTorus)).subtypeRestr_symm_apply
    (U := costaRegularTorusOpen) ⟨q⟩ hw
  exact h.trans (congrFun (costaTorusChart_symm q) w)

lemma costa_source_chart_readout (q : costaRegularTorusOpen) {w : ℂ}
    (hw : w ∈ (chartAt ℂ q).target) :
    costaEuclideanTorusMap ((chartAt ℂ q).symm w) = costaEuclideanCover w := by
  have hp := costa_source_chart_inverse_projection q hw
  have hq : (((chartAt ℂ q).symm w : costaRegularTorusOpen) : CostaParameterTorus) ∈ costaRegularTorusDomain :=
    ((chartAt ℂ q).symm w).property
  rw [hp] at hq
  have hr : w ∈ costaRegularParameters := (mem_costaRegularTorusDomain w).mp hq
  unfold costaEuclideanTorusMap costaSmoothTorusMap costaEuclideanCover
  rw [hp]
  change costaAmbientCoordinates (costaTorusParametrization (w : CostaParameterTorus)) = _
  rw [costaTorusParametrization_coe hr]

lemma costaEuclideanTorusMap_isImmersionAtOfComplement (q : costaRegularTorusOpen) :
    IsImmersionAtOfComplement ℝ 𝓘(ℝ, ℂ) 𝓘(ℝ, CostaAmbient) 2 costaEuclideanTorusMap q := by
  let d := chartAt ℂ q
  let z : ℂ := d q
  have hz : z ∈ costaRegularParameters := by
    rw [show z = Quotient.out (q : CostaParameterTorus) from costa_source_chart_center q]
    have hq : (q : CostaParameterTorus) ∈ costaRegularTorusDomain := q.property
    exact (mem_costaRegularTorusDomain _).mp (by simpa only [Quotient.out_eq] using hq)
  obtain ⟨B, hB, e, he, hef, hc, hi⟩ := exists_costa_c2_normal_chart hz
  let c := costaStraighteningChart B e
  have hreadq : costaEuclideanCover z = costaEuclideanTorusMap q := by
    have h := costa_source_chart_readout q (d.map_source (mem_chart_source ℂ q))
    rw [d.left_inv (mem_chart_source ℂ q)] at h
    exact h.symm
  have hxc : costaEuclideanTorusMap q ∈ c.source := by
    change costaEuclideanTorusMap q ∈ e.target ∩ e.symm ⁻¹' Set.univ
    refine ⟨?_, mem_univ _⟩
    rw [← hreadq]
    have h := e.map_source he
    simpa only [hef, costaNormalAugmentation, Prod.mk_zero_zero, map_zero, add_zero] using h
  let V : Set ℂ := (fun w : ℂ ↦ (w, (0 : ℝ))) ⁻¹' e.source
  have hV : IsOpen V := e.open_source.preimage (continuous_id.prodMk continuous_const)
  let U := d.source ∩ d ⁻¹' V
  have hU : IsOpen U := d.isOpen_inter_preimage hV
  let D := d.restr U
  have hqD : q ∈ D.source := by
    rw [d.restr_source' U hU]
    exact ⟨mem_chart_source ℂ q, mem_chart_source ℂ q, he⟩
  have hD : D ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) 2 costaRegularTorusOpen :=
    restr_mem_maximalAtlas (contDiffGroupoid 2 𝓘(ℝ, ℂ))
      (IsManifold.chart_mem_maximalAtlas q) hU
  apply IsImmersionAtOfComplement.mk_of_continuousAt
    contMDiff_costaEuclideanTorusMap.continuous.continuousAt B D c hqD hxc hD
    (costaStraighteningChart_mem_maximalAtlas B e hc hi)
  intro w hw
  have hwt : w ∈ D.target := by
    simpa only [OpenPartialHomeomorph.extend_target', modelWithCornersSelf_coe, Set.image_id] using hw
  have hs := D.map_target hwt
  rw [d.restr_source' U hU] at hs
  have hdt : w ∈ d.target := hwt.1
  have hplane : (w, (0 : ℝ)) ∈ e.source := by
    have h := hs.2.2
    change (d (d.symm w), (0 : ℝ)) ∈ e.source at h
    rwa [d.right_inv hdt] at h
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, id_eq]
  change c (costaEuclideanTorusMap (d.symm w)) = B (w, 0)
  rw [costa_source_chart_readout q hdt]
  exact costaStraighteningChart_surface_readout B e hef hplane

lemma costaEuclideanTorusMap_isImmersion :
    IsImmersion 𝓘(ℝ, ℂ) 𝓘(ℝ, CostaAmbient) 2 costaEuclideanTorusMap :=
  IsImmersionOfComplement.isImmersion costaEuclideanTorusMap_isImmersionAtOfComplement

def costaTorusC2Immersion :
    SteklovLean.ImmersionCoordinates.C2Immersion (M := costaRegularTorusOpen) 𝓘(ℝ, ℂ) where
  toFun := costaEuclideanTorusMap
  isImmersion := costaEuclideanTorusMap_isImmersion


end SteklovLean.Costa
