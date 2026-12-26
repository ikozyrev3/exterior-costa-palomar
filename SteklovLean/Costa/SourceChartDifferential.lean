module

public import SteklovLean.Costa.ConformalMetricContraction

@[expose] public section

/-! The actual regular-torus chart differential is the identity in covering coordinates. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold Filter Bundle
open scoped Topology Manifold ContDiff Bundle RealInnerProductSpace

lemma hasFDerivAt_costa_torus_inverse_readout (a z : ℂ)
    (hz : costaTorusProjection z ∈ (isLocalHomeomorph_costaTorusProjection.localInverseAt a).source) :
    HasFDerivAt (fun w ↦ isLocalHomeomorph_costaTorusProjection.localInverseAt a (costaTorusProjection w))
      (ContinuousLinearMap.id ℝ ℂ) z := by
  obtain ⟨l, hl⟩ := costa_torus_inverse_local_translation a z hz
  exact ((hasFDerivAt_id z).add_const (l : ℂ)).congr_of_eventuallyEq hl

lemma costa_source_chart_transition_readout (q p : costaRegularTorusOpen) :
    (fun w : ℂ ↦ chartAt ℂ q ((chartAt ℂ p).symm w)) =ᶠ[𝓝 (Quotient.out (p : CostaParameterTorus))]
      (fun w ↦ costaTorusChart (q : CostaParameterTorus) (costaTorusProjection w)) := by
  have ht := (chartAt ℂ p).map_source (mem_chart_source ℂ p)
  rw [costa_source_chart_center] at ht
  filter_upwards [(chartAt ℂ p).open_target.mem_nhds ht] with w hw
  change costaTorusChart (q : CostaParameterTorus)
    (((chartAt ℂ p).symm w : costaRegularTorusOpen) : CostaParameterTorus) = _
  rw [costa_source_chart_inverse_projection p hw]

lemma contMDiffOn_costa_source_chart (q : costaRegularTorusOpen) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 2 (chartAt ℂ q) (chartAt ℂ q).source := contMDiffOn_chart

lemma contMDiffOn_costa_source_chart_symm (q : costaRegularTorusOpen) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 2 (chartAt ℂ q).symm (chartAt ℂ q).target := contMDiffOn_chart_symm

set_option backward.isDefEq.respectTransparency false in
lemma mvfderiv_costa_source_chart (q p : costaRegularTorusOpen)
    (hp : p ∈ (chartAt ℂ q).source) (v : TangentSpace 𝓘(ℝ, ℂ) p) :
    mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ q) p v = (v : ℂ) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ q) p :=
    ((contMDiffOn_costa_source_chart q).contMDiffAt
      ((chartAt ℂ q).open_source.mem_nhds hp)).mdifferentiableAt (by norm_num)
  have hs : (p : CostaParameterTorus) ∈ (costaTorusChart (q : CostaParameterTorus)).source := by
    change p ∈ ((costaTorusChart (q : CostaParameterTorus)).subtypeRestr (s := costaRegularTorusOpen) ⟨q⟩).source at hp
    simpa only [OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage] using hp
  have hz : costaTorusProjection (Quotient.out (p : CostaParameterTorus)) ∈
      (costaTorusChart (q : CostaParameterTorus)).source := by
    simpa only [costaTorusProjection, Quotient.out_eq] using hs
  have hf := hasFDerivAt_costa_torus_inverse_readout (Quotient.out (q : CostaParameterTorus))
    (Quotient.out (p : CostaParameterTorus)) hz
  have hh := hf.congr_of_eventuallyEq (costa_source_chart_transition_readout q p)
  unfold mvfderiv
  rw [mfderiv, ite_eq_left hd]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  change fderiv ℝ (fun w ↦ chartAt ℂ q ((chartAt ℂ p).symm w)) (chartAt ℂ p p) v = _
  rw [costa_source_chart_center, hh.fderiv]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma costa_source_chart_conformal_metric (q : costaRegularTorusOpen) :
    letI := costaIntrinsicRiemannianBundle
    ∀ p ∈ (chartAt ℂ q).source, ∀ v w : TangentSpace 𝓘(ℝ, ℂ) p,
      inner ℝ (mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ q) p v)
        (mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ q) p w) =
        (costaConformalMetricFactor p)⁻¹ * inner ℝ v w := by
  let := costaIntrinsicRiemannianBundle
  intro p hp v w
  rw [mvfderiv_costa_source_chart q p hp, mvfderiv_costa_source_chart q p hp]
  have hm := pullbackInner_costaTorus p v w
  change inner ℝ v w = costaConformalMetricFactor p * (v.re * w.re + v.im * w.im) at hm
  rw [hm]
  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (costaConformalMetricFactor_pos p)), one_mul]
  simp [Complex.inner, mul_re, mul_comm]

end SteklovLean.Costa
