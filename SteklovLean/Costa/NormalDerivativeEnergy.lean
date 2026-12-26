module

public import SteklovLean.Costa.NormalLineGeometry
public import SteklovLean.Costa.SecondFundamentalPotential

@[expose] public section

/-! Actual normal derivative, tangent Parseval identity and second fundamental energy. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold Bundle Filter
open scoped Topology Manifold Bundle ContDiff BigOperators RealInnerProductSpace
open SteklovLean.ImmersionInducedMetric SteklovLean.ImmersionPullbackMetric
open SteklovLean.ImmersionNormalProjection SteklovLean.ImmersionPointwiseSecondFundamentalForm
open SteklovLean.ImmersionMinimalCoordinates

set_option backward.isDefEq.respectTransparency false in
lemma mvfderiv_costaUnitNormal_cover (q : costaRegularTorusOpen) (v : TangentSpace 𝓘(ℝ, ℂ) q) :
    mvfderiv 𝓘(ℝ, ℂ) costaUnitNormal q v =
      fderiv ℝ costaGaussNormal (Quotient.out (q : CostaParameterTorus)) v := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, CostaAmbient) costaUnitNormal q :=
    contMDiff_costaUnitNormal.mdifferentiableAt (by simp)
  have ht := (chartAt ℂ q).map_source (mem_chart_source ℂ q)
  rw [costa_source_chart_center] at ht
  have he : (fun w : ℂ ↦ costaUnitNormal ((chartAt ℂ q).symm w)) =ᶠ[𝓝 (Quotient.out (q : CostaParameterTorus))]
      costaGaussNormal := by
    filter_upwards [(chartAt ℂ q).open_target.mem_nhds ht] with w hw
    change costaTorusGaussNormal (((chartAt ℂ q).symm w : costaRegularTorusOpen) : CostaParameterTorus) = _
    rw [costa_source_chart_inverse_projection q hw]
    rfl
  unfold mvfderiv
  rw [mfderiv, ite_eq_left hd]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  change fderiv ℝ (fun w ↦ costaUnitNormal ((chartAt ℂ q).symm w)) (chartAt ℂ q q) v = _
  rw [costa_source_chart_center, he.fderiv_eq]

lemma costaUnitNormal_derivative_mem_tangent (q : costaRegularTorusOpen) (v : TangentSpace 𝓘(ℝ, ℂ) q) :
    mvfderiv 𝓘(ℝ, ℂ) costaUnitNormal q v ∈ tangentImage costaTorusC2Immersion q := by
  rw [mvfderiv_costaUnitNormal_cover]
  have h := costaGaussNormal_derivative_mem_tangent (costa_chart_center_regular q) (show ℂ from v)
  have he : (⟨costaTorusProjection (Quotient.out (q : CostaParameterTorus)),
      (mem_costaRegularTorusDomain _).mpr (costa_chart_center_regular q)⟩ : costaRegularTorusOpen) = q := by
    apply Subtype.ext
    exact Quotient.out_eq _
  rwa [he] at h

set_option backward.isDefEq.respectTransparency false in
lemma costa_tangent_vector_parseval (q : costaRegularTorusOpen) :
    letI := costaIntrinsicRiemannianBundle
    ∀ (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) q)) (z : CostaAmbient),
      z ∈ tangentImage costaTorusC2Immersion q → ‖z‖ ^ 2 =
        ∑ i : Fin 2, (inner ℝ z (ambientDifferential costaTorusC2Immersion q (b i))) ^ 2 := by
  let := costaIntrinsicRiemannianBundle
  intro b z hz
  obtain ⟨a, rfl⟩ := hz
  change ‖ambientDifferential costaTorusC2Immersion q a‖ ^ 2 =
    ∑ i : Fin 2, (inner ℝ (ambientDifferential costaTorusC2Immersion q a)
      (ambientDifferential costaTorusC2Immersion q (b i))) ^ 2
  have hm (v w : TangentSpace 𝓘(ℝ, ℂ) q) :
      inner ℝ (ambientDifferential costaTorusC2Immersion q v) (ambientDifferential costaTorusC2Immersion q w) =
        inner ℝ v w := (pullbackInner_apply costaTorusC2Immersion q v w).symm
  rw [← real_inner_self_eq_norm_sq, hm, real_inner_self_eq_norm_sq]
  simp_rw [hm]
  exact (b.sum_sq_inner_left a).symm

set_option backward.isDefEq.respectTransparency false in
lemma costaUnitNormal_derivative_norm_sq (q : costaRegularTorusOpen) :
    letI := costaIntrinsicRiemannianBundle
    ∀ (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) q)) (w : TangentSpace 𝓘(ℝ, ℂ) q),
      ‖mvfderiv 𝓘(ℝ, ℂ) costaUnitNormal q w‖ ^ 2 = ∑ i : Fin 2,
        ‖(pointwiseSecondFundamentalForm costaTorusC2Immersion q (b i) w : CostaAmbient)‖ ^ 2 := by
  let := costaIntrinsicRiemannianBundle
  intro b w
  have h := costa_tangent_vector_parseval q b _ (costaUnitNormal_derivative_mem_tangent q w)
  simpa only [costaUnitNormal_weingarten, neg_sq, costaSecondFundamentalForm_norm_sq] using h

set_option backward.isDefEq.respectTransparency false in
lemma costaUnitNormal_derivative_energy (q : costaRegularTorusOpen) :
    letI := costaIntrinsicRiemannianBundle
    ∀ b : OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) q),
      ∑ j : Fin 2, ‖mvfderiv 𝓘(ℝ, ℂ) costaUnitNormal q (b j)‖ ^ 2 = costaSquaredSecondFundamentalForm q := by
  let := costaIntrinsicRiemannianBundle
  intro b
  simp_rw [costaUnitNormal_derivative_norm_sq q b]
  rw [Finset.sum_comm]
  exact costaSquaredSecondFundamentalForm_eq_orthonormal_sum q b

set_option backward.isDefEq.respectTransparency false in
lemma costaGaussNormal_cover_energy (q : costaRegularTorusOpen) :
    ‖fderiv ℝ costaGaussNormal (Quotient.out (q : CostaParameterTorus)) (1 : ℂ)‖ ^ 2 +
      ‖fderiv ℝ costaGaussNormal (Quotient.out (q : CostaParameterTorus)) I‖ ^ 2 =
      costaConformalMetricFactor q * costaSquaredSecondFundamentalForm q := by
  let := costaIntrinsicRiemannianBundle
  let b := SteklovLean.SecondOrderPre.pointwiseOrthonormalBasisFin2 𝓘(ℝ, ℂ) Complex.finrank_real_complex q
  let D := mvfderiv 𝓘(ℝ, ℂ) costaUnitNormal q
  have ht := costa_pullback_bilinear_trace q b
    (ContinuousLinearMap.bilinearComp (innerSL ℝ) D D)
  have htrace : (∑ i : Fin 2, ‖D (b i)‖ ^ 2) = (costaConformalMetricFactor q)⁻¹ *
      (‖D (1 : ℂ)‖ ^ 2 + ‖D I‖ ^ 2) := by
    simpa only [ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq] using! ht
  have he := costaUnitNormal_derivative_energy q b
  change (∑ i : Fin 2, ‖D (b i)‖ ^ 2) = _ at he
  rw [he] at htrace
  have h := congrArg (fun r : ℝ ↦ costaConformalMetricFactor q * r) htrace
  simp only [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (costaConformalMetricFactor_pos q)), one_mul] at h
  simpa only [D, mvfderiv_costaUnitNormal_cover] using! h.symm

end SteklovLean.Costa
