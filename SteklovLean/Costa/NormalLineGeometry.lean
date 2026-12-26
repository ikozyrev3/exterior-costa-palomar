module

public import SteklovLean.Costa.NormalWeingarten
public import SteklovLean.ImmersionTangentPlaneTransversality

@[expose] public section

/-! The genuine Costa normal line and scalar coefficients of its second fundamental form. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold Bundle
open scoped Manifold Bundle RealInnerProductSpace
open SteklovLean.ImmersionNormalProjection
open SteklovLean.ImmersionPointwiseSecondFundamentalForm

lemma costaUnitNormal_ne_zero (q : costaRegularTorusOpen) : costaUnitNormal q ≠ 0 := by
  intro he
  have h := costaUnitNormal_norm q
  rw [he, norm_zero] at h
  norm_num at h

lemma costaNormalSpace_finrank (q : costaRegularTorusOpen) :
    Module.finrank ℝ (tangentImage costaTorusC2Immersion q)ᗮ = 1 := by
  have ht := SteklovLean.ImmersionTangentPlaneTransversality.finrank_tangentImage
    Complex.finrank_real_complex costaTorusC2Immersion q
  have h := (tangentImage costaTorusC2Immersion q).finrank_add_finrank_orthogonal
  rw [ht] at h
  have ha : Module.finrank ℝ CostaAmbient = 3 := by simp [CostaAmbient]
  change 2 + Module.finrank ℝ (tangentImage costaTorusC2Immersion q)ᗮ = Module.finrank ℝ CostaAmbient at h
  omega

lemma costaNormalSpace_eq_span (q : costaRegularTorusOpen) :
    (tangentImage costaTorusC2Immersion q)ᗮ = Submodule.span ℝ {costaUnitNormal q} := by
  have hle : Submodule.span ℝ {costaUnitNormal q} ≤ (tangentImage costaTorusC2Immersion q)ᗮ := by
    apply Submodule.span_le.mpr
    intro v hv
    rcases Set.mem_singleton_iff.mp hv with rfl
    exact costaUnitNormal_mem_normal q
  apply (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [finrank_span_singleton (costaUnitNormal_ne_zero q), costaNormalSpace_finrank]

lemma costaNormalVector_eq_inner_smul (q : costaRegularTorusOpen) (v : CostaAmbient)
    (hv : v ∈ (tangentImage costaTorusC2Immersion q)ᗮ) :
    v = inner ℝ (costaUnitNormal q) v • costaUnitNormal q := by
  rw [costaNormalSpace_eq_span] at hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  simp [real_inner_smul_right, costaUnitNormal_norm]

lemma costaSecondFundamentalForm_eq_inner_smul (q : costaRegularTorusOpen)
    (v w : TangentSpace 𝓘(ℝ, ℂ) q) :
    (pointwiseSecondFundamentalForm costaTorusC2Immersion q v w : CostaAmbient) =
      inner ℝ (costaUnitNormal q)
        (pointwiseSecondFundamentalForm costaTorusC2Immersion q v w : CostaAmbient) • costaUnitNormal q :=
  costaNormalVector_eq_inner_smul q _ (pointwiseSecondFundamentalForm costaTorusC2Immersion q v w).property

lemma costaSecondFundamentalForm_norm_sq (q : costaRegularTorusOpen)
    (v w : TangentSpace 𝓘(ℝ, ℂ) q) :
    ‖(pointwiseSecondFundamentalForm costaTorusC2Immersion q v w : CostaAmbient)‖ ^ 2 =
      (inner ℝ (costaUnitNormal q)
        (pointwiseSecondFundamentalForm costaTorusC2Immersion q v w : CostaAmbient)) ^ 2 := by
  conv_lhs => rw [costaSecondFundamentalForm_eq_inner_smul q v w]
  rw [norm_smul, costaUnitNormal_norm, mul_one, Real.norm_eq_abs, sq_abs]

lemma costaGaussNormal_derivative_mem_tangent {z : ℂ} (hz : z ∈ costaRegularParameters) (v : ℂ) :
    fderiv ℝ costaGaussNormal z v ∈ tangentImage costaTorusC2Immersion
      ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hz⟩ := by
  let q : costaRegularTorusOpen := ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hz⟩
  have h : fderiv ℝ costaGaussNormal z v ∈ (Submodule.span ℝ {costaUnitNormal q})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    change inner ℝ (costaGaussNormal z) (fderiv ℝ costaGaussNormal z v) = 0
    rw [real_inner_comm]
    exact costaGaussNormal_derivative_orthogonal hz v
  rw [← costaNormalSpace_eq_span q, Submodule.orthogonal_orthogonal] at h
  exact h

lemma costaNormalComponent_eq_inner_smul (q : costaRegularTorusOpen) (v : CostaAmbient) :
    normalComponent costaTorusC2Immersion q v = inner ℝ (costaUnitNormal q) v • costaUnitNormal q := by
  have h := costaNormalVector_eq_inner_smul q _ (normalComponent_mem costaTorusC2Immersion q v)
  have ht : inner ℝ (costaUnitNormal q) (tangentComponent costaTorusC2Immersion q v) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (tangentComponent_mem costaTorusC2Immersion q v)
      (costaUnitNormal_mem_normal q)
  have he := congrArg (fun x : CostaAmbient ↦ inner ℝ (costaUnitNormal q) x)
    (tangentComponent_add_normalComponent costaTorusC2Immersion q v)
  simp only [inner_add_right, ht, zero_add] at he
  rwa [he] at h

lemma costaSecondFundamentalForm_scalar_in_chart (q : costaRegularTorusOpen)
    (v w : TangentSpace 𝓘(ℝ, ℂ) q) :
    inner ℝ (costaUnitNormal q)
      (pointwiseSecondFundamentalForm costaTorusC2Immersion q v w : CostaAmbient) =
    inner ℝ (costaUnitNormal q)
      (fderiv ℝ (fun z ↦ fderiv ℝ
        (SteklovLean.ImmersionSecondFundamentalFormSymmetry.immersionInChart costaTorusC2Immersion q) z v)
        (Quotient.out (q : CostaParameterTorus)) w) := by
  change ℂ at v w
  rw [costa_second_fundamental_form_in_chart, costaNormalComponent_eq_inner_smul]
  simp [real_inner_smul_right, costaUnitNormal_norm]

end SteklovLean.Costa
