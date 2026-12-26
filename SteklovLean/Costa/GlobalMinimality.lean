module

public import SteklovLean.ConformalTwoDimensionalTrace
public import SteklovLean.Costa.GlobalHarmonicity
public import SteklovLean.ImmersionMinimalCoordinates

@[expose] public section

/-! Global geometric minimality of the actual Costa immersion with its actual pullback metric. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set Filter Manifold Bundle
open scoped Topology Manifold ContDiff RealInnerProductSpace
open SteklovLean.ImmersionInducedMetric SteklovLean.ImmersionPullbackMetric
open SteklovLean.ImmersionMinimalCoordinates

lemma costa_chart_center_regular (q : costaRegularTorusOpen) :
    Quotient.out (q : CostaParameterTorus) ∈ costaRegularParameters := by
  have hq : (q : CostaParameterTorus) ∈ costaRegularTorusDomain := q.property
  exact (mem_costaRegularTorusDomain _).mp (by simpa only [Quotient.out_eq] using hq)

set_option backward.isDefEq.respectTransparency false in
lemma ambientDifferential_costaTorus (q : costaRegularTorusOpen) :
    ambientDifferential costaTorusC2Immersion q =
      costaEuclideanDifferential (Quotient.out (q : CostaParameterTorus)) := by
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, CostaAmbient) costaEuclideanTorusMap q = _
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, CostaAmbient) costaEuclideanTorusMap q :=
    contMDiff_costaEuclideanTorusMap.mdifferentiableAt (by simp)
  rw [mfderiv, ite_eq_left hd]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  change fderiv ℝ (SteklovLean.ImmersionSecondFundamentalFormSymmetry.immersionInChart costaTorusC2Immersion q)
    (chartAt ℂ q q) = _
  rw [costa_source_chart_center, (costa_immersionInChart_eventuallyEq q).fderiv_eq,
    fderiv_costaEuclideanCover (costa_chart_center_regular q)]

lemma inner_costaAmbientCoordinates (v w : Fin 3 → ℝ) :
    inner ℝ (costaAmbientCoordinates v) (costaAmbientCoordinates w) = dotProduct v w := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, costaAmbientCoordinates, dotProduct, mul_comm]

set_option backward.isDefEq.respectTransparency false in
lemma pullbackInner_costaTorus (q : costaRegularTorusOpen) (v w : ℂ) :
    pullbackInner costaTorusC2Immersion q v w =
      dotProduct (saddleRealDifferential (Quotient.out (q : CostaParameterTorus)) 1)
        (saddleRealDifferential (Quotient.out (q : CostaParameterTorus)) 1) *
        (v.re * w.re + v.im * w.im) := by
  rw [pullbackInner_apply, ambientDifferential_costaTorus]
  change inner ℝ (costaAmbientCoordinates (saddleRealDifferential _ v))
    (costaAmbientCoordinates (saddleRealDifferential _ w)) = _
  rw [inner_costaAmbientCoordinates]
  exact costaRealDifferential_metric (costa_chart_center_regular q) v w

set_option backward.isDefEq.respectTransparency false in
lemma pointwiseMeanCurvature_costaTorus_zero (q : costaRegularTorusOpen) :
    pointwiseMeanCurvature costaTorusC2Immersion Complex.finrank_real_complex q = 0 := by
  let F := costaTorusC2Immersion
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : costaRegularTorusOpen ↦ TangentSpace 𝓘(ℝ, ℂ) p) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ℂ (fun p : costaRegularTorusOpen ↦ TangentSpace 𝓘(ℝ, ℂ) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let b := SteklovLean.SecondOrderPre.pointwiseOrthonormalBasisFin2 𝓘(ℝ, ℂ) Complex.finrank_real_complex q
  let c : TangentSpace 𝓘(ℝ, ℂ) q ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![Complex.re v, Complex.im v]
      invFun := fun v ↦ (v 0 : ℂ) + I * (v 1 : ℂ)
      left_inv := by intro v; apply Complex.ext <;> simp
      right_inv := by intro v; ext i; fin_cases i <;> simp
      map_add' := by intro v w; ext i; fin_cases i <;> rfl
      map_smul' := by
        intro a v
        ext i
        fin_cases i
        · change Complex.re (a • (show ℂ from v)) = a * Complex.re v
          simp only [Complex.smul_re, smul_eq_mul]
        · change Complex.im (a • (show ℂ from v)) = a * Complex.im v
          simp only [Complex.smul_im, smul_eq_mul] }
  let z := Quotient.out (q : CostaParameterTorus)
  let a := dotProduct (saddleRealDifferential z 1) (saddleRealDifferential z 1)
  have ha : 0 < a := costaRealDifferential_length_pos (costa_chart_center_regular q)
  have hm (v w : TangentSpace 𝓘(ℝ, ℂ) q) :
      inner ℝ v w = a * (c v 0 * c w 0 + c v 1 * c w 1) :=
    pullbackInner_costaTorus q v w
  let B := ambientPointwiseSecondFundamentalForm F q
  have hdiag : B (c.symm ![1, 0]) (c.symm ![1, 0]) + B (c.symm ![0, 1]) (c.symm ![0, 1]) = 0 := by
    have he0 : c.symm ![1, 0] = (show TangentSpace 𝓘(ℝ, ℂ) q from (1 : ℂ)) := by simp [c]
    have he1 : c.symm ![0, 1] = (show TangentSpace 𝓘(ℝ, ℂ) q from I) := by simp [c]
    rw [he0, he1]
    simp only [B, ambientPointwiseSecondFundamentalForm_apply]
    exact costa_second_fundamental_form_coordinate_trace_zero q
  have ht := SteklovLean.ConformalTwoDimensionalTrace.trace_eq_zero b c a ha hm B hdiag
  change (1 / 2 : ℝ) • (∑ i : Fin 2, B (b i) (b i)) = 0
  rw [ht, smul_zero]


end SteklovLean.Costa
