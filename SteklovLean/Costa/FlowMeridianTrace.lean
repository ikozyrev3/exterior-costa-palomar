module

public import SteklovLean.Costa.FlowResidualExtension
public import SteklovLean.Costa.NormalAngleRange

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex
open scoped NNReal RealInnerProductSpace ContDiff
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2400000
local instance traceJetModule : Module ℝ CostaTimeJet := (inferInstance : NormedSpace ℝ CostaTimeJet).toModule

variable (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
  (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
local notation "X" => CostaPhysicalHoleWeightedSource H ε hε α
local notation "π₀" => costaPhysicalHoleInteriorReading ε

include ha H hε in
theorem costaMeridian_lift_nonzero (z : costaPhysicalHoleInteriorLift ε)
    (hz : z.val ∈ costaRegularParameters) : costaEuclideanCover z.val ≠ 0 := by
    intro h
    have hs : costaSaddle ∈ costaRegularTorusDomain :=
      (mem_costaRegularTorusDomain omega).mpr omega_mem_costaRegularParameters
    have hq : (⟨(π₀ z).val,(mem_costaRegularTorusDomain z.val).mpr hz⟩ : costaRegularTorusOpen) =
        ⟨costaSaddle,hs⟩ := by
      apply H
      have hh := D.position_zero
      rw [ha.1] at hh
      exact (costaChallenge_position_lift hz).trans (h.trans hh.symm)
    apply costaPhysicalHoleDomain_saddle_not_mem ε hε
    have eq : (π₀ z).val = costaTorusProjection omega := congrArg Subtype.val hq
    rw [← eq]
    exact (π₀ z).property

lemma cancelLinear (g f j : ℝ) (hg : 0 < g) (h : j + (g^3)⁻¹ * (f - g^3*j) = 0) :
    f = 0 := by
  field_simp at h
  linarith

include ha in
theorem costaMeridian_scalar_zero (u : X)
    (hu : ∀ x : costaCarrierRegularSet ε,
      costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
        costaRegularCarrierResidual D H ε hε α u x = 0)
    (z : costaPhysicalHoleInteriorLift ε) (hz : z.val ∈ costaRegularParameters) :
    costaArticleScalarJet (costaArticleSectionKernel D) z.val (costaSourceJet H ε hε α u z) = 0 := by
  let q : costaRegularTorusOpen := ⟨costaTorusProjection z.val,(mem_costaRegularTorusDomain z.val).mpr hz⟩
  let a := Quotient.out (q : CostaParameterTorus)
  have he : costaTorusProjection a = costaTorusProjection z.val := Quotient.out_eq _
  have hi : a ∈ costaPhysicalHoleInteriorLift ε := by
    change costaTorusProjection a ∈ interior (costaPhysicalHoleDomain ε)
    rw [he]
    exact z.property
  let y : costaPhysicalHoleInteriorLift ε := ⟨a,hi⟩
  have hy : y.val ∈ costaRegularParameters := costa_chart_center_regular q
  have hx := costaMeridian_lift_nonzero D ha H ε hε y hy
  have hj : costaSourceJet H ε hε α u z = costaSourceJet H ε hε α u y := by
    rw [← costaCarrierTimeJet_lift,← costaCarrierTimeJet_lift,show π₀ y = π₀ z from Subtype.ext he]
  have hl : a-z.val ∈ squareLattice := QuotientAddGroup.eq_iff_sub_mem.mp he
  have hp := costaArticleScalarJet_period D ⟨a-z.val,hl⟩ z.val
  change costaArticleScalarJet _ (z.val+(a-z.val)) = _ at hp
  rw [add_sub_cancel] at hp
  rw [← hp,hj]
  let F := costaTimeReading H ε hε α u
  have hd : ContDiffAt ℝ 2 F a := (costaPhysicalHoleWeightedSource_contDiffOn H ε hε α u).contDiffAt
    ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hi)
  have h := hu ⟨π₀ y,(mem_costaRegularTorusDomain y.val).mpr hy⟩
  have h : costaWeightedHoleJacobiContinuousOperator H ε hε α u (π₀ y) +
      costaSourceResidual H ε hε α D u y = 0 :=
    (congrArg (_ + ·) (costaRegularCarrierResidual_lift D H ε hε α u y hy).symm).trans h
  have heq : (⟨costaTorusProjection y.val,(mem_costaRegularTorusDomain y.val).mpr hy⟩ :
      costaRegularTorusOpen) = q := Subtype.ext he
  have hg := costaWeightedHoleJacobiContinuousOperator_actual_geometric H ε hε α u y
    ((mem_costaRegularTorusDomain y.val).mpr hy)
  dsimp only at hg h
  rw [heq] at hg
  rw [hg] at h
  unfold costaSourceResidual costaNormalizedJetResidual costaArticleJetResidual costaFirstOrderRemainder at h
  rw [costaJetMultiplier_eq q,costaArticleScalarJet_base D ha hy hx,sub_zero] at h
  have hlin := costaArticleScalarJet_fderiv D ha q F hx hd
  unfold costaSourceJet at h
  change fderiv ℝ (costaArticleScalarJet (costaArticleSectionKernel D) a) 0 (costaTimeJet F a) = _ at hlin
  rw [sub_zero (costaTimeJet F a),hlin] at h
  exact cancelLinear _ _ _ (costaConformalMetricFactor_pos q) h

def costaMeridianLift (u : X) (z : ℂ) : CostaAmbient :=
  costaArticleSectionKernel D (z,costaTimeReading H ε hε α u z)

include ha in
theorem costaMeridian_trace_zero (u : X)
    (hu : ∀ x : costaCarrierRegularSet ε,
      costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
        costaRegularCarrierResidual D H ε hε α u x = 0)
    (z : costaPhysicalHoleInteriorLift ε) (hz : z.val ∈ costaRegularParameters) :
    let f := costaMeridianLift D H ε hε α u
    let V := fderiv ℝ f z.val
    ContDiffAt ℝ 2 f z.val ∧
    ⟪flowGramNormal (V 1) (V I) (costaGaussNormal z.val),
      parametricCurvatureJet 1 I (V,fderiv ℝ (fderiv ℝ f) z.val)⟫ = 0 := by
  let F := costaTimeReading H ε hε α u
  have hd : ContDiffAt ℝ 2 F z.val := (costaPhysicalHoleWeightedSource_contDiffOn H ε hε α u).contDiffAt
    ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds z.property)
  have hx := costaMeridian_lift_nonzero D ha H ε hε z hz
  have hk : ContDiffAt ℝ 2 (costaArticleSectionKernel D) (z.val,F z.val) :=
    (costaArticleSectionKernel_smooth D ha hz hx _).of_le (by simp)
  exact ⟨hk.comp z.val (contDiffAt_id.prodMk hd),
    (costaArticleScalarJet_eq _ _ F hd hk).symm.trans (costaMeridian_scalar_zero D ha H ε hε α u hu z hz)⟩

lemma gramDependent (v n : CostaAmbient) (r : ℝ) :
    flowGramNormal v (r • v) n = 0 ∧ flowGramNormal (r • v) v n = 0 := by
  simp only [flowGramNormal,real_inner_smul_left,real_inner_smul_right]
  constructor <;> module

theorem costaGram_projection (A : ℂ →L[ℝ] CostaAmbient) (n r : CostaAmbient)
    (hn : flowGramNormal (A 1) (A I) n ≠ 0)
    (hr : ⟪flowGramNormal (A 1) (A I) n,r⟫ = 0) :
    Function.Injective A ∧ ((LinearMap.range A.toLinearMap)ᗮ).orthogonalProjectionOnto r = 0 := by
  let N := flowGramNormal (A 1) (A I) n
  have he (z : ℂ) : A z = z.re • A 1 + z.im • A I := by
    rw [← map_smul,← map_smul,← map_add]
    simp [Complex.real_smul,Complex.re_add_im]
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro z hz
    rw [he] at hz
    by_cases hx : z.re = 0
    · by_cases hy : z.im = 0
      · exact Complex.ext hx hy
      · exfalso
        have hh : A I = 0 := by
          rw [hx,zero_smul,zero_add] at hz
          exact (smul_eq_zero.mp hz).resolve_left hy
        apply hn
        exact (show A I = (0:ℝ) • A 1 by simp [hh]) ▸ (gramDependent (A 1) n 0).1
    · exfalso
      have hh : A 1 = (z.re⁻¹ * -z.im) • A I := by
        rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_left hz,inv_smul_smul₀ hx]
      apply hn
      rw [hh]
      exact (gramDependent _ _ _).2
  have ho := flowGramNormal_orthogonal (A 1) (A I) n
  have hu : ‖‖N‖⁻¹ • N‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have hv (v : ℂ) : ⟪‖N‖⁻¹ • N,A v⟫ = 0 := by
    rw [real_inner_smul_left,he v,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    simp [N,ho.1,ho.2]
  obtain ⟨v,hv'⟩ := (surface_mem_differential_range_iff (by simp) A hi _ r hu hv).mpr
    (by rw [real_inner_smul_left,show ⟪N,r⟫ = 0 from hr,mul_zero])
  exact ⟨hi,hv' ▸ parametricNormalProjection_apply_derivative A v⟩

include ha in
theorem costaMeridian_projected_trace_zero (u : X)
    (hu : ∀ x : costaCarrierRegularSet ε,
      costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
        costaRegularCarrierResidual D H ε hε α u x = 0)
    (z : costaPhysicalHoleInteriorLift ε) (hz : z.val ∈ costaRegularParameters) :
    let f := costaMeridianLift D H ε hε α u
    let V := fderiv ℝ f z.val
    flowGramNormal (V 1) (V I) (costaGaussNormal z.val) ≠ 0 →
    ContDiffAt ℝ 2 f z.val ∧ Function.Injective V ∧
      ((LinearMap.range V.toLinearMap)ᗮ).orthogonalProjectionOnto
        (parametricCurvatureJet 1 I (V,fderiv ℝ (fderiv ℝ f) z.val)) = 0 := by
  intro f V hn
  obtain ⟨hd,ht⟩ := costaMeridian_trace_zero D ha H ε hε α u hu z hz
  exact ⟨hd,costaGram_projection V _ _ hn ht⟩

end SteklovLean.Costa
