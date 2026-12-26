module

public import SteklovLean.Costa.ArticleMixedLoadTests

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Filter Manifold
open scoped NNReal Topology ContDiff RealInnerProductSpace
set_option maxHeartbeats 2000000

local notation "T" => CostaParameterTorus
local notation "π₀" => costaTorusProjection

theorem costaArticle_boundary_defining_test (s : ℝ) (hs : 0 < s) :
    ∃ w : costaCompactC2ScalarDomain, ContDiff ℝ 4 (w.val ∘ π₀) ∧
      ∀ q : CostaPhysicalHoleBoundary s, w.val q.val = 0 ∧
        costaCompactC2Gradient w q.val = costaBoundaryFlatLevelCovector s q := by
  let B := frontier (costaPhysicalHoleDomain s)
  have hd : Disjoint {π₀ omega} B := by
    rw [disjoint_singleton_left]
    exact fun h => costaPhysicalBoundary_ne_saddle s hs ⟨_,h⟩ rfl
  obtain ⟨b,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, ℂ) (n := 4) isClosed_singleton isClosed_frontier hd
  let f := fun q => b q * (costaInvariantTorusSaddleScale q - s)
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 4 f := by
    intro q
    by_cases hq : q = π₀ omega
    · subst q
      apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [h0.filter_mono (nhds_le_nhdsSet (mem_singleton _))] with x hx
      exact mul_eq_zero_of_left hx _
    exact (b.contMDiff q).mul (((costaInvariantTorusSaddleScale_contMDiffAt q hq).of_le
      (by simp)).sub contMDiffAt_const)
  let w : costaCompactC2ScalarDomain := ⟨f,hf.of_le (by norm_num)⟩
  refine ⟨w,contMDiff_iff_contDiff.mp (hf.comp (contMDiff_costaTorusProjection.of_le (by simp))),?_⟩
  intro q
  constructor
  · change b q.val * (costaInvariantTorusSaddleScale q.val - s) = 0
    rw [costaPhysicalBoundary_scale_eq,sub_self,mul_zero]
  let z := Quotient.out q.val
  have hz : π₀ z = q.val := Quotient.out_eq _
  have he : (f ∘ π₀) =ᶠ[𝓝 z] fun x => (costaInvariantTorusSaddleScale ∘ π₀) x - s := by
    have ht : Tendsto π₀ (𝓝 z) (𝓝 q.val) := hz ▸ isCoveringMap_costaTorusProjection.continuous.tendsto z
    filter_upwards [ht.eventually (h1.filter_mono (nhds_le_nhdsSet q.property))] with x hx
    exact congrArg (· * (costaInvariantTorusSaddleScale (π₀ x) - s)) hx |>.trans (one_mul _)
  rw [costaBoundaryFlatLevelCovector_eq_lift_derivative s hs q z hz,← hz,costaCompactC2Gradient_lift]
  exact he.fderiv_eq.trans (fderiv_sub_const _)

lemma smooth_dense :
    DenseRange (fun u : {u : costaCompactC2ScalarDomain // ContDiff ℝ 4 (u.val ∘ π₀)} =>
      costaCompactC2ContinuousInclusion u.val) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  obtain ⟨g,hg,_⟩ := f.continuous.exists_contMDiff_approx 𝓘(ℝ, ℂ) 4
    (ε := fun _ ↦ ε) continuous_const (fun _ ↦ hε)
  let u : costaCompactC2ScalarDomain := ⟨g,g.contMDiff.of_le (by norm_num)⟩
  have hd : ContDiff ℝ 4 (u.val ∘ π₀) :=
    contMDiff_iff_contDiff.mp (g.contMDiff.comp
      (contMDiff_costaTorusProjection.of_le (by simp)))
  refine ⟨⟨u,hd⟩,?_⟩
  rw [dist_comm]
  exact (ContinuousMap.dist_lt_iff hε).mpr hg

variable (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
    (α : ℝ≥0)
local notation "B" => CostaPhysicalHoleBoundary
local notation "E" => costaArticlePhysicalHoleShiftedRobinExponential
local notation "R" => costaWeightedSourceBoundaryRobinContinuousOperator
local notation "L" => costaBoundaryPhysicalL2

lemma normal_mul (w u : costaCompactC2ScalarDomain) (q : B s)
    (hw : w.val q.val = 0) :
    costaCompactC2Gradient (costaCompactScalarMultiply w u) q.val =
      u.val q.val • costaCompactC2Gradient w q.val := by
  let z := Quotient.out q.val
  have hz : π₀ z = q.val := Quotient.out_eq _
  rw [← hz,costaCompactC2Gradient_lift,costaCompactC2Gradient_lift]
  change fderiv ℝ (fun x => (w.val ∘ π₀) x * (u.val ∘ π₀) x) z = _
  rw [fderiv_fun_mul (costaCompactC2Gradient_hasFDerivAt w z).differentiableAt
    (costaCompactC2Gradient_hasFDerivAt u z).differentiableAt,
    Function.comp_apply,Function.comp_apply,hz,hw,zero_smul,zero_add]

theorem costaArticle_normal_tests_total (hl : α ≤ 1)
    (Y : Lp ℝ 2 (costaPhysicalHoleBoundaryRiemannianMeasure H s hs ha))
    (he : ∀ w : CostaPhysicalHoleWeightedSource H s hs α,
      costaWeightedSourceBoundaryValue H s hs α w = 0 →
      inner ℝ (L H s hs ha (E H s hs ha * R H s hs hn α w)) Y = 0) :
    Y = 0 := by
  obtain ⟨w,hw,hb⟩ := costaArticle_boundary_defining_test s hs
  let N : C(B s,ℝ) := E H s hs ha * R H s hs hn α
    (costaArticleCompactTest H s hs α w (costaCompactC4_hessian_memHolder w hw α hl))
  have heval (u : costaCompactC2ScalarDomain) (hu : MemHolder α (costaCompactC2Hessian u))
      (q : B s) (hz : u.val q.val = 0) :
      (E H s hs ha * R H s hs hn α (costaArticleCompactTest H s hs α u hu)) q =
        costaCompactC2Gradient u q.val (costaBoundaryFlatOutwardNormal s q) := by
    rw [ContinuousMap.mul_apply,costaArticleCompactTest_robin,hz,mul_zero,add_zero,
      Real.exp_neg,← mul_assoc]
    change Real.exp _ * (Real.exp _)⁻¹ * _ = _
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne',one_mul]
  have hN (q : B s) : N q = costaBoundaryFlatLevelCovector s q (costaBoundaryFlatOutwardNormal s q) :=
    (heval w _ q (hb q).1).trans (by rw [(hb q).2])
  have hnz (q : B s) : N q ≠ 0 := by
    rw [hN]
    exact (costaBoundaryFlatOutwardNormal_level_negative H s hs hn q).ne
  have htest (p : C(T,ℝ)) :
      inner ℝ (L H s hs ha (N * p.comp (costaArticleBoundaryInclusion s))) Y = 0 := by
    refine smooth_dense.induction_on p (isClosed_eq (by fun_prop) continuous_const) ?_
    rintro ⟨u,hu⟩
    let t := costaCompactScalarMultiply w u
    have ht : MemHolder α (costaCompactC2Hessian t) :=
      costaCompactC4_hessian_memHolder t (hw.mul hu) α hl
    have hz (q : B s) : t.val q.val = 0 := mul_eq_zero_of_left (hb q).1 _
    have hmul : N * (costaCompactC2ContinuousInclusion u).comp (costaArticleBoundaryInclusion s) =
        E H s hs ha * R H s hs hn α (costaArticleCompactTest H s hs α t ht) := by
      ext q
      rw [heval t ht q (hz q),ContinuousMap.mul_apply,hN]
      unfold t
      rw [normal_mul s w u q (hb q).1,(hb q).2,smul_apply,smul_eq_mul,mul_comm]
      rfl
    rw [hmul]
    exact he _ (ContinuousMap.ext (fun q =>
      (costaArticleCompactTest_value H s hs α t ht (costaPhysicalBoundaryToHole s q)).trans (hz q)))
  let μ := costaPhysicalHoleBoundaryRiemannianMeasure H s hs ha
  let : IsFiniteMeasure μ := costaPhysicalHoleBoundaryRiemannianMeasure_isFinite H s hs ha
  have hd : DenseRange (L H s hs ha) := ContinuousMap.toLp_denseRange ℝ μ ℝ (by norm_num)
  suffices h : inner ℝ Y Y = 0 from inner_self_eq_zero.mp h
  refine hd.induction_on (p := fun x => inner ℝ x Y = 0) Y
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) ?_
  intro g
  let h : C(B s,ℝ) := ⟨fun q => g q / N q,g.continuous.div N.continuous hnz⟩
  obtain ⟨p,hp⟩ := h.exists_extension
    (isClosed_frontier (s := costaPhysicalHoleDomain s)).isClosedEmbedding_subtypeVal
  have eq : N * p.comp (costaArticleBoundaryInclusion s) = g := by
    change p.comp (costaArticleBoundaryInclusion s) = h at hp
    rw [hp]
    exact ContinuousMap.ext (fun q => mul_div_cancel₀ (g q) (hnz q))
  rw [← eq]
  exact htest p

local notation "V" => costaArticlePhysicalHoleCompletedValueL2
local notation "J" => costaWeightedHoleJacobiContinuousOperator
local notation "ι" => costaArticlePhysicalHoleEnergyCompletionEmbedding
local notation "Tr" => costaArticleCompletedTrace

attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace
lemma balance {a b c d : ℝ} (h : -a + c = -b + d) : a - b = c - d := by linarith
set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem costaArticle_boundary_transposition (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
        (α : ℝ≥0) (m : ℝ) (hm : 0 < m)
        (hf : ∀ q : B s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular H s ha q)))
        (f : C(CostaPhysicalHoleCarrier s,ℝ)) (g : C(B s,ℝ))
        (U : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α),
      let W := V H s hs ha hn α
      (∀ v, inner ℝ U v - (costaCompactifiedPotentialSup + 1) * inner ℝ (W U) (W v) =
        (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α (-f) g).fromCompletion v) →
      ∀ w : CostaPhysicalHoleWeightedSource H s hs α,
      inner ℝ (costaPhysicalHoleValueL2 s (J H s hs α w)) (W U) -
        inner ℝ (costaPhysicalHoleValueL2 s f)
          (costaPhysicalHoleValueL2 s (costaPhysicalHoleWeightedSourceValue H s hs α w)) =
      inner ℝ (L H s hs ha (E H s hs ha * R H s hs hn α w)) (Tr H s hs ha hn α m hm hf U) -
        inner ℝ (L H s hs ha (E H s hs ha * g))
          (L H s hs ha (costaWeightedSourceBoundaryValue H s hs α w)) := by
  let K := costaArticle_classical_weak_equation H
  refine ⟨K.choose,K.choose_spec.1,?_⟩
  intro s hs hd ha hn α m hm hf f g U W he w
  let x := ι H s hs ha hn α ⟨w⟩
  have h := he x
  rw [real_inner_comm x U,real_inner_comm (W x) (W U)] at h
  have h' := (K.choose_spec.2 s hs hd ha hn α m hm hf w U).symm.trans h
  unfold x at h'
  rw [costaArticleCompletedTrace_mixed,costaArticleCompletedTrace_mixed,
    costaArticleCompletedTrace_apply,costaArticlePhysicalHoleCompletedValueL2_apply,
    map_neg (costaPhysicalHoleValueL2 s),map_neg (costaPhysicalHoleValueL2 s),
    inner_neg_left,inner_neg_left] at h'
  exact balance h'

end SteklovLean.Costa
