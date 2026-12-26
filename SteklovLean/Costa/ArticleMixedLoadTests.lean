module

public import SteklovLean.Costa.ArticleClassicalWeakBridge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Manifold Set
open scoped NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 2000000

theorem costaArticle_holder_test_dense (α : ℝ≥0) (hl : α ≤ 1) :
    DenseRange (fun u : {u : costaCompactC2ScalarDomain // MemHolder α (costaCompactC2Hessian u)} =>
      costaCompactC2ContinuousInclusion u.val) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  obtain ⟨g,hg,_⟩ := f.continuous.exists_contMDiff_approx 𝓘(ℝ, ℂ) 4
    (ε := fun _ ↦ ε) continuous_const (fun _ ↦ hε)
  let u : costaCompactC2ScalarDomain := ⟨g,g.contMDiff.of_le (by norm_num)⟩
  have hd : ContDiff ℝ 4 (u.val ∘ costaTorusProjection) :=
    contMDiff_iff_contDiff.mp (g.contMDiff.comp
      (contMDiff_costaTorusProjection.of_le (by norm_num)))
  refine ⟨⟨u,costaCompactC4_hessian_memHolder u hd α hl⟩,?_⟩
  rw [dist_comm]
  exact (ContinuousMap.dist_lt_iff hε).mpr hg

variable (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
    (α : ℝ≥0) (m : ℝ) (hm : 0 < m)
    (hf : ∀ q : CostaPhysicalHoleBoundary s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular H s ha q)))

def costaArticleBoundaryInclusion : C(CostaPhysicalHoleBoundary s,CostaParameterTorus) :=
  ⟨Subtype.val,continuous_subtype_val⟩

def costaArticleMixedTest (f : C(CostaPhysicalHoleCarrier s,ℝ))
    (g : C(CostaPhysicalHoleBoundary s,ℝ)) (p : C(CostaParameterTorus,ℝ)) : ℝ :=
  inner ℝ (costaPhysicalHoleValueL2 s f)
    (costaPhysicalHoleValueL2 s (p.comp (costaCompactTestInclusion s))) +
  inner ℝ (costaBoundaryPhysicalL2 H s hs ha
    (costaArticlePhysicalHoleShiftedRobinExponential H s hs ha * g))
    (costaBoundaryPhysicalL2 H s hs ha (p.comp (costaArticleBoundaryInclusion s)))

theorem costaArticleMixedTest_continuous (f : C(CostaPhysicalHoleCarrier s,ℝ))
    (g : C(CostaPhysicalHoleBoundary s,ℝ)) :
    Continuous (costaArticleMixedTest H s hs ha f g) := by
  unfold costaArticleMixedTest
  fun_prop

theorem costaArticle_mixed_equal_tests (hl : α ≤ 1)
    (f F : C(CostaPhysicalHoleCarrier s,ℝ)) (g G : C(CostaPhysicalHoleBoundary s,ℝ))
    (he : ∀ v, (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α f g).fromCompletion v =
      (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α F G).fromCompletion v)
    (p : C(CostaParameterTorus,ℝ)) :
    costaArticleMixedTest H s hs ha f g p = costaArticleMixedTest H s hs ha F G p := by
  refine (costaArticle_holder_test_dense α hl).induction_on p
    (isClosed_eq (costaArticleMixedTest_continuous H s hs ha f g)
      (costaArticleMixedTest_continuous H s hs ha F G)) ?_
  rintro ⟨u,hu⟩
  let w := costaArticleCompactTest H s hs α u hu
  let x : costaArticlePhysicalHoleEnergySource H s hs ha hn α := ⟨w⟩
  have h := he (costaArticlePhysicalHoleEnergyCompletionEmbedding H s hs ha hn α x)
  have hv : costaPhysicalHoleWeightedSourceValue H s hs α x.toSource =
      (costaCompactC2ContinuousInclusion u).comp (costaCompactTestInclusion s) :=
    ContinuousMap.ext (costaArticleCompactTest_value H s hs α u hu)
  have hb : costaWeightedSourceBoundaryValue H s hs α x.toSource =
      (costaCompactC2ContinuousInclusion u).comp (costaArticleBoundaryInclusion s) :=
    ContinuousMap.ext (fun q =>
      costaArticleCompactTest_value H s hs α u hu (costaPhysicalBoundaryToHole s q))
  rw [costaArticleCompletedTrace_mixed,costaArticleCompletedTrace_mixed,
    costaArticlePhysicalHoleCompletedValueL2_apply,costaArticleCompletedTrace_apply,hv,hb] at h
  exact h

include H hs hn in
theorem costaArticle_area_open_pos :
    Measure.IsOpenPosMeasure (costaPhysicalHoleFlatAreaMeasure s) := by
  constructor
  intro U hU hne
  obtain ⟨z,hz⟩ := (costaPhysicalHoleInteriorReading_denseRange H s hs hn).exists_mem_open hU hne
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
  let W := V ∩ interior (costaPhysicalHoleDomain s)
  have ho : IsOpen W := hV.inter isOpen_interior
  have hw : W.Nonempty := ⟨costaTorusProjection z.val,hz,z.property⟩
  have hp := ho.measure_pos costaTorusHaarProbability hw
  rw [← costaPhysicalHoleFlatAreaMeasure_preimage_eq_torusHaar s W ho
    (inter_subset_right.trans interior_subset)] at hp
  exact ne_of_gt (hp.trans_le (measure_mono (preimage_mono inter_subset_left)))

theorem costaArticle_boundary_open_pos :
    Measure.IsOpenPosMeasure (costaPhysicalHoleBoundaryRiemannianMeasure H s hs ha) := by
  let := costaPhysicalBoundaryChartedSpace H s hs ha
  let := costaPhysicalBoundary_isManifold H s hs ha
  let := costaBoundaryFlatRiemannianBundle H s hs ha
  let := costaBoundaryFlatContinuousRiemannianBundle H s hs ha
  exact SteklovLean.isOpenPosMeasure_riemannianMeasure_of_manifold
    (M := CostaPhysicalHoleBoundary s) 𝓘(ℝ, ℝ) (volume : Measure ℝ)
    costaPhysicalHoleBoundaryVolumeBasis

lemma weighted_zero {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [Measure.IsOpenPosMeasure μ] (f w : C(X,ℝ)) (hw : ∀ x, 0 ≤ w x)
    (h : ∫ x, f x * (w x * f x) ∂μ = 0) (x : X) (hx : 0 < w x) : f x = 0 := by
  have hc : Continuous (fun x => f x * (w x * f x)) := by fun_prop
  have hnn (x : X) : 0 ≤ f x * (w x * f x) := by
    rw [mul_left_comm]
    exact mul_nonneg (hw x) (mul_self_nonneg _)
  have he := (integral_eq_zero_iff_of_nonneg hnn
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp h
  have hz : f x * (w x * f x) = 0 :=
    congrFun (Measure.eq_of_ae_eq he hc continuous_const) x
  exact (mul_eq_zero.mp hz).elim id (fun h' => (mul_eq_zero.mp h').resolve_left hx.ne')

include hn in
theorem costaArticleMixedTest_separates
    (f : C(CostaPhysicalHoleCarrier s,ℝ)) (g : C(CostaPhysicalHoleBoundary s,ℝ))
    (he : ∀ p, costaArticleMixedTest H s hs ha f g p = 0) : f = 0 ∧ g = 0 := by
  let B := frontier (costaPhysicalHoleDomain s)
  let d : C(CostaPhysicalHoleCarrier s,ℝ) :=
    ⟨fun q => Metric.infDist q.val B, (Metric.continuous_infDist_pt B).comp continuous_subtype_val⟩
  obtain ⟨p,hp⟩ := (d*f).exists_extension
    (costaPhysicalHoleDomain_isClosed s).isClosedEmbedding_subtypeVal
  change p.comp (costaCompactTestInclusion s) = d * f at hp
  have hb : p.comp (costaArticleBoundaryInclusion s) = 0 := by
    ext q
    have h := DFunLike.congr_fun hp (costaPhysicalBoundaryToHole s q)
    change p q.val = Metric.infDist q.val B * _ at h
    rw [Metric.infDist_zero_of_mem q.property,zero_mul] at h
    exact h
  have hv := he p
  unfold costaArticleMixedTest at hv
  rw [hp,hb,map_zero,inner_zero_right,add_zero,costaPhysicalHoleValueL2_inner] at hv
  let μ := costaPhysicalHoleFlatAreaMeasure s
  let : IsFiniteMeasure μ := costaPhysicalHoleFlatAreaMeasure_isFinite s
  let : Measure.IsOpenPosMeasure μ := costaArticle_area_open_pos H s hs hn
  have hz : f = 0 := by
    apply ContinuousMap.ext
    intro q
    refine (costaPhysicalHoleInteriorReading_denseRange H s hs hn).induction_on q
      (isClosed_eq f.continuous (ContinuousMap.continuous 0)) ?_
    intro z
    apply weighted_zero μ f d (fun _ => Metric.infDist_nonneg) hv
    obtain ⟨x⟩ := costaPhysicalHoleBoundary_nonempty H s hs ha
    exact (isClosed_frontier.notMem_iff_infDist_pos ⟨x.val,x.property⟩).mp
      (fun h => h.2 z.property)
  refine ⟨hz,?_⟩
  obtain ⟨r,hr⟩ := g.exists_extension
    (isClosed_frontier (s := costaPhysicalHoleDomain s)).isClosedEmbedding_subtypeVal
  change r.comp (costaArticleBoundaryInclusion s) = g at hr
  have hg := he r
  unfold costaArticleMixedTest at hg
  rw [hz,map_zero,inner_zero_left,zero_add,hr,costaBoundaryPhysicalL2_inner] at hg
  let ν := costaPhysicalHoleBoundaryRiemannianMeasure H s hs ha
  let : IsFiniteMeasure ν := costaPhysicalHoleBoundaryRiemannianMeasure_isFinite H s hs ha
  let : Measure.IsOpenPosMeasure ν := costaArticle_boundary_open_pos H s hs ha
  let w := costaArticlePhysicalHoleShiftedRobinExponential H s hs ha
  have hw (q) : 0 < w q := Real.exp_pos _
  apply ContinuousMap.ext
  intro q
  refine weighted_zero ν g w (fun x => (hw x).le) ?_ q (hw q)
  exact (integral_congr_ae (Filter.Eventually.of_forall (fun x => mul_comm (g x) (w x * g x)))).trans hg

theorem costaArticle_mixed_forcing_injective (hl : α ≤ 1)
    (f F : C(CostaPhysicalHoleCarrier s,ℝ)) (g G : C(CostaPhysicalHoleBoundary s,ℝ))
    (he : ∀ v, (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α f g).fromCompletion v =
      (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α F G).fromCompletion v) :
    f = F ∧ g = G := by
  have ht := costaArticle_mixed_equal_tests H s hs ha hn α m hm hf hl f F g G he
  rw [← sub_eq_zero,← sub_eq_zero (a := g)]
  apply costaArticleMixedTest_separates H s hs ha hn
  intro p
  specialize ht p
  unfold costaArticleMixedTest at ht ⊢
  rw [mul_sub,map_sub,map_sub,inner_sub_left,inner_sub_left]
  linarith only [ht]

theorem costaArticle_classical_iff_weak (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
        (α : ℝ≥0), α ≤ 1 → ∀ (m : ℝ) (hm : 0 < m)
        (hf : ∀ q : CostaPhysicalHoleBoundary s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular H s ha q)))
        (u : CostaPhysicalHoleWeightedSource H s hs α)
        (f : C(CostaPhysicalHoleCarrier s,ℝ)) (g : C(CostaPhysicalHoleBoundary s,ℝ)),
      let V := costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α
      let U := costaArticlePhysicalHoleEnergyCompletionEmbedding H s hs ha hn α ⟨u⟩
      (costaWeightedHoleJacobiContinuousOperator H s hs α u = f ∧
       costaWeightedSourceBoundaryRobinContinuousOperator H s hs hn α u = g) ↔
      ∀ v, inner ℝ U v - (costaCompactifiedPotentialSup + 1) * inner ℝ (V U) (V v) =
        (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α (-f) g).fromCompletion v := by
  let K := costaArticle_classical_weak_equation H
  refine ⟨K.choose,K.choose_spec.1,?_⟩
  intro s hs hd ha hn α hl m hm hf u f g V U
  have h := K.choose_spec.2 s hs hd ha hn α m hm hf u
  constructor
  · rintro ⟨rfl,rfl⟩
    exact h
  intro he
  obtain ⟨hj,hr⟩ := costaArticle_mixed_forcing_injective H s hs ha hn α m hm hf hl
    (-(costaWeightedHoleJacobiContinuousOperator H s hs α u)) (-f)
    (costaWeightedSourceBoundaryRobinContinuousOperator H s hs hn α u) g
    (fun v => (h v).symm.trans (he v))
  exact ⟨neg_injective hj,hr⟩

end SteklovLean.Costa
