module

public import SteklovLean.Costa.ArticleInteriorLocalization

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Manifold
open scoped NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 2000000

theorem costaArticle_holder_extension {X : Type} [MetricSpace X]
    (S : Set X) [CompactSpace S] [Nonempty S] (α : ℝ≥0) (hp : 0 < α) (hl : α ≤ 1)
    (f : C(S,ℝ)) (hf : MemHolder α f) :
    ∃ F : C(X,ℝ), HolderWith (nnHolderNorm α f) α F ∧ ∀ x : S, F x.val = f x := by
  let C := nnHolderNorm α f
  let b (x : X) (y : S) := f y + (C : ℝ) * dist x y.val ^ (α : ℝ)
  have hmin (x : X) : ∃ y : S, ∀ z : S, b x y ≤ b x z := by
    have hc : Continuous (b x) := by unfold b; fun_prop (disch := positivity)
    obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
    exact ⟨y,fun z => hy (mem_univ z)⟩
  choose y hy using hmin
  let F := fun x => b x (y x)
  have hle (x z : X) : F x ≤ F z + C * dist x z ^ (α : ℝ) := by
    refine (hy x (y z)).trans ?_
    have hd := (Real.rpow_le_rpow dist_nonneg (dist_triangle x z (y z).val) α.coe_nonneg).trans
      (Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg α.coe_nonneg (by exact_mod_cast hl))
    unfold F b
    linarith only [mul_le_mul_of_nonneg_left hd C.coe_nonneg]
  have hF : HolderWith C α F := by
    apply compactHolderWith_of_dist_bound
    intro x z
    rw [Real.dist_eq,abs_le]
    have h := hle z x
    rw [dist_comm z x] at h
    constructor <;> linarith only [h,hle x z]
  refine ⟨⟨F,hF.continuous hp⟩,hF,?_⟩
  intro x
  change b x.val (y x.val) = f x
  apply le_antisymm
  · refine (hy _ x).trans ?_
    simp [b,Real.zero_rpow (show (α : ℝ) ≠ 0 by positivity)]
  · have h := hf.holderWith.dist_le x (y x.val)
    rw [Real.dist_eq] at h
    exact (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h))

local notation "T" => CostaParameterTorus
local notation "μ" => costaTorusHaarProbability

theorem costaArticle_mean_correction (s : ℝ) (hs : 0 < s)
    (hne : (costaPhysicalHoleDomain s).Nonempty) (α : ℝ≥0) (hl : α ≤ 1) :
    ∃ b : CostaCompactHolderTarget α,
      (∀ q : CostaPhysicalHoleCarrier s, costaHolderTargetToContinuous α b q.val = 0) ∧
      costaHaarMean (costaHolderTargetToHaarL2 α b) ≠ 0 := by
  let S := costaPhysicalHoleDomain s
  let d : C(T,ℝ) := ⟨fun q => Metric.infDist q S,Metric.continuous_infDist_pt S⟩
  have hd : MemHolder α d := by
    let C : ℝ≥0 := 1 + ‖d‖₊
    have hL : LipschitzWith C d :=
      (Metric.lipschitz_infDist_pt S).weaken (le_add_of_nonneg_right (by positivity))
    exact (compactLipschitz_holderWith d C hL (fun q =>
      (d.norm_coe_le_norm q).trans (by change _ ≤ 1 + ‖d‖; linarith)) α hl).memHolder
  refine ⟨compactHolderOfMemHolder α d hd,fun q => Metric.infDist_zero_of_mem q.property,?_⟩
  change costaHaarMean (costaContinuousToHaarL2 d) ≠ 0
  rw [costaHaarMean_continuous_integral]
  intro hz
  have hae := (integral_eq_zero_iff_of_nonneg (f := ⇑d) (fun _ => Metric.infDist_nonneg)
    (d.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hz
  have he := congrFun (Measure.eq_of_ae_eq hae d.continuous continuous_const)
    (costaTorusProjection omega)
  exact ((costaPhysicalHoleDomain_isClosed s).notMem_iff_infDist_pos hne |>.mp
    (costaPhysicalHoleDomain_saddle_not_mem s hs)).ne' he

theorem costaArticle_physical_poisson (H : HoffmanMeeks1985CostaEmbeddedness)
    (s : ℝ) (hs : 0 < s) (ha : s < costaBoundaryAtlasRadius H)
    (α : ℝ≥0) (hp : 0 < α) (hl : α < 1)
    (f : CostaPhysicalHoleHolderTarget H s α)
    (p : C(T,ℝ)) (hp' : MemHolder α p) :
    ∃ u : costaCompactC2ScalarDomain, MemHolder α (costaCompactC2Hessian u) ∧
      ∀ q : CostaPhysicalHoleCarrier s, costaCompactScalarLaplacian u q.val =
        costaPhysicalHoleHolderTargetToContinuous H s hs α f q -
          costaCompactifiedPotential q.val * p q.val := by
  obtain ⟨q⟩ := costaPhysicalHoleBoundary_nonempty H s hs ha
  let x := costaPhysicalBoundaryToHole s q
  let : Nonempty (CostaPhysicalHoleCarrier s) := ⟨x⟩
  let F := costaPhysicalHoleHolderTargetToContinuous H s hs α f
  have hF : MemHolder α F :=
    scaledLocalHolderSpace_memHolder α _ (costaPhysicalHoleWeight_pos H s hs) f
  obtain ⟨a,ha',he⟩ := costaArticle_holder_extension (costaPhysicalHoleDomain s) α hp hl.le F hF
  let A : CostaCompactHolderTarget α := compactHolderOfMemHolder α a ha'.memHolder
  let P : CostaCompactHolderTarget α := compactHolderOfMemHolder α p hp'
  let r := A - costaHolderPotentialMultiplication α hl.le P
  obtain ⟨b,hb,hb'⟩ := costaArticle_mean_correction s hs ⟨x.val,x.property⟩ α hl.le
  let c := costaHaarMean (costaHolderTargetToHaarL2 α r) /
    costaHaarMean (costaHolderTargetToHaarL2 α b)
  let y := r - c • b
  have hy : ∫ q, costaHolderTargetToContinuous α y q ∂μ = 0 := by
    rw [← costaHaarMean_continuous_integral]
    change costaHaarMean (costaHolderTargetToHaarL2 α y) = 0
    unfold y
    rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hb',sub_self]
  let v := costaHolderPoissonInverse α hp hl y
  refine ⟨costaHolderSourceToCompactC2 α v,costaHolderSource_canonicalHessian_memHolder α v,?_⟩
  intro z
  have hv : costaHolderLaplacian α v = y := costaHolderPoissonInverse_solves α hp hl y hy
  rw [← costaHolderLaplacian_actual,hv]
  unfold y r
  rw [map_sub,map_sub,map_smul,ContinuousMap.sub_apply,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,hb,smul_zero,sub_zero,costaHolderPotentialMultiplication_apply]
  exact congrArg (fun t => t - costaCompactifiedPotential z.val * p z.val) (he z)

lemma costaArticle_local_pairing (s : ℝ) (K : Set T) (hi : K ⊆ costaPhysicalHoleDomain s)
    (a b : C(T,ℝ)) (hz : ∀ q ∉ K, a q = 0)
    (v : Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure s))
    (hv : ∀ᵐ q ∂costaPhysicalHoleFlatAreaMeasure s, q.val ∈ K → v q = b q.val) :
    inner ℝ (costaContinuousToHaarL2 a) (costaPhysicalHoleZeroExtension s v) =
      ∫ q, a q * b q ∂μ := by
  let ν := costaPhysicalHoleFlatAreaMeasure s
  let : IsFiniteMeasure ν := costaPhysicalHoleFlatAreaMeasure_isFinite s
  have h : (∫ q, a q * b q ∂μ) =
      ∫ q in costaPhysicalHoleDomain s, a q * b q ∂μ := by
    rw [← integral_indicator (costaPhysicalHoleDomain_isClosed s).measurableSet]
    apply integral_congr_ae
    filter_upwards with q
    by_cases hq : q ∈ costaPhysicalHoleDomain s
    · rw [indicator_of_mem hq]
    rw [indicator_of_notMem hq,hz q (fun h => hq (hi h)),zero_mul]
  have hem := MeasurableEmbedding.subtype_coe (costaPhysicalHoleDomain_isClosed s).measurableSet
  rw [h,← costaPhysicalHoleFlatAreaMeasure_map_subtypeVal,hem.integral_map,
    costaPhysicalHoleZeroExtension_pairing,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv,ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν
    (a.comp (costaCompactTestInclusion s))] with q hq ha
  change costaPhysicalHoleValueL2 s (a.comp (costaCompactTestInclusion s)) q = a q.val at ha
  rw [ha,Real.inner_apply]
  by_cases hk : q.val ∈ K
  · rw [hq hk]
  rw [hz _ hk,zero_mul,zero_mul]

lemma costaArticle_jacobi_zero_outside (u : costaCompactC2ScalarDomain) (q : T) (hq : q ∉ tsupport u.val) :
    costaCompactJacobiContinuousOperator u q = 0 := by
  have hd (v : ℂ) : costaCompactScalarDirectionalDerivative
      (costaCompactScalarDirectionalDerivative u.val v) v q = 0 :=
    image_eq_zero_of_notMem_tsupport (f := costaCompactScalarDirectionalDerivative
      (costaCompactScalarDirectionalDerivative u.val v) v)
      (fun h => hq (costaCompactScalarDirectionalDerivative_tsupport_subset
        (costaCompactC2ContinuousInclusion u) v
        (costaCompactScalarDirectionalDerivative_tsupport_subset
          (costaCompactDirectionalDerivativeContinuous u v) v h)))
  change costaCompactScalarLaplacian u q + costaCompactifiedPotential q * u.val q = 0
  rw [costaCompactScalarLaplacian_eq_directional_trace,hd,hd,
    image_eq_zero_of_notMem_tsupport hq,mul_zero,add_zero,add_zero]

theorem costaArticle_interior_harmonic_remainder (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
        (α : ℝ≥0), 0 < α → α < 1 → ∀ (m : ℝ) (hm : 0 < m)
        (hf : ∀ q : CostaPhysicalHoleBoundary s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular H s ha q)))
        (f : CostaPhysicalHoleHolderTarget H s α) (g : C(CostaPhysicalHoleBoundary s,ℝ))
        (U : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α),
      let V := costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α
      let F := costaPhysicalHoleHolderTargetToContinuous H s hs α f
      (∀ v, inner ℝ U v - (costaCompactifiedPotentialSup + 1) * inner ℝ (V U) (V v) =
        (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α (-F) g).fromCompletion v) →
      ∀ K : Set T, IsCompact K → K ⊆ interior (costaPhysicalHoleDomain s) →
        ∃ (u : costaCompactC2ScalarDomain) (r : C(T,ℝ)), MemHolder α (costaCompactC2Hessian u) ∧
          (∀ᵐ q ∂costaPhysicalHoleFlatAreaMeasure s, q.val ∈ K → V U q = u.val q.val + r q.val) ∧
          ∀ t : costaCompactC2ScalarDomain, MemHolder α (costaCompactC2Hessian t) →
            tsupport t.val ⊆ K → (∫ q, costaCompactScalarLaplacian t q * r q ∂μ) = 0 := by
  let B := costaArticle_interior_holder H
  let J := costaArticle_interior_weak_jacobi H
  refine ⟨min B.choose J.choose,lt_min B.choose_spec.1 J.choose_spec.1,?_⟩
  intro s hs hd ha hn α hp hl m hm hf f g U V F he K hk hi
  obtain ⟨p,hp',hv⟩ := B.choose_spec.2 s hs (lt_min_iff.mp hd).1 ha hn α hl.le m hm hf F g U he K hk hi
  obtain ⟨u,hu,hu'⟩ := costaArticle_physical_poisson H s hs ha α hp hl f p (hp' α hl)
  refine ⟨u,p - costaCompactC2ContinuousInclusion u,hu,?_,?_⟩
  · filter_upwards [hv] with q hq
    intro hK
    rw [hq hK]
    change p q.val = u.val q.val + (p q.val - u.val q.val)
    ring
  intro t ht hts
  have hj := J.choose_spec.2 s hs (lt_min_iff.mp hd).2 ha hn α m hm hf F g U he t ht (hts.trans hi)
  let L := costaCompactLaplacianContinuousOperator
  let A := costaCompactC2ContinuousInclusion
  let P : C(T,ℝ) := ⟨costaCompactifiedPotential,continuous_costaCompactifiedPotential⟩
  let b := L u + P * p
  have hF : ∀ᵐ q ∂costaPhysicalHoleFlatAreaMeasure s, q.val ∈ K →
      costaPhysicalHoleValueL2 s F q = b q.val := by
    let ν := costaPhysicalHoleFlatAreaMeasure s
    let : IsFiniteMeasure ν := costaPhysicalHoleFlatAreaMeasure_isFinite s
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν F] with q hq
    intro _
    refine hq.trans ?_
    change _ = costaCompactScalarLaplacian u q.val + costaCompactifiedPotential q.val * p q.val
    rw [hu',sub_add_cancel]
  have hK := hi.trans interior_subset
  have hR := costaArticle_local_pairing s K hK (A t) b (fun q h => image_eq_zero_of_notMem_tsupport
    (f := t.val) (fun h' => h (hts h'))) _ hF
  have hL := costaArticle_local_pairing s K hK (costaCompactJacobiContinuousOperator t) p
    (fun q h => costaArticle_jacobi_zero_outside t q (fun h' => h (hts h'))) _ hv
  have hdiff := sub_eq_zero.mpr (hL.symm.trans (hj.trans hR))
  have hint (a b : C(T,ℝ)) : Integrable (fun q => a q * b q) μ :=
    (a.continuous.mul b.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ q, L t q * (p q - A u q) ∂μ) = 0
  simp only [mul_sub]
  rw [integral_sub (hint _ _) (hint _ _)]
  have hsym : (∫ q, L t q * A u q ∂μ) = ∫ q, A t q * L u q ∂μ :=
    integral_costaCompactScalarLaplacian_symmetric t u
  rw [hsym,← integral_sub (hint _ _) (hint _ _)]
  rw [← integral_sub (hint _ _) (hint _ _)] at hdiff
  refine Eq.trans (integral_congr_ae ?_) hdiff
  filter_upwards with q
  change L t q * p q - A t q * L u q = (L t q + P q * A t q) * p q - A t q * (L u q + P q * p q)
  ring
end SteklovLean.Costa
