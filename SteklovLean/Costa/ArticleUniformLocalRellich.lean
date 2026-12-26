module

public import SteklovLean.Costa.ArticleBesselH1MeasureSobolev
public import SteklovLean.Costa.ArticleFiniteLocalCompactness
public import SteklovLean.Costa.ArticleLocalRellich
public import SteklovLean.Costa.ArticleLocalWeakSobolev
public import SteklovLean.Costa.ArticleTorusExtension
public import SteklovLean.WeakDerivativeLimits

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set TemperedDistribution WeakDeriv
open scoped ContDiff NNReal Topology SchwartzMap
set_option maxHeartbeats 2000000

local notation "L" => Lp ℝ 2 (volume : Measure ℂ)
local notation "J" => L × (Fin 2 → L)
local notation "b" => Complex.orthonormalBasisOneI

/-- A common graph for charts of every hole whose interior contains U.
Only the weak derivative identities inside U are imposed. -/
def costaPlaneJetGraph (U : Set ℂ) : Submodule ℝ (J) where
  carrier := {x | ∀ i, HasWeakLineDerivAtOnLocallyL2 volume x.1 (x.2 i) (b i) U}
  zero_mem' := by
    intro i
    refine ⟨?_,fun K _ _ => ⟨(Lp.memLp _).restrict K,(Lp.memLp _).restrict K⟩⟩
    intro φ _ _ _
    change (∫ z, (0 : L) z * _) = - ∫ z, (0 : L) z * φ z
    simp
  add_mem' := by
    intro x y hx hy i
    exact ((hx i).add (hy i)).congr_ae_on
      ((Lp.coeFn_add x.1 y.1).mono fun _ h _ => h.symm)
      ((Lp.coeFn_add (x.2 i) (y.2 i)).mono fun _ h _ => h.symm)
  smul_mem' := by
    intro c x hx i
    exact ((hx i).const_smul c).congr_ae_on
      ((Lp.coeFn_smul c x.1).mono fun _ h _ => h.symm)
      ((Lp.coeFn_smul c (x.2 i)).mono fun _ h _ => h.symm)

theorem costaPlaneJetGraph_closed (U : Set ℂ) :
    IsClosed (costaPlaneJetGraph U : Set (J)) := by
  change IsClosed {x : J | ∀ i, HasWeakLineDerivAtOnLocallyL2 volume x.1 (x.2 i) (b i) U}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  exact (WeakDerivativeLimits.isClosed_weakLineLpGraph volume U (b i)).preimage
    (show Continuous (fun x : J => (x.1,x.2 i)) by fun_prop)

/-- A bounded set in the common graph gives precompact cutoff readings.
The bound depends on the fixed test region and cutoff only. -/
theorem costaPlaneJetGraph_rellich (U : Set ℂ)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hu : tsupport ψ ⊆ U) (B : ℝ) (hB : 0 ≤ B) :
    ∃ A : costaPlaneJetGraph U →L[ℝ] L,
      (∀ x, ⇑(A x) =ᵐ[volume] fun z => ψ z * x.val.1 z) ∧
      TotallyBounded (A '' Metric.closedBall 0 B) := by
  let : CompleteSpace (costaPlaneJetGraph U) := (costaPlaneJetGraph_closed U).completeSpace_coe
  have ht := hψ.continuous.memLp_top_of_hasCompactSupport hc (volume : Measure ℂ)
  let M := (ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure ℂ) ⊤ 2 2 (ht.toLp ψ)
  let A := M.comp ((ContinuousLinearMap.fst ℝ (L) (Fin 2 → L)).comp (costaPlaneJetGraph U).subtypeL)
  have ha (x : costaPlaneJetGraph U) : ⇑(A x) =ᵐ[volume] fun z => ψ z * x.val.1 z := by
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (ht.toLp ψ) x.val.1 (r := 2),
      ht.coeFn_toLp] with z h1 h2
    exact h1.trans (by simp only [h2,ContinuousLinearMap.mul_apply'])
  refine ⟨A,ha,?_⟩
  have hs (x : costaPlaneJetGraph U) : MemSobolev 1 2
      (CompactWeakSchwartz.complexDistribution (Lp.memLp (A x))) := by
    obtain ⟨hf,h⟩ := ArticleLocalWeakSobolev.localCutoff_memSobolev_one b
      (f := ⇑x.val.1) (g := fun i => ⇑(x.val.2 i)) x.property ψ hψ hc hu
    have he : ArticleBesselH1MeasureSobolev.realToComplexLp (A x) =
        hf.ofReal.toLp (fun z => ((ψ z * x.val.1 z : ℝ) : ℂ)) := by
      rw [ArticleBesselH1MeasureSobolev.realToComplexLp_eq_toLp (A x) (Lp.memLp (A x))]
      exact MemLp.toLp_congr _ _ ((ha x).mono fun z hz => congrArg (fun r : ℝ => (r : ℂ)) hz)
    rw [← ArticleBesselH1MeasureSobolev.realToComplexLp_toTemperedDistribution_eq_complexDistribution,
      he]
    exact h
  obtain ⟨T,hT⟩ := ArticleBesselH1MeasureSobolev.exists_continuous_frequencyLift A hs
  let F := T '' Metric.closedBall 0 B
  have hbound : ∀ f ∈ F, ‖f‖ ≤ ‖T‖*B := by
    rintro _ ⟨x,hx,rfl⟩
    exact (T.le_opNorm x).trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall] using hx) (norm_nonneg _))
  have hsup : ∀ f ∈ F, ∀ᵐ z ∂(volume : Measure ℂ), z ∉ tsupport ψ →
      GlobalH1FrequencyMeasure.toSpatialL2 ℂ f z = 0 := by
    rintro _ ⟨x,_,rfl⟩
    rw [hT]
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (@RCLike.ofRealCLM ℂ _) (A x),ha x]
      with z hz hz' ho
    exact hz.trans (by simp [hz',image_eq_zero_of_notMem_tsupport ho])
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict (tsupport ψ)) :=
    isFiniteMeasure_restrict.mpr hc.isCompact.measure_lt_top.ne
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.exists_norm_le
  have htb := ArticleLocalRellich.totallyBounded_toSpatialL2_of_supportedBounded
    hc.isCompact.measurableSet (le_max_right R 0) (fun z hz => (hR z hz).trans (le_max_left _ _))
    F _ (by positivity) hbound hsup
  let P := Complex.reCLM.compLpL 2 (volume : Measure ℂ)
  apply (htb.image P.uniformContinuous).subset
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,?_⟩
  rw [hT]
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.reCLM
    (ArticleBesselH1MeasureSobolev.realToComplexLp (A x)),
    ContinuousLinearMap.coeFn_compLpL (@RCLike.ofRealCLM ℂ _) (A x)] with z hz he
  exact hz.trans (congrArg Complex.re he)

lemma completion_contraction {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (h : ‖T‖ ≤ 1) (u : UniformSpace.Completion E) :
    ‖T.fromCompletion u‖ ≤ ‖u‖ := by
  refine UniformSpace.Completion.denseRange_coe.induction_on u
    (isClosed_le T.fromCompletion.continuous.norm continuous_norm) ?_
  intro x
  rw [ContinuousLinearMap.fromCompletion_apply_coe,UniformSpace.Completion.norm_coe]
  exact (T.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) h)

lemma chart_contract (s : ℝ) (c : ℂ)
    (u : Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure s)) :
    ∃ v : L, ⇑v =ᵐ[volume] costaPhysicalHoleInteriorChartCarrierPullback s c u ∧ ‖v‖ ≤ ‖u‖ := by
  let A := costaPhysicalHoleLocalChartLiftDomain s c
  let f := costaPhysicalHoleInteriorChartCarrierPullback s c u
  have hm : MeasurableSet A := measurableSet_ball.inter
    (costaPhysicalHoleInteriorLift_isOpen s).measurableSet
  have h : MemLp (A.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr (costaPhysicalHoleInteriorChart_carrier_memLp_ambient_pullback s c u)
  refine ⟨h.toLp _,h.coeFn_toLp.trans ?_,?_⟩
  · filter_upwards with z
    by_cases hz : z ∈ A
    · exact indicator_of_mem hz _
    rw [indicator_of_notMem hz]
    unfold costaPhysicalHoleInteriorChartCarrierPullback
    split <;> first | rfl | contradiction
  rw [Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet,Lp.norm_def]
  unfold f
  rw [costaPhysicalHoleInteriorChartCarrierPullback_eLpNorm_eq]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_restrict_le _ _ _ _)

theorem costaArticle_common_jet
    (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
    (α : ℝ≥0) (c : ℂ) (U : Set ℂ) (hu : U ⊆ costaPhysicalHoleLocalChartLiftDomain s c)
    (x : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α) :
    ∃ j : costaPlaneJetGraph U, ‖j‖ ≤ ‖x‖ ∧
      ⇑j.val.1 =ᵐ[volume] costaPhysicalHoleInteriorChartCarrierPullback s c
        (costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α x) := by
  let V := costaArticlePhysicalHoleEnergyValueL2 H s hs ha hn α
  let G := fun i => costaArticlePhysicalHoleEnergyGradientDirectionL2 H s hs ha hn α
    (b i) (Complex.orthonormalBasisOneI.norm_eq_one i)
  have hv : ‖V‖ ≤ 1 := by
    unfold V costaArticlePhysicalHoleEnergyValueL2
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hg (i) : ‖G i‖ ≤ 1 := by
    unfold G costaArticlePhysicalHoleEnergyGradientDirectionL2
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  obtain ⟨v,hev,hv'⟩ := chart_contract s c (V.fromCompletion x)
  choose g heg hg' using fun i => chart_contract s c ((G i).fromCompletion x)
  have hj : (v,g) ∈ costaPlaneJetGraph U := by
    intro i
    have h := costaArticlePhysicalHoleCompleted_localChart_hasWeakGradientDirection H s hs ha hn α
      c (b i) (Complex.orthonormalBasisOneI.norm_eq_one i) x
    exact (h.restrict hu).congr_ae_on (hev.symm.mono fun _ he _ => he)
      ((heg i).symm.mono fun _ he _ => he)
  refine ⟨⟨_,hj⟩,?_,hev⟩
  change ‖(v,g)‖ ≤ ‖x‖
  rw [Prod.norm_def]
  exact max_le (hv'.trans (completion_contraction V hv x))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i =>
      (hg' i).trans (completion_contraction (G i) (hg i) x))

open Metric
local notation "π" => costaTorusProjection

lemma patch_preserving (c : ℂ) (K : Set ℂ) (hk : K ⊆ ball c (1/4))
    (hm : MeasurableSet (π '' K)) :
    MeasurePreserving π (volume.restrict K) (costaTorusHaarProbability.restrict (π '' K)) := by
  have h := costaTorusProjection_measurePreserving_quarter_ball_restrict c hm
  have he : ball c (1/4) ∩ π ⁻¹' (π '' K) = K := by
    ext z
    constructor
    · rintro ⟨hz,w,hw,he⟩
      exact (costaTorusProjection_injOn_quarter_ball c (hk hw) hz he) ▸ hw
    exact fun hz => ⟨hk hz,z,hz,rfl⟩
  rw [he,inter_eq_self_of_subset_right (image_mono hk)] at h
  exact h

theorem patch_value (s : ℝ) (c : ℂ) (K : Set ℂ)
    (hk : K ⊆ costaPhysicalHoleLocalChartLiftDomain s c)
    (hm : MeasurableSet K) (hp : MeasurePreserving π (volume.restrict K)
      (costaTorusHaarProbability.restrict (π '' K)))
    (v : Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure s)) :
    ∀ᵐ z ∂volume.restrict K, costaPhysicalHoleZeroExtension s v (π z) =
      costaPhysicalHoleInteriorChartCarrierPullback s c v z := by
  let P := fun q : CostaParameterTorus => ∀ h : q ∈ costaPhysicalHoleDomain s,
    costaPhysicalHoleZeroExtension s v q = v ⟨q,h⟩
  have h : ∀ᵐ q ∂costaTorusHaarProbability.restrict (costaPhysicalHoleDomain s), P q := by
    rw [← costaPhysicalHoleFlatAreaMeasure_map_subtypeVal,
      (MeasurableEmbedding.subtype_coe (costaPhysicalHoleDomain_isClosed s).measurableSet).ae_map_iff]
    filter_upwards [costaPhysicalHoleZeroExtension_inside s v] with q hq using fun _ => hq
  have hsub : π '' K ⊆ costaPhysicalHoleDomain s := by
    rintro _ ⟨z,hz,rfl⟩
    exact interior_subset (hk hz).2
  have h' := h.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  filter_upwards [hp.quasiMeasurePreserving.ae h',ae_restrict_mem hm] with z hz hzk
  unfold costaPhysicalHoleInteriorChartCarrierPullback
  rw [dite_eq_left (hk hzk)]
  exact hz (interior_subset (hk hzk).2)

/-- One precompact family on a fixed torus patch contains all the
restricted values, uniformly over holes and Hölder exponents. -/
theorem costaArticle_uniform_patch_rellich (H : HoffmanMeeks1985CostaEmbeddedness)
    (c : ℂ) (U K : Set ℂ) (hKU : K ⊆ U) (hU : U ⊆ ball c (1/4))
    (hm : MeasurableSet K) (hp : MeasurableSet (π '' K))
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hu : tsupport ψ ⊆ U) (hone : ∀ z ∈ K, ψ z = 1) (B : ℝ) (hB : 0 ≤ B) :
    ∃ F : Set (Lp ℝ 2 (costaTorusHaarProbability.restrict (π '' K))), TotallyBounded F ∧
      ∀ (s : ℝ) (hs : 0 < s) (ha : s < costaBoundaryAtlasRadius H)
        (hn : s < costaBoundaryNormalRadius H) (α : ℝ≥0),
        U ⊆ costaPhysicalHoleLocalChartLiftDomain s c →
        ∀ x : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α, ‖x‖ ≤ B →
        costaHaarRestriction (π '' K) (costaPhysicalHoleZeroExtension s
          (costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α x)) ∈ F := by
  obtain ⟨A,hA,hT⟩ := costaPlaneJetGraph_rellich U ψ hψ hc hu B hB
  let R : L →L[ℝ] Lp ℝ 2 (volume.restrict K) :=
    LpMeasureRestriction.continuous Measure.restrict_le_self
  have hπ := patch_preserving c K (hKU.trans hU) hp
  let P : Lp ℝ 2 (costaTorusHaarProbability.restrict (π '' K)) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict K) := Lp.compMeasurePreservingₗᵢ ℝ π hπ
  let F := P ⁻¹' (R '' (A '' closedBall 0 B))
  refine ⟨F,totallyBounded_of_distance_preserving_image F P
    (fun x _ y _ => P.isometry.dist_eq x y)
    ((hT.image R.uniformContinuous).subset (image_preimage_subset _ _)),?_⟩
  intro s hs ha hn α hdom x hx
  obtain ⟨j,hj,he⟩ := costaArticle_common_jet H s hs ha hn α c U hdom x
  refine ⟨A j,⟨j,mem_closedBall_zero_iff.mpr (hj.trans hx),rfl⟩,?_⟩
  let v := costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α x
  let w := costaPhysicalHoleZeroExtension s v
  let y := costaHaarRestriction (π '' K) w
  have hr : ⇑(R (A j)) =ᵐ[volume.restrict K] ⇑(A j) :=
    LpMeasureRestriction.continuous_coe_ae (𝕜 := ℝ) Measure.restrict_le_self _
  have hy : ⇑y =ᵐ[costaTorusHaarProbability.restrict (π '' K)] ⇑w :=
    LpMeasureRestriction.continuous_coe_ae (𝕜 := ℝ) Measure.restrict_le_self _
  have hpy : ⇑(P y) =ᵐ[volume.restrict K] (⇑y ∘ π) := Lp.coeFn_compMeasurePreserving y hπ
  change R (A j) = P y
  apply Lp.ext
  filter_upwards [hr,ae_restrict_of_ae (hA j),ae_restrict_of_ae he,ae_restrict_mem hm,
    patch_value s c K (hKU.trans hdom) hm hπ v,hπ.quasiMeasurePreserving.ae_eq_comp hy,hpy]
    with z h1 h2 h3 hz h4 h5 h6
  rw [h1,h2,hone z hz,one_mul]
  exact h3.trans (h4.symm.trans (h5.symm.trans h6.symm))

end SteklovLean.Costa
