module

public import SteklovLean.Costa.ArticleSolvedEndExhaustion
public import SteklovLean.Costa.ArticleWeightedSourceFlowInjectivity

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Set Topology Metric
open scoped Topology ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 16000000

/-- The same exact exhaustion with an arbitrary prescribed lower tail radius. -/
theorem costaArticleWeightedSourceFlow_exact_end_exhaustion_above
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius H) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (C : ℝ) (hC : 0 < C) (hεsmall : ε < 1 / (8*C)) (hnorm : ‖u‖ ≤ C*ε) (Smin : ℝ)
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3*ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient) (hF : ContDiff ℝ ∞ normalExtension)
    (hspeed : ∀ q : costaRegularTorusOpen, (1/2:ℝ) ≤ inner ℝ
      (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel (costaEuclideanTorusMap q))
      (costaUnitNormal q)) :
    ∃ S : ℝ, 0 < S ∧ Smin ≤ S ∧ ∃ K : Set CostaAmbient, IsCompact K ∧
      Set.range (costaArticleWeightedSourceActualFlowMap H ε hε hεscale α u ρ R hρ hgap normalExtension hF) =
        K ∪ costaSolvedEndGraphUnion H ε hε α u S ∧
      costaArticleWeightedSourceEndGraphsDisjointOn H ε hε α u S := by
  obtain ⟨T,hT,hflow,D,hD,hdisjoint⟩ :=
    exists_costaArticleWeightedSourceFlow_actual_end_graphs H ε hε hεscale α u C hC hεsmall hnorm
      ρ R hρ hgap normalExtension hF hspeed
  let S := max (max T D) Smin
  have hST : T ≤ S := (le_max_left T D).trans (le_max_left _ _)
  have hSD : D ≤ S := (le_max_right T D).trans (le_max_left _ _)
  have hS : 0 < S := lt_of_lt_of_le hT hST
  have hSmin : Smin ≤ S := le_max_right _ _
  obtain ⟨K0,hK0,hrecover⟩ := exists_costa_compact_core_source_recovery S
  let position : CostaArticleExteriorDomain ε → CostaAmbient := fun q => costaEuclideanTorusMap q.val
  let Φ := costaArticleWeightedSourceActualFlowMap H ε hε hεscale α u ρ R hρ hgap normalExtension hF
  let Kbase : Set CostaAmbient := costaEuclideanTorusMap '' K0
  let Kdomain : Set (CostaArticleExteriorDomain ε) := position ⁻¹' Kbase
  let Kout : Set CostaAmbient := Φ '' Kdomain
  have hbase : IsCompact Kbase := hK0.image contMDiff_costaEuclideanTorusMap.continuous
  have hdomain : IsCompact Kdomain := (costaArticleExteriorPosition_isProperMap ε).isCompact_preimage hbase
  have hΦ : Continuous Φ := (costaArticleWeightedSourceFlow_isProper H ε hε hεscale α u
    ρ R hρ hgap normalExtension hF hspeed C hC.le hnorm).continuous
  have hcompact : IsCompact Kout := hdomain.image hΦ
  have hcover : Set.range Φ ⊆ Kout ∪ costaSolvedEndGraphUnion H ε hε α u S := by
    rintro y ⟨q,rfl⟩
    by_cases hq : position q ∈ Kbase
    · exact Or.inl ⟨q,hq,rfl⟩
    · have hq0 : q.val ∉ K0 := by
        intro hq0
        exact hq ⟨q.val,hq0,rfl⟩
      obtain ⟨hlarge,i,hparam,_⟩ := hrecover q.val hq0
      let w := costaTorusHorizontalPosition q.val.val
      have hwT : T ≤ ‖w‖ := hST.trans hlarge
      have hreg : costaEndParameterFamily i w ∈ costaRegularParameters := by
        apply (mem_costaRegularTorusDomain _).mp
        rw [← hparam]
        exact q.val.property
      obtain ⟨qP,qL,qU,hposP,hposL,hposU,hflowP,hflowL,hflowU⟩ := hflow w hwT
      let qEnd : CostaArticleExteriorDomain ε := ![qP,qL,qU] i
      have hposActual : costaEuclideanTorusMap q.val = costaEuclideanCover (costaEndParameterFamily i w) := by
        have hqγ : q.val = ⟨((costaEndParameterFamily i w : ℂ) : CostaParameterTorus),
            (mem_costaRegularTorusDomain _).mpr hreg⟩ := Subtype.ext hparam
        rw [hqγ]
        exact costaEuclideanTorusMap_lift hreg
      have hposEnd : costaEuclideanTorusMap qEnd.val = costaEuclideanCover (costaEndParameterFamily i w) := by
        fin_cases i
        · simpa [qEnd,costaEndParameterFamily] using hposP
        · simpa [qEnd,costaEndParameterFamily] using hposL
        · simpa [qEnd,costaEndParameterFamily] using hposU
      have hqEnd : q = qEnd := Subtype.ext (H (hposActual.trans hposEnd.symm))
      have hx : costaEndPlaneCoordinate.symm w ∈ {x : CostaEndPlane | S ≤ ‖x‖} := by
        change S ≤ ‖costaEndPlaneCoordinate.symm w‖
        rw [costaEndPlaneCoordinate.symm.norm_map]
        exact hlarge
      right
      rw [hqEnd]
      fin_cases i
      · left; left
        refine ⟨costaEndPlaneCoordinate.symm w,hx,?_⟩
        exact hflowP.symm
      · left; right
        refine ⟨costaEndPlaneCoordinate.symm w,hx,?_⟩
        exact hflowL.symm
      · right
        refine ⟨costaEndPlaneCoordinate.symm w,hx,?_⟩
        exact hflowU.symm
  have hgraphs : costaSolvedEndGraphUnion H ε hε α u S ⊆ Set.range Φ := by
    rintro y ((⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩) | ⟨x,hx,rfl⟩)
    all_goals
      have hw : T ≤ ‖costaEndPlaneCoordinate x‖ := by
        rw [costaEndPlaneCoordinate.norm_map]
        exact hST.trans hx
      obtain ⟨qP,qL,qU,_,_,_,hP,hL,hU⟩ := hflow (costaEndPlaneCoordinate x) hw
    · refine ⟨qP,?_⟩
      simp only [costaEndPlaneCoordinate.symm_apply_apply] at hP
      exact hP
    · refine ⟨qL,?_⟩
      simp only [costaEndPlaneCoordinate.symm_apply_apply] at hL
      exact hL
    · refine ⟨qU,?_⟩
      simp only [costaEndPlaneCoordinate.symm_apply_apply] at hU
      exact hU
  have hsubset : {x : CostaEndPlane | S ≤ ‖x‖} ⊆ {x : CostaEndPlane | D ≤ ‖x‖} :=
    fun x hx => hSD.trans hx
  have hdisjointS : costaArticleWeightedSourceEndGraphsDisjointOn H ε hε α u S := by
    rcases hdisjoint with ⟨hPL,hPU,hLU⟩
    exact ⟨hPL.mono (image_mono hsubset) (image_mono hsubset),
      hPU.mono (image_mono hsubset) (image_mono hsubset),
      hLU.mono (image_mono hsubset) (image_mono hsubset)⟩
  refine ⟨S,hS,hSmin,Kout,hcompact,?_,hdisjointS⟩
  apply subset_antisymm hcover
  rintro y (⟨q,_,rfl⟩ | hy)
  · exact ⟨q,rfl⟩
  · exact hgraphs hy


/-- A graph map is continuous wherever its height is continuous. -/
theorem costaEndGraphPoint_continuousOn (f : CostaEndPlane → ℝ) (S : Set CostaEndPlane)
    (hf : ContinuousOn f S) : ContinuousOn (costaEndGraphPoint f) S := by
  unfold costaEndGraphPoint
  fun_prop

/-- The ambient graph's horizontal readout recovers its parameter exactly. -/
theorem costaEndGraphPoint_horizontal_readout (f : CostaEndPlane → ℝ) (x : CostaEndPlane) :
    costaEndPlaneCoordinate.symm (costaArticleAmbientHorizontalPosition (costaEndGraphPoint f x)) = x := by
  have h : costaArticleAmbientHorizontalPosition (costaEndGraphPoint f x) = costaEndPlaneCoordinate x := by rfl
  rw [h,costaEndPlaneCoordinate.symm_apply_apply]


end SteklovLean.Costa
