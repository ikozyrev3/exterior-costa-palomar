module

public import SteklovLean.Costa.ArticleCorrectedRegularEnds
public import SteklovLean.Costa.ArticleSolvedEndCharts
public import SteklovLean.Costa.ChallengeWeightedSource
public import SteklovLean.Costa.EndGradientActual
public import SteklovLean.Costa.EndGraphDomainCharts
public import SteklovLean.Costa.EndTailArbitraryRadius

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Set Bornology Topology Metric Manifold RealInnerProductSpace
open scoped Topology ContDiff NNReal ComplexConjugate Manifold RealInnerProductSpace
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 500000
set_option linter.style.haveILetI false

theorem costaArticleSolvedProfiles_unscaled_gradientTendsZero_corrected (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1) :
    ∃ s ε₀ : ℝ, 0 < s ∧ 0 < ε₀ ∧ ∀ ε (hε : 0 < ε), ε < ε₀ →
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α), ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      CostaGradientVanishes (costaUnscaledEndProfile ε (costaSolvedPlanarEndProfile H ε hε α u)) ∧
      CostaGradientVanishes (costaUnscaledEndProfile ε (costaSolvedLowerEndProfile H ε hε α u)) ∧
      CostaGradientVanishes (costaUnscaledEndProfile ε (costaSolvedUpperEndProfile H ε hε α u)) := by
  obtain ⟨s,e₁,hs,he₁,hregular⟩ := costaArticleSolvedProfiles_mazetMendes_regular_corrected D ha H O α hα hα1
  obtain ⟨e₂,he₂,hgrad⟩ := costaArticleEndProfiles_gradientTendsZero H
  refine ⟨s,min e₁ e₂,hs,lt_min he₁ he₂,?_⟩
  intro ε hε hsmall u hu he
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hsmall
  obtain ⟨⟨_,hp⟩,⟨_,hl⟩,⟨_,hu'⟩⟩ := hregular ε hε h₁ u hu he
  obtain ⟨gp,gl,gu⟩ := hgrad ε hε h₂ α u
  obtain ⟨rp,_,_,_,hsp,_⟩ := hp.1
  obtain ⟨rl,_,_,_,hsl,_⟩ := hl.1
  obtain ⟨ru,_,_,_,hsu,_⟩ := hu'.1
  exact ⟨gp.unscale hε ⟨rp,hsp⟩,gl.unscale hε ⟨rl,hsl⟩,gu.unscale hε ⟨ru,hsu⟩⟩


theorem costaArticleSolvedSurface_disjoint_regular_tails_above_corrected (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1) (C : ℝ) (hC : 0 < C) :
    ∃ s ε₀ : ℝ, 0 < s ∧ 0 < ε₀ ∧ ∀ ε (hε : 0 < ε), ε < ε₀ →
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α), ‖u‖ < s → ‖u‖ ≤ C*ε →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ B : ℝ, (∃ T : ℝ, 0 < T ∧ B < T ∧ ∃ K : Set CostaAmbient, IsCompact K ∧
        K ⊆ range (fun q => ε • costaChallengeWeightedSurface H ε hε α u D q) ∧
        range (fun q => ε • costaChallengeWeightedSurface H ε hε α u D q) \ K =
          (costaEndGraphPoint (costaSolvedPlanarEndProfile H ε hε α u) '' {x | T < ‖x‖}) ∪
          (costaEndGraphPoint (costaSolvedLowerEndProfile H ε hε α u) '' {x | T < ‖x‖}) ∪
          (costaEndGraphPoint (costaSolvedUpperEndProfile H ε hε α u) '' {x | T < ‖x‖}) ∧
        ContDiffOn ℝ ∞ (costaSolvedPlanarEndProfile H ε hε α u) {x | T < ‖x‖} ∧
        ContDiffOn ℝ ∞ (costaSolvedLowerEndProfile H ε hε α u) {x | T < ‖x‖} ∧
        ContDiffOn ℝ ∞ (costaSolvedUpperEndProfile H ε hε α u) {x | T < ‖x‖} ∧
        costaArticleWeightedSourceEndGraphsDisjointOn H ε hε α u T) ∧
      (∃ ζ, IsMazetMendesRegularEndGraph (costaSolvedPlanarEndProfile H ε hε α u) 0 ζ) ∧
      (∃ ζ, IsMazetMendesRegularEndGraph (costaSolvedLowerEndProfile H ε hε α u) (-costaCatenoidLogCoefficient) ζ) ∧
      (∃ ζ, IsMazetMendesRegularEndGraph (costaSolvedUpperEndProfile H ε hε α u) costaCatenoidLogCoefficient ζ) := by
  obtain ⟨s,δ,hs,hδ,hregular⟩ := costaArticleSolvedProfiles_mazetMendes_regular_corrected D ha H O α hα hα1
  let ε₀ := min δ (min (costaArticleScaleRadius H) (1 / (8*C)))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hδ (lt_min (costaArticleScaleRadius_pos H) (by positivity))
  refine ⟨s,ε₀,hs,hε₀,?_⟩
  intro ε hε hsmall u hu hnorm he B
  obtain ⟨hδ',hscale,hbound⟩ := (lt_min_iff.mp hsmall).imp_right lt_min_iff.mp
  have hreg := hregular ε hε hδ' u hu he
  obtain ⟨⟨ζp,hp⟩,⟨ζl,hl⟩,⟨ζu,hu'⟩⟩ := hreg
  obtain ⟨rp,_,hrp,_,hpSmooth,_⟩ := hp.1
  obtain ⟨rl,_,hrl,_,hlSmooth,_⟩ := hl.1
  obtain ⟨ru,_,hru,_,huSmooth,_⟩ := hu'.1
  have hspeed (q : costaRegularTorusOpen) : (1/2:ℝ) ≤ inner ℝ
      (costaArticleCutoffField D.radius D.outerRadius D.normalExtension costaArticleEndLabel
        (costaEuclideanTorusMap q)) (costaUnitNormal q) := by
    have h := D.theta_bound q.val (by rw [costaChallenge_regular]; exact q.property)
    obtain ⟨hp,hn,_,_,_,hf,_,hθ⟩ := ha
    rw [hθ,hp,hn,hf] at h
    exact h
  obtain ⟨T,hT,hBT,K,hK,hKV,hcomp,hPs,hLs,hUs,hsep⟩ := costaArticleWeightedSourceFlow_disjoint_end_complement_above
    H ε hε hscale α u C hC hbound hnorm D.radius D.outerRadius D.radius_pos D.radius_gap
    D.normalExtension D.normalExtension_smooth hspeed B ⟨rp,hrp,hpSmooth⟩ ⟨rl,hrl,hlSmooth⟩ ⟨ru,hru,huSmooth⟩
  have hflow : (fun q => ε • costaChallengeWeightedSurface H ε hε α u D q) =
      costaArticleWeightedSourceActualFlowMap H ε hε hscale α u D.radius D.outerRadius
        D.radius_pos D.radius_gap D.normalExtension D.normalExtension_smooth := by
    funext q
    change ε • (ε⁻¹ • D.deform (costaChallengeWeightedValue H ε hε α u) q.val.val) = _
    rw [smul_inv_smul₀ hε.ne',costaChallengeWeightedValue_flow H ε hε hscale α u D ha q]
  refine ⟨⟨T,hT,hBT,K,hK,?_,?_,hPs,hLs,hUs,hsep⟩,⟨ζp,hp⟩,⟨ζl,hl⟩,⟨ζu,hu'⟩⟩
  · rw [hflow]; exact hKV
  · rw [hflow]; exact hcomp


/-- The actual unscaled graph charts may be chosen with one common radius
that also supports the regular-end estimates and vanishing gradients. -/

theorem costaArticleSolvedSurface_compatible_regular_end_charts_corrected (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1) (C : ℝ) (hC : 0 < C) :
    ∃ s ε₀ : ℝ, 0 < s ∧ 0 < ε₀ ∧ ∀ ε (hε : 0 < ε), ε < ε₀ →
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α), ‖u‖ < s → ‖u‖ ≤ C*ε →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∃ Q : ℝ, 0 < Q ∧ ∃ ends : Fin 3 → Set (CostaArticleExteriorDomain ε),
        let f := fun i : Fin 3 => costaUnscaledEndProfile ε (costaSolvedEndProfileFamily H ε hε α u i)
        let μ : Fin 3 → ℝ := ![0,-costaCatenoidLogCoefficient / ε,costaCatenoidLogCoefficient / ε]
        (∀ i, IsOpen (ends i)) ∧
        (∀ i j, i ≠ j → Disjoint (ends i) (ends j)) ∧
        (∃ core : Set (CostaArticleExteriorDomain ε), IsCompact core ∧
          ∀ p, p ∉ core ↔ ∃ i, p ∈ ends i) ∧
        (∀ i, ∃ chart : {x : CostaEndPlane | Q < ‖x‖} ≃ₜ ends i,
          ∀ x, costaChallengeWeightedSurface H ε hε α u D (chart x).val = costaEndGraphPoint (f i) x.val) ∧
        (∃ ζ M : Fin 3 → ℝ, ∀ i, 0 ≤ M i ∧
          ContDiffOn ℝ ∞ (f i) {x | Q < ‖x‖} ∧
          (∀ x : CostaEndPlane, Q ≤ ‖x‖ →
            |f i x - (μ i * Real.log ‖x‖ + ζ i)| ≤ M i / ‖x‖) ∧
          IsMazetMendesRegularEndGraph (f i) (μ i) (ζ i) ∧ CostaGradientVanishes (f i)) := by
  obtain ⟨s₁,e₁,hs₁,he₁,htails⟩ := costaArticleSolvedSurface_disjoint_regular_tails_above_corrected D ha H O α hα hα1 C hC
  obtain ⟨s₂,e₂,hs₂,he₂,hreg⟩ := costaArticleSolvedProfiles_unscaled_regular_corrected D ha H O α hα hα1
  obtain ⟨s₃,e₃,hs₃,he₃,hgrad⟩ := costaArticleSolvedProfiles_unscaled_gradientTendsZero_corrected D ha H O α hα hα1
  obtain ⟨e₄,he₄,_,hemb⟩ := costaChallengeWeightedSurface_embedding H D ha C hC
  refine ⟨min s₁ (min s₂ s₃), min e₁ (min e₂ (min e₃ e₄)),
    lt_min hs₁ (lt_min hs₂ hs₃),lt_min he₁ (lt_min he₂ (lt_min he₃ he₄)),?_⟩
  intro ε hε he u hu hnorm heq
  obtain ⟨he₁',he₂',he₃',he₄'⟩ := (lt_min_iff.mp he).imp_right (fun h => (lt_min_iff.mp h).imp_right lt_min_iff.mp)
  obtain ⟨hu₁,hu₂,hu₃⟩ := (lt_min_iff.mp hu).imp_right lt_min_iff.mp
  obtain ⟨⟨ζp,hp⟩,⟨ζl,hl⟩,⟨ζu,hu'⟩,_,_⟩ := hreg ε hε he₂' u hu₂ heq
  obtain ⟨rp,mp,hrp,hmp,hsp,hbp⟩ := hp.1
  obtain ⟨rl,ml,hrl,hml,hsl,hbl⟩ := hl.1
  obtain ⟨ru,mu,hru,hmu,hsu,hbu⟩ := hu'.1
  obtain ⟨gp,gl,gu⟩ := hgrad ε hε he₃' u hu₃ heq
  let B := ε * max rp (max rl ru)
  obtain ⟨⟨T,hT,hBT,K,hK,hKV,hcomp,hPs,hLs,hUs,hsep⟩,_,_,_⟩ :=
    htails ε hε he₁' u hu₁ hnorm heq B
  let U : Set CostaEndPlane := {x | T < ‖x‖}
  let g : Fin 3 → CostaEndPlane → CostaAmbient := fun i => costaEndGraphPoint (costaSolvedEndProfileFamily H ε hε α u i)
  let r : CostaAmbient → CostaEndPlane := costaEndPlaneCoordinate.symm ∘ costaArticleAmbientHorizontalPosition
  let X := fun q => ε • costaChallengeWeightedSurface H ε hε α u D q
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hr : Continuous r := by
    apply costaEndPlaneCoordinate.symm.continuous.comp
    unfold costaArticleAmbientHorizontalPosition
    fun_prop
  have hprofiles (i : Fin 3) : ContDiffOn ℝ ∞ (costaSolvedEndProfileFamily H ε hε α u i) U := by
    fin_cases i <;> assumption
  have hg : ∀ i, ContinuousOn (g i) U := fun i => costaEndGraphPoint_continuousOn _ U (hprofiles i).continuousOn
  have hleft : ∀ i x, x ∈ U → r (g i x) = x := by
    intro i x hx
    exact costaEndGraphPoint_horizontal_readout _ x
  have hsub : U ⊆ {x : CostaEndPlane | T ≤ ‖x‖} := fun _ hx => (show T < ‖_‖ from hx).le
  have hdisj (i j : Fin 3) (hij : i ≠ j) : Disjoint (g i '' U) (g j '' U) := by
    rcases hsep with ⟨hPL,hPU,hLU⟩
    have hPL := hPL.mono (image_mono hsub) (image_mono hsub)
    have hPU := hPU.mono (image_mono hsub) (image_mono hsub)
    have hLU := hLU.mono (image_mono hsub) (image_mono hsub)
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hPL
    · exact hPU
    · exact hPL.symm
    · exact (hij rfl).elim
    · exact hLU
    · exact hPU.symm
    · exact hLU.symm
    · exact (hij rfl).elim
  have hc : range X \ K = ⋃ i, g i '' U := by
    rw [hcomp]
    ext y
    constructor
    · rintro ((⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩) | ⟨x,hx,rfl⟩)
      · exact mem_iUnion.mpr ⟨0,x,hx,rfl⟩
      · exact mem_iUnion.mpr ⟨1,x,hx,rfl⟩
      · exact mem_iUnion.mpr ⟨2,x,hx,rfl⟩
    · intro hy
      obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
      fin_cases i
      · exact Or.inl (Or.inl ⟨x,hx,rfl⟩)
      · exact Or.inl (Or.inr ⟨x,hx,rfl⟩)
      · exact Or.inr ⟨x,hx,rfl⟩
  have hY := (hemb ε hε he₄' α u hnorm).1
  let E : CostaAmbient ≃ₜ CostaAmbient := Homeomorph.smulOfNeZero ε hε.ne'
  have hX : IsClosedEmbedding X := E.isClosedEmbedding.comp hY
  obtain ⟨hopen,hpair,hcore,hcharts⟩ := costaFiniteGraphs_pullbackCharts X hX K hK U hU g r hr hg hleft hdisj hc
  let ends : Fin 3 → Set (CostaArticleExteriorDomain ε) := fun i => X ⁻¹' (g i '' U)
  let f : Fin 3 → CostaEndPlane → ℝ := fun i => costaUnscaledEndProfile ε (costaSolvedEndProfileFamily H ε hε α u i)
  let μ : Fin 3 → ℝ := ![0,-costaCatenoidLogCoefficient / ε,costaCatenoidLogCoefficient / ε]
  have hQ : 0 < T / ε := div_pos hT hε
  have hB : max rp (max rl ru) < T / ε := (lt_div_iff₀ hε).mpr (by simpa [B,mul_comm] using hBT)
  have hqP : rp ≤ T / ε := (le_max_left _ _).trans hB.le
  have hqL : rl ≤ T / ε := ((le_max_left _ _).trans (le_max_right _ _)).trans hB.le
  have hqU : ru ≤ T / ε := ((le_max_right _ _).trans (le_max_right _ _)).trans hB.le
  refine ⟨T / ε,hQ,ends,hopen,hpair,hcore,?_,?_,⟩
  · intro i
    obtain ⟨chart,hchart⟩ := hcharts i
    exact costaEndChart_unscale _ ε T hε _ _ chart hchart
  · refine ⟨![ζp,ζl,ζu],![mp,ml,mu],?_⟩
    intro i
    fin_cases i
    · refine ⟨hmp,?_,fun x hx => hbp x (hqP.trans hx),hp,gp⟩
      exact costaUnscaledEndProfile_contDiffOn ε T hε _ hPs
    · refine ⟨hml,?_,fun x hx => hbl x (hqL.trans hx),hl,gl⟩
      exact costaUnscaledEndProfile_contDiffOn ε T hε _ hLs
    · refine ⟨hmu,?_,fun x hx => hbu x (hqU.trans hx),hu',gu⟩
      exact costaUnscaledEndProfile_contDiffOn ε T hε _ hUs


end SteklovLean.Costa
