module

public import SteklovLean.Costa.CappedPhysicalTorus
public import SteklovLean.Costa.ChallengeRadialCurve
public import SteklovLean.Costa.EndConfigurationAssembly
public import SteklovLean.Costa.HalfSpaceImmersion
public import SteklovLean.Costa.MarkedEndLimit
public import SteklovLean.Costa.MarkedExterior
public import SteklovLean.Costa.MeridianFourthHolderActual

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Filter Manifold
open scoped NNReal Topology ContDiff Manifold
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 100000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- Assemble the Challenge free-boundary data on the original manifold. -/
theorem costaSurfaceModel_exteriorFBMS
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] (X : M → Space)
    (hs : ContMDiff SurfaceModel 𝓘(ℝ, Space) ∞ X)
    (hi : ∀ p, Function.Injective (mvfderiv SurfaceModel X p))
    (hemb : Topology.IsClosedEmbedding X)
    (hext : ∀ p, 1 ≤ ‖X p‖)
    (hbound : ∀ p, ‖X p‖ = 1 ↔ SurfaceModel.IsBoundaryPoint p)
    (htrace : ∀ c ∈ IsManifold.maximalAtlas SurfaceModel ∞ M,
      ∀ p ∈ c.source, parametricMeanCurvatureTraceNumerator (X ∘ (c.extend SurfaceModel).symm)
        (c.extend SurfaceModel).target (c.extend SurfaceModel p) = 0)
    (htangent : ∀ p, SurfaceModel.IsBoundaryPoint p → X p ∈ Set.range (mvfderiv SurfaceModel X p))
    (hcomp : ∀ p : M, ∃ q : M, ConnectedComponents.mk q = ConnectedComponents.mk p ∧
      SurfaceModel.IsBoundaryPoint q) :
    ∃ Y : SurfaceImmersion M, Y.toFun = X ∧ IsProperlyEmbeddedExteriorFBMS Y := by
  let Y : SurfaceImmersion M := ⟨X,costaSurfaceModel_isImmersion X hs hi⟩
  have hx : ∀ p, Y.toFun p ∈ Exterior := hext
  have hproper : IsProperMap (exteriorMap Y hx) :=
    isProperMap_of_comp_of_inj (hemb.continuous.subtype_mk hx) continuous_subtype_val
      hemb.isProperMap Subtype.val_injective
  refine ⟨Y,rfl,⟨⟨hx,hproper,hbound⟩,htrace,?_,hcomp⟩,hemb.injective⟩
  intro p hbp
  exact (costaChallenge_freeBoundary_iff_radial Y p hbp ((hbound p).mpr hbp) hext).mpr (htangent p hbp)

/-- Transport the actual three graph charts across the source homeomorphism. -/
theorem costaArticle_immersion_of_endCharts
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] (X : SurfaceImmersion M) (e : M ≃ₜ CostaArticleExteriorDomain ε)
    (hX : X.toFun = costaChallengeWeightedSurface H ε hε α u D ∘ e)
    (hends :
      (∃ Q : ℝ, 0 < Q ∧ ∃ ends : Fin 3 → Set (CostaArticleExteriorDomain ε),
        let f := fun i : Fin 3 => costaUnscaledEndProfile ε
          (costaSolvedEndProfileFamily H ε hε α u i)
        let μ : Fin 3 → ℝ := ![0,-costaCatenoidLogCoefficient / ε,costaCatenoidLogCoefficient / ε]
        (∀ i, IsOpen (ends i)) ∧
        (∀ i j, i ≠ j → Disjoint (ends i) (ends j)) ∧
        (∃ core : Set (CostaArticleExteriorDomain ε), IsCompact core ∧
          ∀ p, p ∉ core ↔ ∃ i, p ∈ ends i) ∧
        (∀ i, ∃ chart : {x : CostaEndPlane | Q < ‖x‖} ≃ₜ ends i,
          ∀ x, costaChallengeWeightedSurface H ε hε α u D (chart x).val =
            costaEndGraphPoint (f i) x.val) ∧
        (∃ ζ B : Fin 3 → ℝ, ∀ i, 0 ≤ B i ∧
          ContDiffOn ℝ ∞ (f i) {x | Q < ‖x‖} ∧
          (∀ x : CostaEndPlane, Q ≤ ‖x‖ →
            |f i x - (μ i * Real.log ‖x‖ + ζ i)| ≤ B i / ‖x‖) ∧
          IsMazetMendesRegularEndGraph (f i) (μ i) (ζ i) ∧ CostaGradientVanishes (f i)) )) :
    Nonempty (CostaThreeEndConfiguration X) := by
  obtain ⟨Q,hQ,ends,hopen,hdisj,hcore,hchart,ζ,C',hreg⟩ := hends
  let f : Fin 3 → CostaEndPlane → ℝ := fun i => costaUnscaledEndProfile ε (costaSolvedEndProfileFamily H ε hε α u i)
  let ends' : Fin 3 → Set M := fun i => e ⁻¹' ends i
  have hopen' (i : Fin 3) : IsOpen (ends' i) := (hopen i).preimage e.continuous
  have hdisj' (i j : Fin 3) (hij : i ≠ j) : Disjoint (ends' i) (ends' j) := (hdisj i j hij).preimage e
  have hcore' : ∃ core : Set M, IsCompact core ∧ ∀ p, p ∉ core ↔ ∃ i, p ∈ ends' i := by
    obtain ⟨core,hcompact,hcover⟩ := hcore
    exact ⟨e ⁻¹' core,e.isProperMap.isCompact_preimage hcompact,fun p => hcover (e p)⟩
  have hchart' (i : Fin 3) : ∃ chart : {x : Plane | Q < ‖x‖} ≃ₜ ends' i,
      ∀ x, X.toFun (chart x).val = graphPoint (f i) x.val := by
    obtain ⟨G,hG⟩ := hchart i
    have hsub : ends i ⊆ range e := by simp
    let P : ends' i ≃ₜ ends i := e.isEmbedding.homeomorphOfSubsetRange hsub
    refine ⟨G.trans P.symm,?_⟩
    intro x
    have hp := congrArg Subtype.val (P.apply_symm_apply (G x))
    change e (P.symm (G x)).val = (G x).val at hp
    rw [hX]
    change costaChallengeWeightedSurface H ε hε α u D (e (P.symm (G x)).val) = _
    rw [hp]
    exact hG x
  have hreg' (i : Fin 3) : let μ : Fin 3 → ℝ := ![0,-(costaCatenoidLogCoefficient / ε),costaCatenoidLogCoefficient / ε];
      0 ≤ C' i ∧ ContDiffOn ℝ ∞ (f i) {x | Q < ‖x‖} ∧
      (∀ x : Plane, Q ≤ ‖x‖ → |f i x - (μ i * Real.log ‖x‖ + ζ i)| ≤ C' i / ‖x‖) ∧
      IsMazetMendesRegularEndGraph (f i) (μ i) (ζ i) ∧ CostaGradientVanishes (f i) := by
    simpa [neg_div] using hreg i
  exact costaThreeEndConfiguration_of_graph_charts X Q (costaCatenoidLogCoefficient / ε)
    hQ (div_pos costaCatenoidLogCoefficient_pos hε) ends' f ζ C' hopen' hdisj' hcore' hchart' hreg'

/-- The smooth solved surface realizes the Challenge immersion with the
actual exterior free-boundary conditions and the three regular ends. -/
theorem costaArticle_constructed_exteriorFBMS
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hp : 0 < α) (hl : α < 1)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (he : costaChallengeEquivariantExtension D)
    (N : CostaNoEquivariantKernel) (I : GilbargTrudinger1983InteriorSchauder)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
    ∃ K : CostaGTFlatObliqueControls, K.alpha = α ∧
    ∀ e : CostaSmallParameter (costaUniformSequenceCutoff H), e.val < δ →
      ∃ hr : e.val < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H e.val e.property.1 hr
      letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
      ConnectedSpace (costaRegularExteriorSet e.val) ∧
      (∃ hc : ConnectedSpace (CostaPhysicalHoleCarrier e.val),
        letI := hc
        ∃ A : MarkedCompactificationData (CostaPhysicalHoleCarrier e.val) 3 1,
        ∃ F : costaRegularExteriorSet e.val ≃ₜ A.PuncturedCarrier,
        (∀ i, (A.puncture i).val = costaMarkedPole i) ∧
        (∀ p, (F p).val.val = p.val) ∧
        (∀ p, SurfaceModel.IsBoundaryPoint p ↔ (F p).val ∈ A.boundary) ∧
        Nonempty (A.CappedSpace ≃ₜ CostaParameterTorus) ∧
        ∀ Y : SurfaceImmersion (costaRegularExteriorSet e.val), IsProperlyEmbeddedExteriorFBMS Y →
          ∀ G : CostaThreeEndConfiguration Y, ∃ σ : Fin 3 ≃ Fin 3, ∀ i,
            Tendsto (fun x => (F ((G.ends i).chart x).val).val)
              (comap (fun x : PositiveExteriorBase (G.ends i).R => ‖x.val‖) atTop)
              (𝓝 (A.puncture (σ i)))) ∧
      ∃ u : CostaUniformSequenceSource H K.alpha e, costaArticleXSize H K.alpha e u ≤ M*e.val ∧
      (∀ x : costaCarrierRegularSet e.val,
        costaWeightedHoleJacobiContinuousOperator H e.val e.property.1 K.alpha u.val x.val +
          costaRegularCarrierResidual D H e.val e.property.1 K.alpha u.val x = 0) ∧
      (∀ p ∈ costaRegular, e.val ≤ ‖D.position p‖ →
        |costaChallengeWeightedValue H e.val e.property.1 K.alpha u.val p| ≤
          (2*M)*e.val*min ‖D.position p‖ 1) ∧
      ∃ Y : SurfaceImmersion (costaRegularExteriorSet e.val),
        Y.toFun = costaChallengeWeightedSurface H e.val e.property.1 K.alpha u.val D ∘
          costaRegularExteriorHomeomorph H e.val (hr.trans_le (costaExteriorAtlasRadius_le H)) ∧
        IsProperlyEmbeddedExteriorFBMS Y ∧ IsCostaSymmetric (range Y.toFun) ∧
        Nonempty (CostaThreeEndConfiguration Y) ∧
        range (fun p => e.val • Y.toFun p) =
          D.deform (costaChallengeWeightedValue H e.val e.property.1 K.alpha u.val) ''
            {p | p ∈ costaRegular ∧ e.val ≤ ‖D.position p‖} := by
  obtain ⟨d,hd,hcap⟩ := costaPhysicalHole_capped_torus H
  have hbase := costaArticle_constructed_fourthHeight_C4Holder H α hp hl D ha he N I O
  obtain ⟨δ,M,ρ,hδ,hM,hρ,K,hK,Kp,hKp,B,CS,hCS,hglobal⟩ := hbase
  have hcirc := costaExteriorBoundaryLevel_circle H
  obtain ⟨r,hr,hcircle⟩ := hcirc
  let a := costaExteriorAtlasRadius H
  let b := costaPhysicalHoleFrontierRadius H
  have ha' : 0 < a := costaExteriorAtlasRadius_pos H
  have hb : 0 < b := costaPhysicalHoleFrontierRadius_pos H
  refine ⟨min δ (min a (min b (min r d))),M,by positivity,hM,K,hK,?_⟩
  intro e hsmall
  simp only [lt_min_iff] at hsmall
  obtain ⟨hδ',hea,heb,her,hed⟩ := hsmall
  letI := costaExteriorChartedSpace H e.val e.property.1 hea
  letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hea
  let circle := Classical.choice (hcircle e.val e.property.1 her)
  have hconnected := costaRegularExterior_connectedSpace H e.val e.property.1 hea heb circle
  refine ⟨hea,?_⟩
  refine ⟨hconnected,?_,?_⟩
  · letI := costaPhysicalHoleCarrier_connected H e.val e.property.1 heb hconnected
    exact ⟨inferInstance,costaMarkedExterior H e.val e.property.1 hea heb circle,
      costaMarkedExteriorSource H e.val e.property.1 hea heb circle,
      fun _ => rfl,fun _ => rfl,costaMarkedExterior_boundary_exact H e.val e.property.1 hea heb circle,
      hcap e.val e.property.1 hed (costaMarkedExterior H e.val e.property.1 hea heb circle) rfl,
      fun _ hy G => costaThreeEnds_puncture_equiv _ _ G hy
        (costaMarkedExteriorSource_dense H e.val e.property.1 hea heb circle)⟩
  have hsel := hglobal e hδ' hea
  obtain ⟨u,hu,heq,_,hgeo,hends,_⟩ := hsel
  obtain ⟨hemb,hsym,_,_,_,hsmooth,hinj,hext,hbound,htrace,htangent⟩ := hgeo
  let E := costaRegularExteriorHomeomorph H e.val (hea.trans_le (costaExteriorAtlasRadius_le H))
  let X := costaChallengeWeightedSurface H e.val e.property.1 K.alpha u.val D ∘ E
  have hym := costaSurfaceModel_exteriorFBMS X hsmooth hinj hemb hext hbound
    (fun c hc p hp' => (htrace c hc p hp').1) htangent
    (costaRegularExterior_component_meets_boundary H e.val e.property.1 hea heb)
  obtain ⟨Y,hY,hproper⟩ := hym
  have hn : ‖u.val‖ ≤ M*e.val :=
    ((costaPhysicalHoleWeightedArticleSize_comparison H e.val e.property.1 K.alpha u.val).1).trans hu
  have hscale := costaUniformSequenceParameter_lt_articleScaleRadius H e
  have hbd := costaChallengeWeightedValue_bound H e.val e.property.1 hscale K.alpha u.val D ha hn
  refine ⟨u,hu,heq,hbd,Y,hY,hproper,?_,?_,?_⟩
  · rw [hY]
    exact hsym
  · exact costaArticle_immersion_of_endCharts H D e.val e.property.1 K.alpha u.val Y E hY hends
  · rw [hY,← costaChallengeWeightedSurface_range H e.val e.property.1 hscale K.alpha u.val D ha]
    exact E.surjective.range_comp (fun q => e.val • costaChallengeWeightedSurface H e.val e.property.1 K.alpha u.val D q)

end SteklovLean.Costa
