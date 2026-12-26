module

public import SteklovLean.Costa.IndexDeformedSeparation
public import SteklovLean.Costa.IndexFiniteFamilyLimit
public import SteklovLean.Costa.IndexInteriorChart
public import SteklovLean.Costa.IndexNormalDescent

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Manifold CostaChallenge
open scoped Topology ContDiff Manifold

theorem costaIndex_relative_sheet (G : ℂ → Space) (z : ℂ)
    (hg : ContDiffAt ℝ 2 G z) (hi : Function.Injective (fderiv ℝ G z))
    (f : Plane → Space) (x : Plane) (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hj : Function.Injective (fderiv ℝ f x)) (hx : G z = f x)
    (S : Set Space) (hs : ∀ U ∈ 𝓝 x, f '' U ∈ 𝓝[S] (f x))
    (hsub : ∀ᶠ w in 𝓝 z, G w ∈ S) :
    ∀ U ∈ 𝓝 z, G '' U ∈ 𝓝[S] (G z) := by
  have h : Tendsto G (𝓝 z) (𝓝[S] (f x)) := by
    rw [← hx]
    exact tendsto_nhdsWithin_iff.mpr ⟨hg.continuousAt,hsub⟩
  obtain ⟨g,h0,hg',hi',he⟩ := costaIndex_sheet_transition f x hf hj G z hg hi hx
    (fun U hu => h.eventually (hs U hu))
  have hr : (fderiv ℝ g z).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp hi'
    simp [Plane,Complex.finrank_real_complex]
  have hm := (hg'.hasStrictFDerivAt (by norm_num)).map_nhds_eq_of_surj hr
  rw [h0] at hm
  intro U hu
  rw [hx]
  have hv : g '' (U ∩ {w | G w = f (g w)}) ∈ 𝓝 x := by
    rw [← hm]
    exact image_mem_map (inter_mem hu he)
  apply mem_of_superset (hs _ hv)
  rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
  exact ⟨w,hw.1,hw.2⟩

theorem costaIndex_exterior_relative_sheet
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] (Y : SurfaceImmersion M)
    (hy : IsProperlyEmbeddedExteriorFBMS Y)
    (G : ℂ → Space) (z : ℂ) (hg : ContDiffAt ℝ 2 G z)
    (hi : Function.Injective (fderiv ℝ G z)) (hn : 1 < ‖G z‖)
    (hsub : ∀ᶠ w in 𝓝 z, G w ∈ range Y.toFun) :
    ∀ U ∈ 𝓝 z, G '' U ∈ 𝓝[range Y.toFun] (G z) := by
  obtain ⟨p,hp⟩ := hsub.self_of_nhds
  obtain ⟨ext,_⟩ := hy.1
  have hint : SurfaceModel.IsInteriorPoint p := by
    rw [SurfaceModel.isInteriorPoint_iff_not_isBoundaryPoint, ← ext.unit_sphere_preimage,hp]
    exact hn.ne'
  obtain ⟨c,hc,hpc,hj⟩ := Y.exists_maximalChart_injective_coordinateDerivative p
  have hu := costaIndex_maximalChart_target p c hc hpc hint
  rw [fderivWithin_of_mem_nhds hu] at hj
  let x := c.extend SurfaceModel p
  let f := Y.maximalChartParametrization c
  have he : f x = Y.toFun p := by
    change Y.toFun ((c.extend SurfaceModel).symm ((c.extend SurfaceModel) p)) = _
    rw [(c.extend SurfaceModel).left_inv (by simpa using hpc)]
  apply costaIndex_relative_sheet G z hg hi f x _ hj (he.trans hp).symm _ _ hsub
  · have h := Y.isImmersion.contMDiff.comp_contMDiffOn (contMDiffOn_extend_symm hc)
    rw [OpenPartialHomeomorph.extend_target'] at hu
    filter_upwards [eventually_eventually_nhds.mpr hu] with y hy'
    exact (contMDiffOn_iff_contDiffOn.mp h).contDiffAt hy'
  · intro U hU
    rw [he]
    have hv := (c.continuousAt hpc).tendsto
    have ht : Tendsto (c.extend SurfaceModel) (𝓝 p) (𝓝 x) :=
      SurfaceModel.continuous.continuousAt.tendsto.comp hv
    apply mem_of_superset (hy.ambient_isClosedEmbedding.isEmbedding.isInducing.image_mem_nhdsWithin
      (inter_mem (c.open_source.mem_nhds hpc) (ht.eventually hU)))
    rintro _ ⟨q,hq,rfl⟩
    refine ⟨c.extend SurfaceModel q,hq.2,?_⟩
    change Y.toFun ((c.extend SurfaceModel).symm ((c.extend SurfaceModel) q)) = _
    rw [(c.extend SurfaceModel).left_inv (by simpa using hq.1)]

local notation "Q" => costaRegularTorusOpen
variable (D : CostaChallenge.CostaBackground)
  (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ)
variable {n : ℕ} [NeZero n]

theorem costaIndex_article_negative_of_local_injectivity
    (ha : costaChallengeIsArticleBackground D) (hu : D.SmoothLimit u)
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (hindex : costaCompactNegativeSpace n) :
    ∃ (S : Set Q) (L : List (CostaIndexSignedPatch S)), IsCompact S ∧
      (∀ q ∈ S, (q : CostaParameterTorus) ≠ CostaChallenge.costaSaddle) ∧
      costaIndexIntegratesCompact S L ∧
      ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      (∃ U : Set Q, IsOpen U ∧ S ⊆ U ∧ InjOn (fun q : Q => D.deform (u s) q.val) U) →
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
        [IsManifold CostaChallenge.SurfaceModel ∞ M] (Y : CostaChallenge.SurfaceImmersion M),
      CostaChallenge.IsProperlyEmbeddedExteriorFBMS Y →
      range (fun p => s • Y.toFun p) =
        D.deform (u s) '' {q | q ∈ CostaChallenge.costaRegular ∧ s ≤ ‖D.position q‖} →
      CostaChallenge.HasNegativeAreaSpace Y n := by
  obtain ⟨v,S,L,γ,hv,hk,hsub,hs,hl,hγ,hgap⟩ := costaIndex_deformed_coordinate_gap hindex
  refine ⟨S,L,hk,hs,hl,?_⟩
  filter_upwards [hgap D ha u hu,costaIndex_article_compact_separation D u ha hu hHM S hk hs,
    costaIndex_article_patch_regularity D u ha hu hs L,self_mem_nhdsWithin] with s hg hsep hreg hp
  rintro ⟨U,ho,hsu,hi⟩ M _ _ _ Y hy hr
  have hpos : 0 < s := hp
  let F := costaArticleBackgroundCoverMap D u s
  let X := fun q : Q => D.deform (u s) q.val
  let B := fun x : Space => s⁻¹ • x
  have heq := costaIndex_article_scaled_range D u s hp Y.toFun hr
  have hsub' : B '' (X '' S) ⊆ range Y.toFun := by
    rw [← image_comp]
    exact (image_mono (hsep.1.trans interior_subset)).trans heq.le
  have hd : Disjoint (B '' (X '' S)) UnitSphere := by
    rw [← image_comp]
    apply Set.disjoint_left.mpr
    rintro _ ⟨q,hq,rfl⟩ h
    exact (hsep.2 q hq).ne' h
  have hlocal (a) (ha : a ∈ L) (z) (hz : z ∈ a.K) :
      (∀ᶠ w in 𝓝 z, B (F w) ∈ range Y.toFun) ∧
      (∀ V ∈ 𝓝 z, (B ∘ F) '' V ∈ 𝓝[range Y.toFun] (B (F z))) ∧
      costaIndexArticleMinimalAt D u s z := by
    have hq := a.inside ⟨z,hz,rfl⟩
    have hb := hsep.2 _ hq
    rw [costa_source_chart_inverse_projection a.p (a.target hz), ← costaChallenge_projection] at hb
    have hm : ∀ᶠ w in 𝓝 z, B (F w) ∈ range Y.toFun := by
      let e := chartAt ℂ a.p
      have hz' : z ∈ e.target := a.target hz
      filter_upwards [e.open_target.mem_nhds hz',(e.symm.continuousAt hz').preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp (hsep.1 hq))] with w hw hw'
      apply heq.le
      refine ⟨e.symm w,hw',?_⟩
      simp only [B,Function.comp_apply,F,costaArticleBackgroundCoverMap,costaChallenge_projection,e,
        costa_source_chart_inverse_projection a.p hw]
    obtain ⟨hf,ht⟩ := hreg a ha z hz
    have hin : Function.Injective (fderiv ℝ (B ∘ F) z) := by
      have hi' : Function.Injective (fderiv ℝ F z) := by
        apply ((fderiv ℝ F z).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp
        have hne : ((fderiv ℝ F z).toLinearMap.normDet : ℝ) ≠ 0 := by
          rw [costaIndex_normDet_cross]
          exact norm_ne_zero_iff.mpr ht
        exact_mod_cast hne
      change Function.Injective (fderiv ℝ (s⁻¹ • costaArticleBackgroundCoverMap D u s) z)
      rw [((hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.const_smul s⁻¹).fderiv]
      exact fun a b hab => hi' (smul_right_injective _ (inv_ne_zero hpos.ne') hab)
    have hsheet := costaIndex_exterior_relative_sheet Y hy (B ∘ F) z
      ((hf.self_of_nhds.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).const_smul s⁻¹) hin hb hm
    exact ⟨hm,hsheet,costaIndex_article_trace_of_exterior D u s hp Y hy.1 z hf ht
      hm.self_of_nhds hb hsheet⟩
  choose g hg' he using fun i => costaIndex_article_trace_descends D u s hpos.ne'
    U S ho hsu hi (v i) (hsub i)
  have hc := costaIndex_article_continuous_of_patches D u s S L hl
    (fun a ha z hz => (hreg a ha z hz).1.self_of_nhds.of_le (by norm_num))
  apply costaIndex_deformed_negative_of_traces D u s hp S hk L hl hc (hi.mono hsu)
    (fun a ha z hz => (hreg a ha z hz).1) (fun a ha z hz => (hreg a ha z hz).2)
    (fun a ha z hz => (hlocal a ha z hz).2.2) v hv
    (fun b hb => (hg b hb).trans (neg_lt_zero.mpr hγ)) Y hy hsub' hd _ _ g
  · intro i p hp
    apply hg' i
    rwa [image_comp]
  · intro i a ha z hz
    exact he i a.p z (a.target hz) (a.inside ⟨z,hz,rfl⟩)
  · exact fun a ha z hz => (hlocal a ha z hz).2.1
  · exact fun a ha z hz => (hlocal a ha z hz).1

end SteklovLean.Costa
