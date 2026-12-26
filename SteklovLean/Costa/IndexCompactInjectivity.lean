module

public import SteklovLean.Costa.IndexRelativeSheet

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Manifold CostaChallenge Metric
open scoped Topology ContDiff
local notation "Q" => costaRegularTorusOpen
variable (D : CostaBackground) (u : ℝ → CostaSquareTorus → ℝ)
local notation "P" => costaBackgroundPositionCoverMap D
local notation "F" => costaArticleBackgroundCoverMap D u
local notation "X" => (fun (s : ℝ) (q : Q) => D.deform (u s) (Subtype.val q))

theorem costaIndex_cover_injective_near
    (ha : costaChallengeIsArticleBackground D) (hu : D.SmoothLimit u)
    (z : ℂ) (hz : costaSquareProjection z ∈ costaRegular)
    (hs : costaSquareProjection z ≠ costaSaddle) :
    ∃ V ∈ 𝓝 z, ∀ᶠ s : ℝ in 𝓝[>] 0, InjOn (F s) V := by
  have hi := costaBackgroundPositionCoverMap_fderiv_injective D ha z hz hs
  let A := fderiv ℝ P z
  obtain ⟨L,hL⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let B := L.toContinuousLinearMap
  let δ := 1 / (4 * (‖B‖ + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hc : Continuous costaSquareProjection := QuotientAddGroup.continuous_mk
  have ho : IsOpen (costaSquareProjection ⁻¹' costaRegular) := by
    apply IsOpen.preimage hc
    rw [costaChallenge_regular]
    exact isOpen_costaRegularTorusDomain
  have hd : ContDiffAt ℝ ∞ P z := (D.position_smooth z hz).contDiffAt (ho.mem_nhds hz)
  have hn := (hd.continuousAt_fderiv (by simp)).preimage_mem_nhds (ball_mem_nhds A hδ)
  have hw : {w | costaSquareProjection w ∈ costaRegular ∧
      costaSquareProjection w ≠ costaSaddle} ∈ 𝓝 z :=
    inter_mem (ho.mem_nhds hz) ((isOpen_ne_fun (show Continuous costaTorusProjection from
      QuotientAddGroup.continuous_mk) (continuous_const (y := (costaSaddle : CostaParameterTorus)))).mem_nhds hs)
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hw hn)
  refine ⟨closedBall z r,closedBall_mem_nhds z hr,?_⟩
  filter_upwards [costaBackground_smoothLimit_C2_eventually D u hu _ (isCompact_closedBall z r)
    (hr'.trans inter_subset_left) δ hδ] with s h
  have hb (w) (hw : w ∈ closedBall z r) : ‖fderiv ℝ (F s) w - A‖ ≤ δ + δ := by
    apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ P w) _)
    refine add_le_add ?_ (le_of_lt (show ‖fderiv ℝ P w - A‖ < δ by
      rw [← dist_eq_norm]; exact (hr' hw).2))
    apply ContinuousLinearMap.opNorm_le_bound _ hδ.le
    intro v
    have he := (iteratedFDeriv ℝ 1 (F s) w - iteratedFDeriv ℝ 1 P w).le_opNorm ![v]
    simp only [iteratedFDeriv_one_apply, sub_apply, Matrix.cons_val_zero, Fin.prod_univ_one] at he
    exact he.trans (mul_le_mul_of_nonneg_right (h.2 w hw 1 (by decide)).le (norm_nonneg _))
  intro x hx y hy he
  have hm := (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le'
    (fun w hw => (h.1 w hw).differentiableAt (by simp)) hb hx hy
  rw [he,sub_self,zero_sub,norm_neg] at hm
  have hl : B (A (y-x)) = y-x := DFunLike.congr_fun hL _
  have hh := B.le_opNorm (A (y-x))
  rw [hl] at hh
  by_contra hne
  have hxy := norm_sub_pos_iff.mpr (Ne.symm hne)
  have hlt : ‖B‖ * (δ + δ) < 1 := by
    unfold δ
    field_simp
    linarith [norm_nonneg B]
  exact (not_lt_of_ge (hh.trans (mul_le_mul_of_nonneg_left hm (norm_nonneg B))))
    (by rw [← mul_assoc]; exact mul_lt_of_lt_one_left hxy hlt)

theorem costaIndex_quotient_injective_near
    (ha : costaChallengeIsArticleBackground D) (hu : D.SmoothLimit u)
    (p : Q) (hp : (p : CostaParameterTorus) ≠ costaSaddle) :
    ∃ V ∈ 𝓝 p, ∀ᶠ s : ℝ in 𝓝[>] 0, InjOn (X s) V := by
  let e := chartAt ℂ p
  have h : p ∈ e.source := mem_chart_source _ _
  have he (q : Q) (hq : q ∈ e.source) : costaSquareProjection (e q) = q.val := by
    rw [costaChallenge_projection, ← costa_source_chart_inverse_projection p (e.map_source hq)]
    exact congrArg Subtype.val (e.left_inv hq)
  obtain ⟨V,hV,hi⟩ := costaIndex_cover_injective_near D u ha hu (e p)
    (by rw [he p h,costaChallenge_regular]; exact p.property) (by rw [he p h]; exact hp)
  refine ⟨e.source ∩ e ⁻¹' V, inter_mem (e.open_source.mem_nhds h)
    ((e.continuousAt h).preimage_mem_nhds hV),?_⟩
  filter_upwards [hi] with s hs x hx y hy hxy
  apply e.injOn hx.1 hy.1
  apply hs hx.2 hy.2
  simp only [costaArticleBackgroundCoverMap,Function.comp_apply,he x hx.1,he y hy.1]
  exact hxy

theorem costaIndex_compact_injective
    (ha : costaChallengeIsArticleBackground D) (hu : D.SmoothLimit u)
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (K : Set Q) (hk : IsCompact K)
    (hs : ∀ p ∈ K, (p : CostaParameterTorus) ≠ costaSaddle) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, InjOn (X s) K := by
  let R := fun q : Q => D.position q.val
  have hc : Continuous R := by
    unfold R
    rw [ha.1]
    exact contMDiff_costaEuclideanTorusMap.continuous
  let T := fun (s : ℝ) (q : Q × Q) =>
    q ∈ K ×ˢ K → X s q.1 = X s q.2 → q.1 = q.2
  have h : ∀ᶠ a in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝ˢ (K ×ˢ K), T a.1 a.2 := by
    rw [(hk.prod hk).prod_nhdsSet_eq_biSup, eventually_iSup]
    rintro ⟨p,q⟩
    rw [eventually_iSup]
    intro hpq
    rw [nhds_prod_eq]
    by_cases he : p = q
    · subst q
      obtain ⟨V,hV,hi⟩ := costaIndex_quotient_injective_near D u ha hu p (hs p hpq.1)
      filter_upwards [prod_mem_prod hi (prod_mem_prod hV hV)] with a ha
      exact fun _ => ha.1 ha.2.1 ha.2.2
    have hn : R p ≠ R q := by
      unfold R
      rw [ha.1]
      exact fun h => he (hHM h)
    let δ := dist (R p) (R q) / 3
    have hδ : 0 < δ := div_pos (dist_pos.mpr hn) (by norm_num)
    have hh : ∀ᶠ b in 𝓝 p ×ˢ 𝓝 q, δ + δ < dist (R b.1) (R b.2) := by
      rw [← nhds_prod_eq]
      apply ((hc.comp continuous_fst).dist (hc.comp continuous_snd)).continuousAt.eventually
        (lt_mem_nhds _)
      change δ + δ < dist (R p) (R q)
      unfold δ
      linarith [dist_pos.mpr hn]
    have hu' := costaIndex_article_compact_uniform D u hu K hk hs δ hδ
    filter_upwards [prod_mem_prod hu' hh] with a ha
    intro hK heq
    have h1 : dist (X a.1 a.2.1) (R a.2.1) < δ := by rw [dist_eq_norm]; exact ha.1 _ hK.1
    have h2 : dist (X a.1 a.2.2) (R a.2.2) < δ := by rw [dist_eq_norm]; exact ha.1 _ hK.2
    rw [heq,dist_comm] at h1
    exact False.elim ((not_lt_of_ge (dist_triangle _ _ _)) (lt_trans (add_lt_add h1 h2) ha.2))
  filter_upwards [h.curry] with s hs x hx y hy hxy
  exact hs.self_of_nhdsSet (x,y) (show (x,y) ∈ K ×ˢ K from ⟨hx,hy⟩) ⟨hx,hy⟩ hxy
variable {n : ℕ} [NeZero n]

theorem costaIndex_article_negative_of_theoremA_data
    (ha : costaChallengeIsArticleBackground D) (hu : D.SmoothLimit u)
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (hindex : costaCompactNegativeSpace n) :
    ∃ (S : Set Q) (L : List (CostaIndexSignedPatch S)), IsCompact S ∧
      (∀ q ∈ S, (q : CostaParameterTorus) ≠ CostaChallenge.costaSaddle) ∧
      costaIndexIntegratesCompact S L ∧
      ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
        [IsManifold CostaChallenge.SurfaceModel ∞ M] (Y : CostaChallenge.SurfaceImmersion M),
      CostaChallenge.IsProperlyEmbeddedExteriorFBMS Y →
      range (fun p => s • Y.toFun p) =
        D.deform (u s) '' {q | q ∈ CostaChallenge.costaRegular ∧ s ≤ ‖D.position q‖} →
      CostaChallenge.HasNegativeAreaSpace Y n := by
  obtain ⟨S,L,hk,hs,hl,hn⟩ := costaIndex_article_negative_of_local_injectivity D u ha hu hHM hindex
  have ho : IsOpen {q : Q | (q : CostaParameterTorus) ≠ costaSaddle} :=
    isOpen_ne_fun continuous_subtype_val continuous_const
  let : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace ℂ Q
  obtain ⟨K,hK,hsub,haway⟩ := exists_compact_between hk ho (fun q hq => hs q hq)
  refine ⟨S,L,hk,hs,hl,?_⟩
  filter_upwards [hn,costaIndex_compact_injective D u ha hu hHM K hK (fun _ h => haway h)]
    with s h hi
  exact h ⟨interior K,isOpen_interior,hsub,hi.mono interior_subset⟩

/-- A negative area space of dimension `n` for every realization of the article range at
small positive scales, from an `n`-dimensional negative space of the Costa surface. -/
theorem costaIndex_negative_area_space
    (ha : costaChallengeIsArticleBackground D) (hu : D.SmoothLimit u)
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (hindex : costaCompactNegativeSpace n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ s ∈ Ioo 0 ε₀,
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
        [IsManifold SurfaceModel ∞ M] (Y : SurfaceImmersion M),
      IsProperlyEmbeddedExteriorFBMS Y →
      range (fun p => s • Y.toFun p) =
        D.deform (u s) '' {q | q ∈ costaRegular ∧ s ≤ ‖D.position q‖} →
      HasNegativeAreaSpace Y n := by
  obtain ⟨_,_,_,_,_,hn⟩ := costaIndex_article_negative_of_theoremA_data D u ha hu hHM hindex
  obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  exact ⟨r,hr,fun s hs M _ _ _ Y hy he => (h hs) M Y hy he⟩


end SteklovLean.Costa
