module

public import SteklovLean.Costa.IndexDeformedNegative
public import SteklovLean.Costa.LocalNormalExtension

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Manifold Topology
open scoped ContDiff Topology Manifold
local notation "E" => CostaChallenge.Space

/-- An injective differential gives a local ambient extension of any smooth
vector field along the patch, via a linear projection to the parameter plane. -/
theorem costaIndex_local_trace_extension
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : H → E) (v : H → V) (z : H)
    (hf : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ F w)
    (hv : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ v w)
    (hi : Function.Injective (fderiv ℝ F z)) :
    ∃ U ∈ 𝓝 (F z), ∃ W : E → V, ContDiffOn ℝ ∞ W U ∧
      ∀ᶠ w in 𝓝 z, W (F w) = v w := by
  obtain ⟨L,hL⟩ := (fderiv ℝ F z).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let P := L.toContinuousLinearMap
  have he : P.comp (fderiv ℝ F z) = (ContinuousLinearEquiv.refl ℝ H).toContinuousLinearMap := by
    ext w
    exact DFunLike.congr_fun hL w
  have hd := P.hasFDerivAt.comp z ((hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt)
  rw [he] at hd
  obtain ⟨A,hA,ho,hz⟩ := mem_nhds_iff.mp (hf.and hv)
  have hc : ContDiffOn ℝ ∞ (P ∘ F) A := fun w hw =>
    (P.contDiff.contDiffAt.comp w (hA hw).1).contDiffWithinAt
  obtain ⟨e,hs,hee,_,hinv⟩ := exists_smooth_inverse_chart
    (ContinuousLinearEquiv.refl ℝ H) A ho hz hc hd
  have hP : P (F z) ∈ e.target := by rw [← show e z = P (F z) from congrFun hee z]; exact e.map_source hs
  have hq : e.symm (P (F z)) = z := by
    rw [← show e z = P (F z) from congrFun hee z,e.left_inv hs]
  let U := {x : E | P x ∈ e.target ∧ e.symm (P x) ∈ A}
  have hu : U ∈ 𝓝 (F z) := by
    have h1 := P.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hP)
    have h2 := ((e.symm.continuousAt hP).comp P.continuous.continuousAt).preimage_mem_nhds
      (ho.mem_nhds (show e.symm (P (F z)) ∈ A by rwa [hq]))
    exact inter_mem h1 h2
  refine ⟨U,hu,v ∘ e.symm ∘ P,?_,?_⟩
  · intro x hx
    exact ((hA hx.2).2.comp x ((hinv.contDiffAt (e.open_target.mem_nhds hx.1)).comp x
      P.contDiff.contDiffAt)).contDiffWithinAt
  · filter_upwards [e.open_source.mem_nhds hs] with w hw
    simp only [Function.comp_apply,← show e w = P (F w) from congrFun hee w,e.left_inv hw]

/-- A trace supported in K only needs local smooth parametrizations at K.
The image-neighborhood condition excludes other sheets there. -/
theorem costaIndex_compact_trace_extension (Y K : Set E)
    (hy : IsClosed Y) (hk : IsCompact K) (hdis : Disjoint K CostaChallenge.UnitSphere)
    (v : E → E) (hz : ∀ y ∈ Y, y ∉ K → v y = 0)
    (hpatch : ∀ x ∈ Y, x ∈ K → ∃ (F : ℂ → E) (z : ℂ), F z = x ∧
      (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ F w) ∧ Function.Injective (fderiv ℝ F z) ∧
      (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (v ∘ F) w) ∧
      ∀ U ∈ 𝓝 z, F '' U ∈ 𝓝[Y] x) :
    ∃ W : E → E, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧
      (∀ x ∈ CostaChallenge.UnitSphere, W x = 0) ∧ ∀ y ∈ Y, W y = v y := by
  have hlocal : ∀ x ∈ Y, ∃ U ∈ 𝓝 x, ∃ φ : E → E,
      ContDiffOn ℝ ∞ φ U ∧ ∀ y, y ∈ U → y ∈ Y → φ y = v y := by
    intro x hx
    by_cases h : x ∈ K
    · obtain ⟨F,z,rfl,hf,hi,hv,hs⟩ := hpatch x hx h
      obtain ⟨U,hu,W,hw,he⟩ := costaIndex_local_trace_extension F (v ∘ F) z hf hv hi
      obtain ⟨A,ha,ha'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
        (hs {w | W (F w) = (v ∘ F) w} he)
      refine ⟨A ∩ U,inter_mem ha hu,W,hw.mono inter_subset_right,?_⟩
      intro y hya hy'
      obtain ⟨w,hw',rfl⟩ := ha' ⟨hya.1,hy'⟩
      exact hw'
    · exact ⟨Kᶜ,hk.isClosed.isOpen_compl.mem_nhds h,fun _ => 0,contDiffOn_const,
        fun y hya hy' => (hz y hy' hya).symm⟩
  obtain ⟨G,hG,hg⟩ := exists_costaCinf_extension_of_local_extensions Y hy v hlocal
  obtain ⟨R,hR⟩ := hk.isBounded.subset_closedBall (0 : E)
  let D := CostaChallenge.UnitSphere ∪ (Metric.ball (0 : E) (R+1))ᶜ
  have hD : IsClosed D :=
    (isClosed_eq (continuous_norm : Continuous (fun x : E => ‖x‖)) continuous_const).union
      Metric.isOpen_ball.isClosed_compl
  have hd : Disjoint D K := by
    apply Set.disjoint_left.mpr
    intro x hx h
    rcases hx with hx | hx
    · exact Set.disjoint_left.mp hdis h hx
    · exact hx (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hR h)).trans_lt
        (by linarith)))
  obtain ⟨b,hb0,hb1,_⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (I := 𝓘(ℝ,E)) hD hk.isClosed hd (n := (⊤ : ℕ∞))
  refine ⟨fun x => b x • G x,b.contMDiff.contDiff.smul hG.contDiff,?_,?_,?_⟩
  · apply HasCompactSupport.intro (K := Metric.closedBall (0 : E) (R+1))
      (ProperSpace.isCompact_closedBall _ _)
    intro x hx
    simp [hb0 (show x ∈ D from Or.inr fun h => hx (Metric.ball_subset_closedBall h))]
  · intro x hx
    simp [hb0 (show x ∈ D from Or.inl hx)]
  · intro y h
    dsimp only
    rw [hg y h]
    by_cases hy' : y ∈ K
    · simp [hb1 hy']
    · rw [hz y h hy',smul_zero]

theorem costaIndex_cross_smoothAt (x : E × E) :
    ContDiffAt ℝ ∞ (fun p : E × E => costaIndexCross p.1 p.2) x := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · change ContDiffAt ℝ ∞ (fun p : E × E =>
      p.1 1 * p.2 2 - p.1 2 * p.2 1) x
    fun_prop
  · change ContDiffAt ℝ ∞ (fun p : E × E =>
      p.1 2 * p.2 0 - p.1 0 * p.2 2) x
    fun_prop
  · change ContDiffAt ℝ ∞ (fun p : E × E =>
      p.1 0 * p.2 1 - p.1 1 * p.2 0) x
    fun_prop

variable (D : CostaChallenge.CostaBackground)
  (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ) (ε : ℝ)
local notation "F" => costaArticleBackgroundCoverMap D u ε
local notation "N" => costaArticleBackgroundUnitNormal D u ε
local notation "T" => costaArticleBackgroundTangentCross D u ε
local notation "G" => (fun z : ℂ => ε⁻¹ • F z)

theorem costaIndex_article_normal_smooth (z : ℂ) (hf : ContDiffAt ℝ ∞ F z)
    (ht : T z ≠ 0) : ContDiffAt ℝ ∞ N z := by
  have hd := hf.fderiv_right (m := ∞) (by simp)
  have hc : ContDiffAt ℝ ∞ T z := (costaIndex_cross_smoothAt _).comp z
    ((hd.clm_apply (contDiffAt_const (c := (1:ℂ)))).prodMk
      (hd.clm_apply (contDiffAt_const (c := Complex.I))))
  exact ((hc.norm ℝ ht).inv (norm_ne_zero_iff.mpr ht)).smul hc

/-- Smoothness is only needed along the surface. The trace function can
be arbitrary elsewhere. -/
theorem costaIndex_article_trace_extension (hε : ε ≠ 0)
    (Y K : Set E) (hy : IsClosed Y) (hk : IsCompact K)
    (hdis : Disjoint K CostaChallenge.UnitSphere)
    (v : E → E) (hz : ∀ y ∈ Y, y ∉ K → v y = 0)
    (hpatch : ∀ x ∈ Y, x ∈ K → ∃ (z : ℂ) (w : ℂ → ℝ), G z = x ∧
      (∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ F y ∧ ContDiffAt ℝ ∞ w y ∧
        v (G y) = w y • N y) ∧ T z ≠ 0 ∧ ∀ U ∈ 𝓝 z, G '' U ∈ 𝓝[Y] x) :
    ∃ W : E → E, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧
      (∀ x ∈ CostaChallenge.UnitSphere, W x = 0) ∧ ∀ y ∈ Y, W y = v y := by
  apply costaIndex_compact_trace_extension Y K hy hk hdis v hz
  intro x hx h
  obtain ⟨z,w,he,hf,ht,hu⟩ := hpatch x hx h
  refine ⟨G,z,he,hf.mono (fun _ ha => ha.1.const_smul _),?_,?_,hu⟩
  · have hi : Function.Injective (fderiv ℝ F z) := by
      apply ((fderiv ℝ F z).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp
      have hne : ((fderiv ℝ F z).toLinearMap.normDet : ℝ) ≠ 0 := by
        rw [costaIndex_normDet_cross]
        exact norm_ne_zero_iff.mpr ht
      exact_mod_cast hne
    have hd := (hf.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.const_smul ε⁻¹
    change Function.Injective (fderiv ℝ (ε⁻¹ • F) z)
    rw [hd.fderiv]
    exact fun a b hab => hi (smul_right_injective _ (inv_ne_zero hε) hab)
  · have hd := hf.self_of_nhds.1.fderiv_right (m := ∞) (by simp)
    have hc : ContinuousAt T z := continuous_costaIndexCross.continuousAt.comp
      ((hd.continuousAt.clm_apply (continuousAt_const (y := (1:ℂ)))).prodMk_nhds
        (hd.continuousAt.clm_apply (continuousAt_const (y := Complex.I))))
    filter_upwards [hf, eventually_eventually_nhds.mpr hf,hc.eventually_ne ht] with y hy' hn ht'
    exact (hy'.2.1.smul (costaIndex_article_normal_smooth D u ε y hy'.1 ht')).congr_of_eventuallyEq
      (hn.mono fun _ ha => ha.2.2)

local notation "Q" => costaRegularTorusOpen
local notation "J" => 𝓘(ℝ, ℂ)
local notation "X" => (fun q : Q => D.deform (u ε) (Subtype.val q))
local notation "B" => (fun x : E => ε⁻¹ • x)

theorem costaIndex_deformed_negative_of_traces
    (hε : 0 < ε) (S : Set Q) (hS : IsCompact S)
    (L : List (CostaIndexSignedPatch S)) (hl : costaIndexIntegratesCompact S L)
    (hc : ContinuousOn X S) (hi : InjOn X S)
    (hf : ∀ a ∈ L, ∀ z ∈ a.K, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ F y)
    (ht : ∀ a ∈ L, ∀ z ∈ a.K, T z ≠ 0)
    (hm : ∀ a ∈ L, ∀ z ∈ a.K, costaIndexArticleMinimalAt D u ε z)
    {n : ℕ} (v : Fin n → Q → ℝ) (hv : ∀ i, ContMDiff J 𝓘(ℝ, ℝ) ∞ (v i))
    (hgap : ∀ b ∈ Metric.sphere (0 : Fin n → ℝ) 1,
      (L.map (costaIndexSignedEnergy D u ε (fun q => ∑ i, b i * v i q))).sum < 0)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold CostaChallenge.SurfaceModel ∞ M] (Y : CostaChallenge.SurfaceImmersion M)
    (hy : CostaChallenge.IsProperlyEmbeddedExteriorFBMS Y)
    (hr : B '' (X '' S) ⊆ range Y.toFun)
    (hdis : Disjoint (B '' (X '' S)) CostaChallenge.UnitSphere)
    (hsheet : ∀ a ∈ L, ∀ z ∈ a.K, ∀ U ∈ 𝓝 z, G '' U ∈ 𝓝[range Y.toFun] (G z))
    (hmem : ∀ a ∈ L, ∀ z ∈ a.K, ∀ᶠ y in 𝓝 z, G y ∈ range Y.toFun)
    (g : Fin n → E → E)
    (hzero : ∀ i p, Y.toFun p ∉ B '' (X '' S) → g i (Y.toFun p) = 0)
    (he : ∀ i, ∀ a ∈ L, ∀ z ∈ a.K, ∀ᶠ y in 𝓝 z,
      g i (G y) = v i ((chartAt ℂ a.p).symm y) • N y) :
    CostaChallenge.HasNegativeAreaSpace Y n := by
  let K := B '' (X '' S)
  have hk : IsCompact K := (hS.image_of_continuousOn hc).image (by fun_prop)
  have hfield (i : Fin n) : ∃ W : E → E, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧
      (∀ x ∈ CostaChallenge.UnitSphere, W x = 0) ∧ ∀ y ∈ range Y.toFun, W y = g i y := by
    apply costaIndex_article_trace_extension D u ε hε.ne' (range Y.toFun) K
      hy.ambient_isClosedEmbedding.isClosed_range hk hdis (g i)
    · rintro _ ⟨p,rfl⟩
      exact hzero i p
    rintro _ _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
    obtain ⟨a,ha,z,hz,rfl⟩ := hl.cover hq
    have eq : G z = B (X ((chartAt ℂ a.p).symm z)) := by
      simp only [costaArticleBackgroundCoverMap,Function.comp_apply,costaChallenge_projection,
        costa_source_chart_inverse_projection a.p (a.target hz)]
    refine ⟨z,v i ∘ (chartAt ℂ a.p).symm,eq,?_,ht a ha z hz,eq ▸ hsheet a ha z hz⟩
    have hs : ContDiffOn ℝ ∞ (v i ∘ (chartAt ℂ a.p).symm) (chartAt ℂ a.p).target :=
      fun y hy => ((hv i).contMDiffAt.comp y (contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := J) a.p) hy)).contDiffAt.contDiffWithinAt
    filter_upwards [hf a ha z hz,he i a ha z hz,
      (chartAt ℂ a.p).open_target.mem_nhds (a.target hz)] with y hy' he' ht'
    exact ⟨hy',hs.contDiffAt ((chartAt ℂ a.p).open_target.mem_nhds ht'),he'⟩
  choose V hs hvc hsp htr using hfield
  apply costaIndex_deformed_negative_of_fields D u ε hε S hS L hl hc hi
    (fun a ha z hz => (hf a ha z hz).self_of_nhds.of_le (by norm_num)) ht hm
    v (fun i => (hv i).of_le (by norm_num)) hgap Y hy hr V hs hvc hsp
  · intro i p hp
    exact (htr i _ ⟨p,rfl⟩).trans (hzero i p hp)
  intro i a ha z hz
  filter_upwards [hmem a ha z hz,he i a ha z hz] with y hy' he'
  exact (htr i _ hy').trans he'

end SteklovLean.Costa
