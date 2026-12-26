module

public import SteklovLean.Costa.ArticleConformalArea

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Filter Metric Manifold
open scoped ContDiff Topology
set_option maxHeartbeats 1500000
set_option linter.style.haveILetI false

local notation "π₀" => costaTorusProjection
local notation "B" => CostaPhysicalHoleBoundary
local notation "R" => costaPhysicalHoleBoundaryRiemannianMeasure

theorem costaArticle_curve_length_map
    (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (ha : s < costaBoundaryAtlasRadius H) (x : B s)
    (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z)
    (hf : ∀ t, π₀ (z t) ∈ frontier (costaPhysicalHoleDomain s))
    (K : Set ℝ) (hk : IsCompact K) :
    letI := costaPhysicalBoundaryChartedSpace H s hs ha
    let p := costaPhysicalHoleFrontierCurve s z hf
    (∀ t, p t ∈ (chartAt ℝ x).source) → InjOn p K →
    MeasurePreserving p ((volume.restrict K).withDensity (fun t => ENNReal.ofReal ‖deriv z t‖))
      ((R H s hs ha).restrict (p '' K)) := by
  letI := costaPhysicalBoundaryChartedSpace H s hs ha
  intro p hsrc hinj
  letI := costaPhysicalBoundary_isManifold H s hs ha
  letI := costaBoundaryFlatRiemannianBundle H s hs ha
  letI := costaBoundaryFlatContinuousRiemannianBundle H s hs ha
  let c := chartAt ℝ x
  let f := fun t => c (p t)
  let ρ := SteklovLean.riemannianChartDensity 𝓘(ℝ, ℝ) costaPhysicalHoleBoundaryVolumeBasis x
  let ν : Measure ℝ := volume.withDensity ρ
  have hp : Continuous p :=
    (isCoveringMap_costaTorusProjection.continuous.comp hz.continuous).subtype_mk hf
  have hc : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    have hq := contMDiffAt_costaPhysicalHoleFrontierCurve H s hs ha z hz hf t
    have hchart : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ c (p t) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, ℝ)) (H := ℝ) (x := x)).contMDiffAt
        (c.open_source.mem_nhds (hsrc t))
    exact contMDiffAt_iff_contDiffAt.mp (hchart.comp t hq)
  have hm := costaPhysicalHoleFrontierCurve_chart_map_speedMeasure H s hs ha z hz hf x K
    hk.measurableSet (fun t _ => hsrc t) hc.continuous.measurable
    (fun t _ => ((hc.differentiable (by simp)) t).hasDerivAt.hasDerivWithinAt)
    (fun a ha b hb h => hinj ha hb (c.injOn (hsrc a) (hsrc b) h))
    ((hc.continuous_deriv (by simp)).abs.measurable.ennreal_ofReal)
  have hm' : Measure.map f ((volume.restrict K).withDensity (fun t => ENNReal.ofReal ‖deriv z t‖))
      = ν.restrict (f '' K) := by
    unfold ν
    rw [restrict_withDensity (hk.image hc.continuous).measurableSet]
    exact hm
  have hchart := costaPhysicalHoleBoundaryRiemannianMeasure_restrict_chart H s hs ha x
  rw [← SteklovLean.chartPullback_eq (I := 𝓘(ℝ, ℝ)) x ν,
    RefIcc.chartPullback_restrict_self] at hchart
  refine ⟨hp.measurable,?_⟩
  ext A hA
  let D := A ∩ (p '' K)
  have hd : MeasurableSet D := hA.inter (hk.image hp).measurableSet
  have hsub : D ⊆ c.source := by
    rintro _ ⟨_,t,_,rfl⟩
    exact hsrc t
  have him : c '' D = extChartAt 𝓘(ℝ, ℝ) x '' D := by
    rw [extChartAt_coe]
    rfl
  have hmeas : MeasurableSet (c '' D) := by
    rw [him]
    exact SteklovLean.measurableSet_extChartAt_image x hd hsub
  have hsub' : c '' D ⊆ f '' K := by
    rintro _ ⟨_,⟨_,t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,rfl⟩
  have hpre : f ⁻¹' (c '' D) ∩ K = p ⁻¹' A ∩ K := by
    ext t
    constructor
    · rintro ⟨⟨y,hy,he⟩,ht⟩
      exact ⟨show p t ∈ A from (c.injOn (hsub hy) (hsrc t) he) ▸ hy.1,ht⟩
    · rintro ⟨hy,ht⟩
      exact ⟨⟨p t,⟨hy,t,ht,rfl⟩,rfl⟩,ht⟩
  have hval := congrArg (fun m : Measure ℝ => m (c '' D)) hm'
  rw [Measure.map_apply hc.continuous.measurable hmeas,Measure.restrict_apply hmeas,
    inter_eq_left.mpr hsub',← restrict_withDensity hk.measurableSet,
    Measure.restrict_apply (hc.continuous.measurable hmeas),hpre,him] at hval
  rw [Measure.map_apply hp.measurable hA,← restrict_withDensity hk.measurableSet,
    Measure.restrict_apply (hp.measurable hA),Measure.restrict_apply hA,hval]
  rw [← SteklovLean.chartPullback_apply x ν hd hsub,← hchart,
    Measure.restrict_apply hd,inter_eq_left.mpr hsub]

section
variable {s : ℝ} {q : B s} (P : CostaArticleConformalPatch s q)

theorem CostaArticleConformalPatch.axis_extension
    (H : HoffmanMeeks1985CostaEmbeddedness) (hs : 0 < s)
    (ha : s < costaBoundaryAtlasRadius H) :
    letI := costaPhysicalBoundaryChartedSpace H s hs ha
    ∃ z : ℝ → ℂ, ContDiff ℝ ∞ z ∧ (∀ᶠ t : ℝ in 𝓝 0, z t = P.e t) ∧
      ∃ hf : ∀ t, π₀ (z t) ∈ frontier (costaPhysicalHoleDomain s),
        ∀ t, costaPhysicalHoleFrontierCurve s z hf t ∈ (chartAt ℝ q).source := by
  letI := costaPhysicalBoundaryChartedSpace H s hs ha
  obtain ⟨U,hU,hUeq⟩ := isOpen_induced_iff.mp (chartAt ℝ q).open_source
  have hq : q.val ∈ U := by
    change q ∈ Subtype.val ⁻¹' U
    rw [hUeq]
    exact mem_chart_source _ _
  have ht : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_ofReal.tendsto 0
  have hc := (P.analytic 0 (mem_closedBall_self P.pos.le)).continuousAt
  have hu := (isCoveringMap_costaTorusProjection.continuous.tendsto (P.e 0)).comp
    (hc.tendsto.comp ht)
  obtain ⟨a,hpos,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (closedBall_mem_nhds (0 : ℝ) P.pos)
      (hu (hU.mem_nhds (show π₀ (P.e 0) ∈ U from P.center.symm ▸ hq))))
  let b : ContDiffBump (0 : ℝ) := ⟨a/2,a,by positivity,by linarith⟩
  let g := fun t : ℝ => b t * t
  have hg (t : ℝ) : g t ∈ closedBall (0 : ℝ) a := by
    by_cases h : a ≤ dist t 0
    · simp [g,b.zero_of_le_dist (show b.rOut ≤ dist t 0 from h),hpos.le]
    · rw [mem_closedBall,Real.dist_eq,sub_zero] at *
      rw [show g t = _ from rfl,abs_mul,abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans (le_of_not_ge h)
  have hr (t : ℝ) : |g t| ≤ P.r := by simpa [mem_closedBall] using (hsub (hg t)).1
  let z := fun t : ℝ => P.e (g t)
  have hz : ContDiff ℝ ∞ z := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    have ha' := P.analytic (g t) (by simpa [mem_closedBall] using hr t)
    exact (ha'.contDiffAt.restrict_scalars ℝ).comp t
      (Complex.ofRealCLM.contDiff.comp (b.contDiff.mul contDiff_id)).contDiffAt
  have hf (t : ℝ) : π₀ (z t) ∈ frontier (costaPhysicalHoleDomain s) := by
    obtain ⟨p,hp,_⟩ := P.axis (g t) (hr t)
    exact hp.symm ▸ p.property
  refine ⟨z,hz,?_,hf,?_⟩
  · filter_upwards [closedBall_mem_nhds (0 : ℝ) b.rIn_pos] with t ht
    simp [z,g,b.one_of_mem_closedBall ht]
  · intro t
    rw [← hUeq]
    exact (hsub (hg t)).2

theorem CostaArticleConformalPatch.length_map
    (H : HoffmanMeeks1985CostaEmbeddedness) (hs : 0 < s)
    (ha : s < costaBoundaryAtlasRadius H) :
    ∃ a : ℝ, 0 < a ∧ a < P.r ∧ ∃ p : ℝ → B s, Continuous p ∧
      (∀ t, |t| ≤ a → (p t).val = π₀ (P.e t)) ∧
      ∀ K : Set ℝ, IsCompact K → K ⊆ closedBall 0 a →
        InjOn p K ∧ MeasurePreserving p ((volume.restrict K).withDensity
          (fun t => ENNReal.ofReal ‖deriv (⇑P.e) t‖)) ((R H s hs ha).restrict (p '' K)) := by
  obtain ⟨z,hz,he,hf,hsrc⟩ := P.axis_extension H hs ha
  let p := costaPhysicalHoleFrontierCurve s z hf
  have hpeq : z =ᶠ[𝓝 0] fun t : ℝ => P.e t := he
  obtain ⟨d,hd,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hpeq.eventually_nhds
  let a := min d (P.r / 2)
  have hpos := P.pos
  have hlt : a < P.r := (min_le_right _ _).trans_lt (by linarith)
  have hz' (t : ℝ) (ht : t ∈ closedBall (0 : ℝ) a) :
      z =ᶠ[𝓝 t] fun u : ℝ => P.e u := hsub (closedBall_subset_closedBall (min_le_left _ _) ht)
  have hr (t : ℝ) (ht : t ∈ closedBall (0 : ℝ) a) : (t : ℂ) ∈ closedBall 0 P.r := by
    simpa [mem_closedBall] using (closedBall_subset_closedBall hlt.le ht)
  have hp : Continuous p :=
    (isCoveringMap_costaTorusProjection.continuous.comp hz.continuous).subtype_mk hf
  have heq (t : ℝ) (ht : t ∈ closedBall (0 : ℝ) a) : (p t).val = π₀ (P.e t) :=
    congrArg π₀ (hz' t ht).eq_of_nhds
  refine ⟨a,lt_min hd (by positivity),hlt,p,hp,fun t ht => heq t (by simpa [mem_closedBall] using ht),?_⟩
  intro K hk hK
  have hi : InjOn p K := by
    intro t ht u hu h
    have hh := congrArg Subtype.val h
    rw [heq t (hK ht),heq u (hK hu)] at hh
    have ht' := hr t (hK ht)
    have hu' := hr u (hK hu)
    exact Complex.ofReal_injective (P.e.injOn (P.source ht') (P.source hu')
      (costaTorusProjection_injOn_quarter_ball _ (P.small ⟨_,ht',rfl⟩) (P.small ⟨_,hu',rfl⟩) hh))
  refine ⟨hi,?_⟩
  have hweight : (volume.restrict K).withDensity (fun t => ENNReal.ofReal ‖deriv (⇑P.e) t‖) =
      (volume.restrict K).withDensity (fun t => ENNReal.ofReal ‖deriv z t‖) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hk.measurableSet] with t ht
    have hder := (P.analytic _ (hr t (hK ht))).differentiableAt.hasDerivAt.comp_ofReal
    rw [(hder.congr_of_eventuallyEq (hz' t (hK ht))).deriv]
  rw [hweight]
  exact costaArticle_curve_length_map H s hs ha q z hz hf K hk hsrc hi

open scoped NNReal
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

theorem CostaArticleConformalPatch.length_transposition
    (H : HoffmanMeeks1985CostaEmbeddedness) (hs : 0 < s)
    (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H) :
    ∃ a : ℝ, 0 < a ∧ a < P.r ∧ ∃ p : ℝ → B s, Continuous p ∧
      (∀ t, |t| ≤ a → (p t).val = π₀ (P.e t)) ∧
      ∀ (K : Set ℝ), IsCompact K → K ⊆ closedBall 0 a →
      ∀ (Y : Lp ℝ 2 (R H s hs ha)) (g : C(B s,ℝ)) (α : ℝ≥0)
        (u : costaCompactC2ScalarDomain) (hh : MemHolder α (costaCompactC2Hessian u)),
      let E := costaArticlePhysicalHoleShiftedRobinExponential H s hs ha
      let W := (u.val ∘ π₀) ∘ P.e
      let J := fun t : ℝ => ‖deriv (⇑P.e) t‖ * E (p t)
      let b := costaWeightedSourceBoundaryRobinContinuousOperator H s hs hn α
        (costaArticleCompactTest H s hs α u hh)
      (∫ x in p '' K, E x * b x * Y x - E x * g x * u.val x.val ∂R H s hs ha) =
        ∫ t in K, (-fderiv ℝ W t Complex.I + J t * s⁻¹ * W t) * Y (p t) -
          J t * g (p t) * W t := by
  obtain ⟨a,hpos,hlt,p,hp,hval,hm⟩ := P.length_map H hs ha
  refine ⟨a,hpos,hlt,p,hp,hval,?_⟩
  intro K hk hK Y g α u hh E W J b
  obtain ⟨hi,hmap⟩ := hm K hk hK
  let G := fun x => E x * b x * Y x - E x * g x * u.val x.val
  have hd : Measurable (fun t : ℝ => ENNReal.ofReal ‖deriv (⇑P.e) t‖) :=
    ((measurable_deriv (⇑P.e)).comp Complex.measurable_ofReal).norm.ennreal_ofReal
  have hmG : AEStronglyMeasurable G (R H s hs ha) := by
    have h0 : Continuous (fun x : B s => E x * g x * u.val x.val) :=
      (E.continuous.mul g.continuous).mul (u.property.continuous.comp continuous_subtype_val)
    exact (((E.continuous.mul b.continuous).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable Y)).sub h0.aestronglyMeasurable
  have hin := integral_map hmap.measurable.aemeasurable
    (show AEStronglyMeasurable G _ from hmap.map_eq.symm ▸ hmG.restrict)
  rw [hmap.map_eq,integral_withDensity_eq_integral_toReal_smul hd
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at hin
  refine hin.trans (setIntegral_congr_fun hk.measurableSet ?_)
  intro t ht
  have ht' : |t| ≤ a := by simpa [mem_closedBall] using hK ht
  have htr := ht'.trans hlt.le
  have hq := (hval t ht').symm
  obtain ⟨x,hx,htan,hpos'⟩ := P.axis t htr
  have heq : x = p t := Subtype.ext (hx.symm.trans hq)
  subst x
  have ha' := P.analytic (t : ℂ) (by simpa [mem_closedBall] using htr)
  have hr : J t * b (p t) = -fderiv ℝ W t Complex.I + J t * s⁻¹ * W t :=
    costaArticle_conformal_robin_test H s hs hn α u hh P.e t ha' (p t) hq htan hpos'
  have hw : W t = u.val (p t).val := congrArg u.val hq
  dsimp only [G]
  rw [ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul,← hr,hw]
  unfold J
  ring

end
end SteklovLean.Costa
