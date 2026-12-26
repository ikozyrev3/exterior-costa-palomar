module

public import SteklovLean.Costa.FlatBoundaryCurveLength

@[expose] public section

/-! Genuine smooth local arclength coordinates from the integral of speed. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set MeasureTheory Manifold Bundle
open scoped Topology ContDiff Manifold Bundle ENNReal

def complexArclengthPrimitive (γ : ℝ → ℂ) (a t : ℝ) : ℝ :=
  ∫ u in a..t, ‖deriv γ u‖

lemma open_convex_primitive_hasDerivAt {S : Set ℝ} (hS : IsOpen S) (hc : Convex ℝ S)
    (f : ℝ → ℝ) (hf : ContinuousOn f S) {a t : ℝ} (ha : a ∈ S) (ht : t ∈ S) :
    HasDerivAt (fun x => ∫ u in a..x, f u) (f t) t := by
  exact intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (hc.ordConnected.uIcc_subset ha ht)).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter hS t ht) (hf.continuousAt (hS.mem_nhds ht))

lemma open_convex_primitive_contDiffOn {S : Set ℝ} (hS : IsOpen S) (hc : Convex ℝ S)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f S) {a : ℝ} (ha : a ∈ S) :
    ContDiffOn ℝ ∞ (fun x => ∫ u in a..x, f u) S := by
  apply (contDiffOn_infty_iff_deriv_of_isOpen hS).mpr
  constructor
  · intro t ht
    exact (open_convex_primitive_hasDerivAt hS hc f hf.continuousOn ha ht).differentiableAt.differentiableWithinAt
  · apply hf.congr
    intro t ht
    exact (open_convex_primitive_hasDerivAt hS hc f hf.continuousOn ha ht).deriv

lemma complexCurveSpeed_contDiffOn {γ : ℝ → ℂ} {S : Set ℝ} (hS : IsOpen S)
    (hγ : ContDiffOn ℝ ∞ γ S) (hne : ∀ t ∈ S, deriv γ t ≠ 0) :
    ContDiffOn ℝ ∞ (fun t => ‖deriv γ t‖) S := by
  have hd := hγ.deriv_of_isOpen hS (show (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞) by simp)
  intro t ht
  exact ((hd.contDiffAt (hS.mem_nhds ht)).norm ℝ (hne t ht)).contDiffWithinAt

lemma complexArclengthPrimitive_hasDerivAt {γ : ℝ → ℂ} {S : Set ℝ}
    (hS : IsOpen S) (hc : Convex ℝ S) (hγ : ContDiffOn ℝ ∞ γ S)
    (hne : ∀ t ∈ S, deriv γ t ≠ 0) {a t : ℝ} (ha : a ∈ S) (ht : t ∈ S) :
    HasDerivAt (complexArclengthPrimitive γ a) ‖deriv γ t‖ t :=
  open_convex_primitive_hasDerivAt hS hc _ (complexCurveSpeed_contDiffOn hS hγ hne).continuousOn ha ht

lemma complexArclengthPrimitive_contDiffOn {γ : ℝ → ℂ} {S : Set ℝ}
    (hS : IsOpen S) (hc : Convex ℝ S) (hγ : ContDiffOn ℝ ∞ γ S)
    (hne : ∀ t ∈ S, deriv γ t ≠ 0) {a : ℝ} (ha : a ∈ S) :
    ContDiffOn ℝ ∞ (complexArclengthPrimitive γ a) S :=
  open_convex_primitive_contDiffOn hS hc _ (complexCurveSpeed_contDiffOn hS hγ hne) ha


lemma exists_complex_arclength_coordinate {γ : ℝ → ℂ} {S : Set ℝ}
    (hS : IsOpen S) (hc : Convex ℝ S) (hγ : ContDiffOn ℝ ∞ γ S)
    (hne : ∀ t ∈ S, deriv γ t ≠ 0) {a : ℝ} (ha : a ∈ S) :
    ∃ d : OpenPartialHomeomorph ℝ ℝ,
      a ∈ d.source ∧ d.source ⊆ S ∧ d a = 0 ∧
        (∀ t, d t = complexArclengthPrimitive γ a t) ∧
        ContDiffOn ℝ ∞ d d.source ∧ ContDiffOn ℝ ∞ d.symm d.target ∧
        ContDiffOn ℝ ∞ (γ ∘ d.symm) d.target ∧
        (∀ u ∈ d.target, ‖deriv (γ ∘ d.symm) u‖ = 1) := by
  have hF := complexArclengthPrimitive_contDiffOn hS hc hγ hne ha
  have hFa := hF.contDiffAt (hS.mem_nhds ha)
  have hder := complexArclengthPrimitive_hasDerivAt hS hc hγ hne ha ha
  have hpos : 0 < ‖deriv γ a‖ := norm_pos_iff.mpr (hne a ha)
  let e := hFa.toOpenPartialHomeomorph (complexArclengthPrimitive γ a)
    (hder.hasFDerivAt_equiv hpos.ne') (by simp)
  have hesource : a ∈ e.source := hFa.mem_toOpenPartialHomeomorph_source
    (hder.hasFDerivAt_equiv hpos.ne') (by simp)
  have hOn : ContDiffOn ℝ ∞ e S := hF
  have hInv : (fderiv ℝ e a).IsInvertible := by
    change (fderiv ℝ (complexArclengthPrimitive γ a) a).IsInvertible
    rw [(hder.hasFDerivAt_equiv hpos.ne').fderiv]
    exact ContinuousLinearMap.isInvertible_equiv
  obtain ⟨d, hdsource, hdsub, hde, _, hdOn, hdiOn⟩ :=
    smooth_local_inverse_restrict_open e hS hOn hesource ha hInv
  have hdval (t : ℝ) : d t = complexArclengthPrimitive γ a t := by rw [hde]; rfl
  refine ⟨d, hdsource, hdsub, ?_, hdval, hdOn, hdiOn, ?_, ?_⟩
  · rw [hdval]
    simp [complexArclengthPrimitive]
  · exact hγ.comp hdiOn (fun u hu => hdsub (d.map_target hu))
  · intro u hu
    have hx : d.symm u ∈ S := hdsub (d.map_target hu)
    have hspeed : 0 < ‖deriv γ (d.symm u)‖ := norm_pos_iff.mpr (hne _ hx)
    have hdAt : HasDerivAt d ‖deriv γ (d.symm u)‖ (d.symm u) := by
      rw [hde]
      exact complexArclengthPrimitive_hasDerivAt hS hc hγ hne ha hx
    have hi := d.hasDerivAt_symm hu hspeed.ne' hdAt
    have hcurve := ((hγ.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
    have hcomp := hcurve.scomp u hi
    rw [hcomp.deriv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hspeed), inv_mul_cancel₀ hspeed.ne']


lemma costaBoundary_exists_regular_complex_chart_arc
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) (q : CostaPhysicalHoleBoundary ε) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
    let := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
    let e := costaPhysicalBoundaryChart hHM ε hε hερ q
    ∃ S : Set ℝ, IsOpen S ∧ Convex ℝ S ∧ (0 : ℝ) ∈ S ∧ S ⊆ e.target ∧
      ∃ U : Set (CostaPhysicalHoleBoundary ε), IsOpen U ∧ q ∈ U ∧ Set.MapsTo e.symm S U ∧
        ∃ L : CostaPhysicalHoleBoundary ε → ℂ, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ L U ∧
          (∀ p ∈ U, costaTorusProjection (L p) = p.val) ∧
          ContDiffOn ℝ ∞ (L ∘ e.symm) S ∧ (∀ t ∈ S, deriv (L ∘ e.symm) t ≠ 0) := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
  let e := costaPhysicalBoundaryChart hHM ε hε hερ q
  change ∃ S : Set ℝ, IsOpen S ∧ Convex ℝ S ∧ (0 : ℝ) ∈ S ∧ S ⊆ e.target ∧ _
  obtain ⟨U, hU, hqU, L, hL, hproj, _, _⟩ :=
    costaPhysicalBoundary_exists_smooth_isometric_lift hHM ε hε hερ q
  have hsource : q ∈ e.source := (costaBoundaryFrame_properties hHM ε hε hερ q).1
  have hcenter : e q = 0 := (costaBoundaryFrame_properties hHM ε hε hερ q).2.1
  have htarget : (0 : ℝ) ∈ e.target := hcenter ▸ e.map_source hsource
  have hinv : e.symm 0 = q := by rw [← hcenter, e.left_inv hsource]
  let V := e.target ∩ e.symm ⁻¹' U
  have hV : IsOpen V := e.symm.isOpen_inter_preimage hU
  have hzero : (0 : ℝ) ∈ V := by
    refine ⟨htarget, ?_⟩
    change e.symm 0 ∈ U
    rw [hinv]
    exact hqU
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hzero)
  have heOn : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ e.symm e.target := contMDiffOn_chart_symm
  refine ⟨ball 0 r, isOpen_ball, convex_ball 0 r, mem_ball_self hr,
    fun t ht => (hb ht).1, U, hU, hqU, fun t ht => (hb ht).2, L, hL, hproj, ?_, ?_⟩
  · exact contMDiffOn_iff_contDiffOn.mp
      (hL.comp (heOn.mono (fun t ht => (hb ht).1)) (fun t ht => (hb ht).2))
  · intro t ht
    have htT : t ∈ e.target := (hb ht).1
    have htU : e.symm t ∈ U := (hb ht).2
    have heAt := heOn.contMDiffAt (e.open_target.mem_nhds htT)
    have hpgerm : ∀ᶠ p in 𝓝 (e.symm t), costaTorusProjection (L p) = p.val := by
      filter_upwards [hU.mem_nhds htU] with p hp
      exact hproj p hp
    have hspeed := costaBoundaryFlat_lift_curve_speed hHM ε hε hερ e.symm L t
      (heAt.mdifferentiableAt (by simp)) (hL.contMDiffAt (hU.mem_nhds htU)) hpgerm
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) e.symm t) :=
      (mdifferentiable_chart (I := 𝓘(ℝ, ℝ)) q).symm.mfderiv_injective htT
    have hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) e.symm t 1 ≠ 0 := by
      intro hz
      have heq : (1 : ℝ) = 0 := hinj (hz.trans
        ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) e.symm t).map_zero).symm)
      exact one_ne_zero heq
    have hnorm : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (L ∘ e.symm) t 1‖ = ‖deriv (L ∘ e.symm) t‖ := by
      rw [mfderiv_eq_fderiv, norm_tangentSpace_vectorSpace]
      exact congrArg norm (fderiv_apply_one_eq_deriv (f := L ∘ e.symm) (x := t))
    exact norm_pos_iff.mp ((norm_pos_iff.mpr hv).trans_eq (hspeed.symm.trans hnorm))


lemma costaBoundary_exists_arclength_chart
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) (q : CostaPhysicalHoleBoundary ε) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
    let := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
    ∃ c : OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ,
      q ∈ c.source ∧ c q = 0 ∧ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) ∧
        (∀ u ∈ c.target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c.symm u 1‖ = 1) := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
  let e := costaPhysicalBoundaryChart hHM ε hε hερ q
  obtain ⟨S, hS, hc, hzero, hST, U, hU, hqU, hmap, L, hL, hproj, hγ, hne⟩ :=
    costaBoundary_exists_regular_complex_chart_arc hHM ε hε hερ q
  obtain ⟨d, hdsource, hdsub, hdcenter, _, hdOn, hdiOn, _, hunit⟩ :=
    exists_complex_arclength_coordinate hS hc hγ hne hzero
  let c := e.trans d
  have heSrc : q ∈ e.source := (costaBoundaryFrame_properties hHM ε hε hερ q).1
  have heCenter : e q = 0 := (costaBoundaryFrame_properties hHM ε hε hερ q).2.1
  have hsource : q ∈ c.source := by
    change q ∈ e.source ∧ e q ∈ d.source
    exact ⟨heSrc, heCenter ▸ hdsource⟩
  have heOn : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ e e.source := contMDiffOn_chart
  have heiOn : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ e.symm e.target := contMDiffOn_chart_symm
  have hcOn : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ c c.source :=
    hdOn.contMDiffOn.comp (heOn.mono inter_subset_left) inter_subset_right
  have hciOn : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ c.symm c.target :=
    heiOn.comp (hdiOn.contMDiffOn.mono inter_subset_left) inter_subset_right
  refine ⟨c, hsource, ?_, c.mem_maximalAtlas_of_contMDiffOn hcOn hciOn, ?_⟩
  · change d (e q) = 0
    rw [heCenter]
    exact hdcenter
  · intro u hu
    have huD : u ∈ d.target := hu.1
    have huS : d.symm u ∈ S := hdsub (d.map_target huD)
    have huU : c.symm u ∈ U := hmap huS
    have hpgerm : ∀ᶠ p in 𝓝 (c.symm u), costaTorusProjection (L p) = p.val := by
      filter_upwards [hU.mem_nhds huU] with p hp
      exact hproj p hp
    have hs := costaBoundaryFlat_lift_curve_speed hHM ε hε hερ c.symm L u
      ((hciOn.contMDiffAt (c.open_target.mem_nhds hu)).mdifferentiableAt (by simp))
      (hL.contMDiffAt (hU.mem_nhds huU)) hpgerm
    have hn : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (L ∘ c.symm) u 1‖ =
        ‖deriv ((L ∘ e.symm) ∘ d.symm) u‖ := by
      rw [mfderiv_eq_fderiv, norm_tangentSpace_vectorSpace]
      exact congrArg norm (fderiv_apply_one_eq_deriv (f := (L ∘ e.symm) ∘ d.symm) (x := u))
    exact (hs.symm.trans hn).trans (hunit u huD)


end SteklovLean.Costa
