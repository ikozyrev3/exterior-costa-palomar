module

public import SteklovLean.Costa.ArticleConformalPullback
public import SteklovLean.Costa.ArticleLocalChartMeasure

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory InnerProductSpace Laplacian Filter Set Metric
open scoped Topology
set_option maxHeartbeats 1000000

local notation "π₀" => costaTorusProjection
local notation "T" => CostaParameterTorus
local notation "X" => CostaPhysicalHoleCarrier
local notation "Ω" => costaPhysicalHoleDomain
local notation "μ" => costaPhysicalHoleFlatAreaMeasure

theorem costaArticle_flat_patch_projection {K : Set ℂ} (hk : IsCompact K)
    (c : ℂ) (hb : K ⊆ ball c (1/4 : ℝ)) :
    MeasurePreserving π₀ (volume.restrict K)
      (costaTorusHaarProbability.restrict (π₀ '' K)) := by
  have hm := costaTorusProjection_measurePreserving_quarter_ball_restrict c
    (hk.image isCoveringMap_costaTorusProjection.continuous).measurableSet
  rw [inter_eq_right.mpr (image_mono hb)] at hm
  have he : ball c (1/4 : ℝ) ∩ π₀ ⁻¹' (π₀ '' K) = K := by
    refine Subset.antisymm ?_ (fun x hx => ⟨hb hx,x,hx,rfl⟩)
    rintro x ⟨hx,y,hy,hxy⟩
    exact (costaTorusProjection_injOn_quarter_ball c (hb hy) hx hxy) ▸ hy
  rwa [he] at hm

theorem costaArticle_flat_patch_integral (s : ℝ) {K : Set ℂ} (hk : IsCompact K)
    (c : ℂ) (hb : K ⊆ ball c (1/4 : ℝ)) (hΩ : π₀ '' K ⊆ Ω s) (g : T → ℝ) :
    (∫ q : X s in Subtype.val ⁻¹' (π₀ '' K), g q.val ∂μ s) =
      ∫ y in K, g (π₀ y) := by
  let P := fun y : K => π₀ y.val
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have hp : MeasurableEmbedding P :=
    (isCoveringMap_costaTorusProjection.continuous.comp continuous_subtype_val).measurableEmbedding
      (fun x y h => Subtype.ext (costaTorusProjection_injOn_quarter_ball c
        (hb x.property) (hb y.property) h))
  have hm := (costaArticle_flat_patch_projection hk c hb).comp
    (measurePreserving_subtype_coe hk.measurableSet)
  have hsub := MeasurableEmbedding.subtype_coe (costaPhysicalHoleDomain_isClosed s).measurableSet
  have ht := (hk.image isCoveringMap_costaTorusProjection.continuous).measurableSet
  rw [← hsub.integral_map g,← Measure.restrict_map measurable_subtype_coe ht,
    costaPhysicalHoleFlatAreaMeasure_map_subtypeVal,Measure.restrict_restrict_of_subset hΩ,
    ← hm.integral_comp hp g]
  exact (measurePreserving_subtype_coe hk.measurableSet).integral_comp
    (MeasurableEmbedding.subtype_coe hk.measurableSet) (g ∘ π₀)

def costaArticle_upperHalfDisk (r : ℝ) : Set ℂ :=
  closedBall 0 r ∩ {z | 0 ≤ z.im}

theorem costaArticle_upperHalfDisk_compact (r : ℝ) :
    IsCompact (costaArticle_upperHalfDisk r) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)

theorem costaArticle_conformal_area_map (s : ℝ) (e : ℂ → ℂ) {D : Set ℂ}
    (hk : IsCompact D) (he : ∀ z ∈ D, AnalyticAt ℂ e z) (hi : InjOn e D)
    (hb : e '' D ⊆ ball (e 0) (1/4 : ℝ)) (hΩ : π₀ '' (e '' D) ⊆ Ω s) :
    MeasurePreserving (fun z : D => (⟨π₀ (e z.val),hΩ ⟨_,⟨_,z.property,rfl⟩,rfl⟩⟩ : X s))
      ((volume.withDensity fun z : ℂ => ENNReal.ofReal (‖deriv e z‖ ^ 2)).comap Subtype.val)
      ((μ s).restrict (Subtype.val ⁻¹' (π₀ '' (e '' D)))) := by
  have hc : ContinuousOn e D := fun z hz => (he z hz).continuousAt.continuousWithinAt
  have hK := hk.image_of_continuousOn hc
  have hd : ∀ z ∈ D, HasFDerivWithinAt e (fderiv ℝ e z) D z :=
    fun z hz => ((he z hz).restrictScalars (𝕜 := ℝ)).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hm := restrict_map_withDensity_abs_det_fderiv_eq_addHaar volume hk.measurableSet hd hi
  have hj : (volume.withDensity fun z : ℂ => ENNReal.ofReal (‖deriv e z‖ ^ 2)).comap
      (Subtype.val : D → ℂ) = (volume.withDensity fun z => ENNReal.ofReal |(fderiv ℝ e z).det|).comap
        (Subtype.val : D → ℂ) := by
    apply (MeasurableEmbedding.subtype_coe hk.measurableSet).map_injective
    rw [map_comap_subtype_coe hk.measurableSet,map_comap_subtype_coe hk.measurableSet,
      restrict_withDensity hk.measurableSet,restrict_withDensity hk.measurableSet]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    rw [costaArticle_holomorphic_jacobian (he z hz).differentiableAt,abs_of_nonneg (sq_nonneg _)]
  rw [hj]
  have hp := costaArticle_flat_patch_projection hK (e 0) hb
  have ht := (hK.image isCoveringMap_costaTorusProjection.continuous).measurableSet
  have hm' := (continuousOn_iff_continuous_domRestrict.mp hc).measurable
  have hg := hp.measurable.comp hm'
  have hr : Measurable (fun z : D => (⟨π₀ (e z.val),hΩ ⟨_,⟨_,z.property,rfl⟩,rfl⟩⟩ : X s)) := hg.subtype_mk
  refine ⟨hr,?_⟩
  apply (MeasurableEmbedding.subtype_coe (costaPhysicalHoleDomain_isClosed s).measurableSet).map_injective
  rw [Measure.map_map measurable_subtype_coe hr,← Measure.restrict_map measurable_subtype_coe ht,
    costaPhysicalHoleFlatAreaMeasure_map_subtypeVal,Measure.restrict_restrict_of_subset hΩ]
  exact (hp.comp (show MeasurePreserving (D.domRestrict e) _ _ from ⟨hm',hm⟩)).map_eq

def costaArticle_patch_reading (s : ℝ) (v : X s → ℝ) (e : ℂ → ℂ) (z : ℂ) : ℝ :=
  Function.extend (Subtype.val : X s → T) v 0 (π₀ (e z))

theorem costaArticle_patch_reading_apply (s : ℝ) (v : X s → ℝ) (e : ℂ → ℂ) (z : ℂ)
    (hz : π₀ (e z) ∈ Ω s) :
    costaArticle_patch_reading s v e z = v ⟨π₀ (e z),hz⟩ :=
  Subtype.val_injective.extend_apply v 0 ⟨_,hz⟩

theorem costaArticle_conformal_area_transposition (s : ℝ) (e : ℂ → ℂ) {D : Set ℂ}
    (hk : IsCompact D) (he : ∀ z ∈ D, AnalyticAt ℂ e z) (hi : InjOn e D)
    (hb : e '' D ⊆ ball (e 0) (1/4 : ℝ)) (hΩ : π₀ '' (e '' D) ⊆ Ω s)
    (v f : X s → ℝ) (w : costaCompactC2ScalarDomain) :
    let W := (w.val ∘ π₀) ∘ e
    let J := fun z => ‖deriv e z‖ ^ 2
    (∫ q : X s in Subtype.val ⁻¹' (π₀ '' (e '' D)),
      costaCompactJacobiOperator w q.val * v q - f q * w.val q.val ∂μ s) =
    ∫ z in D, (Δ W z + J z * costaCompactifiedPotential (π₀ (e z)) * W z) *
      costaArticle_patch_reading s v e z - J z * costaArticle_patch_reading s f e z * W z := by
  intro W J
  let V := Function.extend (Subtype.val : X s → T) v 0
  let F := Function.extend (Subtype.val : X s → T) f 0
  let g := fun q => costaCompactJacobiOperator w q * V q - F q * w.val q
  have hK := hk.image_of_continuousOn (show ContinuousOn e D from
    fun z hz => (he z hz).continuousAt.continuousWithinAt)
  have h := costaArticle_flat_patch_integral s hK (e 0) hb hΩ g
  have hleft (q : X s) : g q.val = costaCompactJacobiOperator w q.val * v q - f q * w.val q.val := by
    simp only [g,V,F,Subtype.val_injective.extend_apply]
  simp_rw [hleft] at h
  refine h.trans ?_
  have hright (y : ℂ) : g (π₀ y) =
      (Δ (w.val ∘ π₀) y + costaCompactifiedPotential (π₀ y) * w.val (π₀ y)) * V (π₀ y) -
        F (π₀ y) * w.val (π₀ y) := by
    rw [← costaCompactScalarLaplacian_lift]
    rfl
  simp_rw [hright]
  exact costaArticle_holomorphic_transposition_volume e D hk.measurableSet he hi
    (V ∘ π₀) (costaCompactifiedPotential ∘ π₀) (F ∘ π₀) (w.val ∘ π₀)
    (fun _ _ => (contDiff_costaCompactC2Cover w).contDiffAt)

/-- Local geometric data on a closed disk, with the physical side above the real axis. -/
structure CostaArticleConformalPatch (s : ℝ) (q : CostaPhysicalHoleBoundary s) where
  e : OpenPartialHomeomorph ℂ ℂ
  r : ℝ
  pos : 0 < r
  center : π₀ (e 0) = q.val
  source : closedBall 0 r ⊆ e.source
  small : e '' closedBall 0 r ⊆ ball (e 0) (1/4 : ℝ)
  analytic : ∀ z ∈ closedBall (0 : ℂ) r, AnalyticAt ℂ (⇑e) z
  inverse : ∀ z ∈ closedBall (0 : ℂ) r, AnalyticAt ℂ (⇑e.symm) (e z)
  side : ∀ z ∈ closedBall (0 : ℂ) r, π₀ (e z) ∈ Ω s ↔ 0 ≤ z.im
  axis : ∀ t : ℝ, |t| ≤ r → ∃ p : CostaPhysicalHoleBoundary s, π₀ (e t) = p.val ∧
    costaBoundaryFlatLevelCovector s p (deriv (⇑e) t) = 0 ∧
    0 < costaBoundaryFlatLevelCovector s p (Complex.I * deriv (⇑e) t)

theorem costaArticle_conformal_patch_exists (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ → ∀ q : CostaPhysicalHoleBoundary s,
      Nonempty (CostaArticleConformalPatch s q) := by
  obtain ⟨δ,hδ,h⟩ := costaArticle_conformal_boundary_segment H
  refine ⟨δ,hδ,?_⟩
  intro s hs hd q
  obtain ⟨e,h0,hq,ha,hi,ho,ht⟩ := h s hs hd q
  have hr : Tendsto Complex.re (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_re.tendsto 0
  have hm := (e.open_source.eventually_mem h0).and
    ((ha.continuousAt.eventually (ball_mem_nhds (e 0) (show (0:ℝ) < 1/4 by norm_num))).and
      (ha.eventually_analyticAt.and ((ha.continuousAt.eventually hi.eventually_analyticAt).and
        (ho.and (hr.eventually ht)))))
  obtain ⟨r,hpos,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hm
  refine ⟨⟨e,r,hpos,hq,fun z hz => (hsub hz).1,image_subset_iff.mpr (fun z hz => (hsub hz).2.1),
    fun z hz => (hsub hz).2.2.1,fun z hz => (hsub hz).2.2.2.1,
    fun z hz => (hsub hz).2.2.2.2.1,?_⟩⟩
  intro t ht
  have hz : (t : ℂ) ∈ closedBall (0 : ℂ) r := by simpa [mem_closedBall] using ht
  exact (hsub hz).2.2.2.2.2.2

section
variable {s : ℝ} {q : CostaPhysicalHoleBoundary s} (P : CostaArticleConformalPatch s q)

theorem CostaArticleConformalPatch.image_side : π₀ '' (P.e '' costaArticle_upperHalfDisk P.r) =
    (π₀ '' (P.e '' closedBall 0 P.r)) ∩ Ω s := by
  ext x
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨⟨_,⟨z,hz.1,rfl⟩,rfl⟩,(P.side z hz.1).mpr hz.2⟩
  · rintro ⟨⟨_,⟨z,hz,rfl⟩,rfl⟩,hx⟩
    exact ⟨_,⟨z,⟨hz,(P.side z hz).mp hx⟩,rfl⟩,rfl⟩


theorem CostaArticleConformalPatch.area_map :
    MeasurePreserving (fun z : costaArticle_upperHalfDisk P.r =>
      (⟨π₀ (P.e z.val),(P.side z.val z.property.1).mpr z.property.2⟩ : X s))
      ((volume.withDensity fun z : ℂ => ENNReal.ofReal (‖deriv (⇑P.e) z‖ ^ 2)).comap Subtype.val)
      ((μ s).restrict (Subtype.val ⁻¹' (π₀ '' (P.e '' costaArticle_upperHalfDisk P.r)))) :=
  costaArticle_conformal_area_map s P.e (costaArticle_upperHalfDisk_compact _)
    (fun z hz => P.analytic z hz.1) (P.e.injOn.mono (inter_subset_left.trans P.source))
    ((image_mono inter_subset_left).trans P.small) (by rw [P.image_side]; exact inter_subset_right)

theorem CostaArticleConformalPatch.area_transposition
    (v : Lp ℝ 2 (μ s)) (f : C(X s,ℝ)) (w : costaCompactC2ScalarDomain) :
    let W := (w.val ∘ π₀) ∘ P.e
    let J := fun z => ‖deriv (⇑P.e) z‖ ^ 2
    (∫ x : X s in Subtype.val ⁻¹' (π₀ '' (P.e '' costaArticle_upperHalfDisk P.r)),
      costaCompactJacobiOperator w x.val * v x - f x * w.val x.val ∂μ s) =
    ∫ z in costaArticle_upperHalfDisk P.r,
      (Δ W z + J z * costaCompactifiedPotential (π₀ (P.e z)) * W z) *
        costaArticle_patch_reading s v P.e z - J z * costaArticle_patch_reading s f P.e z * W z :=
  costaArticle_conformal_area_transposition s P.e (costaArticle_upperHalfDisk_compact _)
    (fun z hz => P.analytic z hz.1) (P.e.injOn.mono (inter_subset_left.trans P.source))
    ((image_mono inter_subset_left).trans P.small) (by rw [P.image_side]; exact inter_subset_right)
    v f w

end
end SteklovLean.Costa
