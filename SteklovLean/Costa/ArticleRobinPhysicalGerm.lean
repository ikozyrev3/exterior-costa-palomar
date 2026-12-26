module

public import SteklovLean.Costa.ArticleRobinExtension
public import SteklovLean.Costa.ArticleRobinIntrinsic

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Manifold Metric Set MeasureTheory
open scoped ContDiff Manifold Topology Bundle NNReal
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
set_option linter.style.haveILetI false

local notation "B" => CostaPhysicalHoleBoundary
local notation "π₀" => costaTorusProjection
local notation "T" => CostaParameterTorus
local notation "X" => CostaPhysicalHoleCarrier
local notation "μ₀" => costaPhysicalHoleFlatAreaMeasure
local notation "D" => costaArticle_upperHalfDisk

/-- Transfer an almost everywhere identity on the upper side to a relative
neighborhood for flat area on the physical carrier. No measurability of the
comparison function is required. -/
theorem CostaArticleConformalPatch.transfer_germ {s : ℝ} {q : B s}
    (P : CostaArticleConformalPatch s q) {u : X s → ℝ} {v : ℂ → ℝ}
    {r : ℝ} (hr : 0 < r) (h : ∀ᵐ z : ℂ ∂volume, z ∈ ball 0 r →
      0 ≤ z.im → costaArticle_patch_reading s u P.e z = v z)
    {w : T → ℝ} (hw : ∀ᶠ z in 𝓝 (0 : ℂ), v z = w (π₀ (P.e z))) :
    ∃ O : Set T, IsOpen O ∧ q.val ∈ O ∧ ∀ᵐ x ∂μ₀ s, x.val ∈ O → u x = w x.val := by
  obtain ⟨a,ha,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem hw (ball_mem_nhds _ hr)) (closedBall_mem_nhds (0 : ℂ) P.pos))
  have hn : π₀ '' (P.e '' closedBall 0 a) ∈ 𝓝 q.val := by
    rw [← P.center]
    exact isCoveringMap_costaTorusProjection.isOpenMap.image_mem_nhds
      (P.e.image_mem_nhds (P.source (mem_closedBall_self P.pos.le)) (closedBall_mem_nhds _ ha))
  obtain ⟨O,hO,ho,hq⟩ := _root_.mem_nhds_iff.mp hn
  refine ⟨O,ho,hq,?_⟩
  let S := π₀ '' (P.e '' D P.r)
  have hc : ContinuousOn P.e (D P.r) :=
    fun z hz => (P.analytic z hz.1).continuousAt.continuousWithinAt
  have hk := costaArticle_upperHalfDisk_compact P.r
  have hm : MeasurableSet S := ((hk.image_of_continuousOn hc).image
    isCoveringMap_costaTorusProjection.continuous).measurableSet
  suffices hs : ∀ᵐ x ∂(μ₀ s).restrict (Subtype.val ⁻¹' S), x.val ∈ O → u x = w x.val by
    rw [ae_restrict_iff' (hm.preimage measurable_subtype_coe)] at hs
    filter_upwards [hs] with x hx hxo
    apply hx _ hxo
    obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := hO hxo
    exact ⟨_,⟨z,⟨(hsub hz).2,(P.side z (hsub hz).2).mp (he.symm ▸ x.property)⟩,rfl⟩,he⟩
  let F := fun z : D P.r => (⟨π₀ (P.e z.val),(P.side z.val z.property.1).mpr z.property.2⟩ : X s)
  have he : MeasurableEmbedding F := by
    letI : CompactSpace (D P.r) := isCompact_iff_compactSpace.mp hk
    have cf : Continuous F := (isCoveringMap_costaTorusProjection.continuous.comp
      (continuousOn_iff_continuous_domRestrict.mp hc)).subtype_mk _
    apply cf.measurableEmbedding
    intro x y e
    exact Subtype.ext (P.e.injOn (P.source x.property.1) (P.source y.property.1)
      (costaTorusProjection_injOn_quarter_ball _ (P.small ⟨_,x.property.1,rfl⟩)
        (P.small ⟨_,y.property.1,rfl⟩) (congrArg Subtype.val e)))
  rw [← P.area_map.map_eq,he.ae_map_iff]
  have ht := (measurePreserving_subtype_coe (μa := volume.withDensity
    fun z : ℂ => ENNReal.ofReal (‖deriv (⇑P.e) z‖ ^ 2)) hk.measurableSet).quasiMeasurePreserving
  filter_upwards [ht.ae (ae_restrict_of_ae ((withDensity_absolutelyContinuous _ _).ae_le h))]
    with z hz hzo
  obtain ⟨_,⟨y,hy,rfl⟩,ey⟩ := hO hzo
  have ez : y = z.val := P.e.injOn (P.source (hsub hy).2) (P.source z.property.1)
    (costaTorusProjection_injOn_quarter_ball _ (P.small ⟨_,(hsub hy).2,rfl⟩)
      (P.small ⟨_,z.property.1,rfl⟩) ey)
  subst y
  exact ((costaArticle_patch_reading_apply s u P.e z.val (F z).property).symm.trans
    (hz (hsub hy).1.2 z.property.2)).trans (hsub hy).1.1

theorem costaArticle_robin_physical_germ (HM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius HM) (hn : s < costaBoundaryNormalRadius HM)
        (q : B s), ∃ P : CostaArticleConformalPatch s q,
      ∃ a : ℝ, 0 < a ∧ a < P.r ∧ ∃ p : ℝ → B s, Continuous p ∧
        (∀ t, |t| ≤ a → (p t).val = π₀ (P.e t)) ∧
        letI := costaPhysicalBoundaryChartedSpace HM s hs ha
        letI := costaPhysicalBoundary_isManifold HM s hs ha
        ∀ (α : ℝ≥0), 0 < α → α < 1 → ∀ (m : ℝ) (hm : 0 < m)
        (hf : ∀ x : B s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular HM s ha x)))
        (f : CostaPhysicalHoleHolderTarget HM s α) (g : C(B s,ℝ))
        (U : costaArticlePhysicalHoleEnergyCompletion HM s hs ha hn α),
      let W := costaArticlePhysicalHoleCompletedValueL2 HM s hs ha hn α
      let Y := costaArticleCompletedTrace HM s hs ha hn α m hm hf U
      let F := costaPhysicalHoleHolderTargetToContinuous HM s hs α f
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 g →
      MemHolder α (costaBoundaryArclengthDerivative HM s hs hn g) →
      (∀ v, inner ℝ U v - (costaCompactifiedPotentialSup + 1) * inner ℝ (W U) (W v) =
        (costaArticlePhysicalHoleMixedForcing HM s hs ha hn m hm hf α (-F) g).fromCompletion v) →
      ∃ (O : Set T) (w : T → ℝ) (v : ℂ → ℝ) (r : ℝ),
        IsOpen O ∧ q.val ∈ O ∧ 0 < r ∧ r < a ∧
        (∀ᵐ x ∂μ₀ s, x.val ∈ O → W U x = w x.val) ∧
        (∀ᵐ t : ℝ ∂volume, t ∈ ball 0 r → Y (p t) = w (p t).val) ∧
        (∀ z ∈ ball (0 : ℂ) r, w (π₀ (P.e z)) = v z) ∧
        ContDiffOn ℝ 2 v (ball 0 r) ∧
        ∃ K, HolderOnWith K α (fderiv ℝ (fderiv ℝ v)) (ball 0 r) := by
  obtain ⟨δ,hδ,h⟩ := costaArticle_robin_regular_intrinsic HM
  refine ⟨δ,hδ,?_⟩
  intro s hs hd ha hn q
  obtain ⟨P,a,hpos,hlt,p,hp,hval,he⟩ := h s hs hd ha hn q
  refine ⟨P,a,hpos,hlt,p,hp,hval,?_⟩
  letI := costaPhysicalBoundaryChartedSpace HM s hs ha
  letI := costaPhysicalBoundary_isManifold HM s hs ha
  intro α hα hl m hm hf f g U W Y F hg hD hu
  obtain ⟨r,hr,hra,v,hv,hy,_,P₁,P₂,h₁,h₂,M,hM⟩ :=
    he α hα hl m hm hf f g U hg hD hu
  obtain ⟨V,hV,hc,hK⟩ := costaArticle_upperHalfDisk_extension hr hα h₁ h₂ hM
  let w := fun x : T => V (P.e.symm (Function.invFunOn π₀ (ball (P.e 0) (1/4 : ℝ)) x))
  have hw (z : ℂ) (hz : z ∈ ball (0 : ℂ) (r/4)) : w (π₀ (P.e z)) = V z := by
    have hz' := closedBall_subset_closedBall (by linarith : r/4 ≤ P.r) (ball_subset_closedBall hz)
    unfold w
    rw [(costaTorusProjection_injOn_quarter_ball (P.e 0)).leftInvOn_invFunOn
      (P.small ⟨_,hz',rfl⟩), P.e.left_inv (P.source hz')]
  have hu' : ∀ᵐ z : ℂ ∂volume, z ∈ ball 0 r → 0 ≤ z.im →
      costaArticle_patch_reading s (W U) P.e z = V z := by
    filter_upwards [hv] with z hz hzr hi
    rw [hV hi, ← hz hzr, (costaArticle_fold_upper (r := r) ⟨ball_subset_closedBall hzr,hi⟩).1]
  obtain ⟨O,ho,hq,hx⟩ := P.transfer_germ hr hu' (w := w)
    (by filter_upwards [ball_mem_nhds (0 : ℂ) (show 0 < r/4 by positivity)] with z hz
        exact (hw z hz).symm)
  refine ⟨O,w,V,r/4,ho,hq,by positivity,by linarith,hx,?_,hw,hc,hK⟩
  filter_upwards [hy] with t ht htr
  have ht' : |t| < r/4 := by simpa [mem_ball] using htr
  rw [hval t (by linarith), hw (t : ℂ) (by simpa [mem_ball] using ht'), hV (show (t : ℂ) ∈ {z : ℂ | 0 ≤ z.im} by simp)]
  exact ht (ball_subset_ball (by linarith : r/4 ≤ r) htr)

/-- In flat coordinates the representative agrees locally with the composition
by the analytic inverse chart. -/
theorem CostaArticleConformalPatch.flat_germ {s : ℝ} {q : B s}
    (P : CostaArticleConformalPatch s q) {w : T → ℝ} {v : ℂ → ℝ} {r : ℝ}
    (hr : 0 < r) (hw : ∀ z ∈ ball (0 : ℂ) r, w (π₀ (P.e z)) = v z)
    (hc : ContDiffOn ℝ 2 v (ball 0 r)) :
    (w ∘ π₀ =ᶠ[𝓝 (P.e 0)] v ∘ P.e.symm) ∧ ContDiffAt ℝ 2 (w ∘ π₀) (P.e 0) := by
  have h0 := P.source (mem_closedBall_self P.pos.le)
  have hi := P.inverse 0 (mem_closedBall_self P.pos.le)
  have hb : ball (0 : ℂ) r ∈ 𝓝 (P.e.symm (P.e 0)) := by
    rw [P.e.left_inv h0]
    exact ball_mem_nhds _ hr
  have he : w ∘ π₀ =ᶠ[𝓝 (P.e 0)] v ∘ P.e.symm := by
    filter_upwards [P.e.open_target.mem_nhds (P.e.map_source h0),
      hi.continuousAt.preimage_mem_nhds hb] with x hx hy
    simpa only [Function.comp_apply,P.e.right_inv hx] using hw (P.e.symm x) hy
  exact ⟨he, ((hc.contDiffAt hb).comp _ (hi.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq he⟩

end SteklovLean.Costa
