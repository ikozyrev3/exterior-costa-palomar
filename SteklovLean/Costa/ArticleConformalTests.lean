module

public import SteklovLean.Costa.ArticleBoundaryNormalTests
public import SteklovLean.Costa.ArticleConformalLength

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Filter Metric InnerProductSpace Laplacian
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000
local notation "π₀" => costaTorusProjection
local notation "B" => CostaPhysicalHoleBoundary
local notation "Ω" => costaPhysicalHoleDomain

lemma patch_periodization (g : ℂ → ℝ) (c : ℂ)
    (hg : tsupport g ⊆ ball c (1/4 : ℝ)) (z : ℂ) (hz : z ∈ ball c (1/4 : ℝ)) :
    costaTorusPeriodization g (π₀ z) = g z := by
  rw [costaTorusPeriodization_coe,costaLatticePeriodization,tsum_eq_single (0 : squareLattice)]
  · simp
  intro l hl
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have he := costaTorusProjection_injOn_quarter_ball c (hg h) hz (costaTorusProjection_add_period z l)
  exact hl (Subtype.ext (add_left_cancel (he.trans (add_zero z).symm)))

variable {s : ℝ} {q : B s} (P : CostaArticleConformalPatch s q)

lemma patch_extend (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ ball (0 : ℂ) P.r) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ P.e '' tsupport f ∧
      ∀ z ∈ P.e.source, g (P.e z) = f z := by
  let g := P.e.target.indicator (f ∘ P.e.symm)
  have hk : IsCompact (tsupport f) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hs.trans ball_subset_closedBall)
  have hsrc := hs.trans (ball_subset_closedBall.trans P.source)
  have hK := hk.image_of_continuousOn (P.e.continuousOn.mono hsrc)
  have hg : tsupport g ⊆ P.e '' tsupport f := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    have ht : y ∈ P.e.target := by
      by_contra hn
      exact hy (indicator_of_notMem hn _)
    refine ⟨P.e.symm y,subset_tsupport _ ?_,P.e.right_inv ht⟩
    simpa [g,Function.mem_support,ht] using hy
  refine ⟨g,contDiff_iff_contDiffAt.mpr ?_,hg,?_⟩
  · intro y
    by_cases h : y ∈ tsupport g
    · obtain ⟨z,hz,rfl⟩ := hg h
      have hd : ContDiffAt ℝ ∞ (f ∘ P.e.symm) (P.e z) :=
        hf.contDiffAt.comp _ ((P.inverse z (ball_subset_closedBall (hs hz))).contDiffAt.restrict_scalars ℝ)
      apply hd.congr_of_eventuallyEq
      filter_upwards [P.e.open_target.mem_nhds (P.e.map_source (hsrc hz))] with w hw
      exact indicator_of_mem hw _
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds h] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
  · intro z hz
    simp [g,P.e.map_source hz,P.e.left_inv hz]

attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace

theorem CostaArticleConformalPatch.lift_test (α : ℝ≥0) (hl : α ≤ 1)
    (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ ball (0 : ℂ) P.r) :
    ∃ u : costaCompactC2ScalarDomain, MemHolder α (costaCompactC2Hessian u) ∧
      tsupport u.val ⊆ π₀ '' (P.e '' tsupport f) ∧
      ∀ z ∈ closedBall (0 : ℂ) P.r, (u.val ∘ π₀) ∘ P.e =ᶠ[𝓝 z] f := by
  obtain ⟨g,hg,ht,he⟩ := patch_extend P f hf hs
  have hb := ht.trans ((image_mono (hs.trans ball_subset_closedBall)).trans P.small)
  have hc : HasCompactSupport g := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) (hb.trans ball_subset_closedBall)
  let p := costaTorusPeriodization g
  have hd : ContDiff ℝ ∞ (p ∘ π₀) := by
    rw [show p ∘ π₀ = costaLatticePeriodization g from funext (costaTorusPeriodization_coe g)]
    exact costaLatticePeriodization_contDiff g hc hg
  let u : costaCompactC2ScalarDomain := ⟨p,costaTorus_C2_of_contDiff_cover p
    (costaTorusPeriodization_continuous g hc hg) (hd.of_le (by simp))⟩
  refine ⟨u,costaCompactC4_hessian_memHolder u (hd.of_le (by simp)) α hl,
    (costaTorusPeriodization_tsupport_subset_projection_image g hc).trans (image_mono ht),?_⟩
  intro z hz
  filter_upwards [P.e.open_source.mem_nhds (P.source hz),
    (P.e.continuousAt (P.source hz)).preimage_mem_nhds
      (isOpen_ball.mem_nhds (P.small ⟨z,hz,rfl⟩))] with w hw hw'
  exact (patch_periodization g _ hb _ hw').trans (he w hw)

theorem CostaArticleConformalPatch.frontier_axis (z : ℂ) (hz : z ∈ ball (0 : ℂ) P.r)
    (hx : π₀ (P.e z) ∈ frontier (Ω s)) : z.im = 0 := by
  have hm := (costaPhysicalHoleDomain_isClosed s).frontier_subset hx
  have h0 := (P.side z (ball_subset_closedBall hz)).mp hm
  refine le_antisymm (le_of_not_gt fun h => hx.2 ?_) h0
  let U := ball (0 : ℂ) P.r ∩ {w : ℂ | 0 < w.im}
  have hu : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (isCoveringMap_costaTorusProjection.isOpenMap.image_mem_nhds
    (P.e.image_mem_nhds (P.source (ball_subset_closedBall hz)) (hu.mem_nhds ⟨hz,h⟩))) ?_
  rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
  exact (P.side w (ball_subset_closedBall hw.1)).mpr hw.2.le

theorem CostaArticleConformalPatch.test_boundary_support
    (a : ℝ) (ha : a < P.r) (p : ℝ → B s)
    (hp : ∀ t, |t| ≤ a → (p t).val = π₀ (P.e t))
    (u : costaCompactC2ScalarDomain) (hu : tsupport u.val ⊆ π₀ '' (P.e '' ball 0 a)) :
    ∀ x : B s, x.val ∈ tsupport u.val → x ∈ p '' closedBall 0 a := by
  intro x hx
  obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := hu hx
  have him := P.frontier_axis z (ball_subset_ball ha.le hz) (he.symm ▸ x.property)
  have hr : (z.re : ℂ) = z := by simpa [him] using Complex.re_add_im z
  have ht : |z.re| ≤ a := by
    have h := ball_subset_closedBall hz
    rw [← hr] at h
    simpa [mem_closedBall] using h
  exact ⟨z.re,by simpa [mem_closedBall] using ht,Subtype.ext ((hp _ ht).trans (by rw [hr,he]))⟩

lemma jacobi_outside (u : costaCompactC2ScalarDomain) (x : CostaParameterTorus)
    (hx : x ∉ tsupport u.val) : costaCompactJacobiOperator u x = 0 := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
  have he : u.val ∘ π₀ =ᶠ[𝓝 z] (0 : ℂ → ℝ) := by
    filter_upwards [isCoveringMap_costaTorusProjection.continuous.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport u.val).isOpen_compl.mem_nhds hx)] with w hw
    exact image_eq_zero_of_notMem_tsupport (f := u.val) (x := π₀ w) hw
  change costaCompactScalarLaplacian u (π₀ z) + costaCompactifiedPotential (π₀ z) * u.val (π₀ z) = 0
  rw [costaCompactScalarLaplacian_lift,(laplacian_congr_nhds he).eq_of_nhds,
    show u.val (π₀ z) = 0 from image_eq_zero_of_notMem_tsupport hx]
  simp [Pi.zero_def]

lemma mixed_pair {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (a b c : C(X,ℝ)) (v : Lp ℝ 2 μ) :
    inner ℝ (ContinuousMap.toLp 2 μ ℝ a) v -
      inner ℝ (ContinuousMap.toLp 2 μ ℝ b) (ContinuousMap.toLp 2 μ ℝ c) =
    ∫ x, a x * v x - b x * c x ∂μ := by
  rw [L2.inner_def,L2.inner_def,← integral_sub (L2.integrable_inner ..) (L2.integrable_inner ..)]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ a,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ b,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ c] with x ha hb hc
  simp only [Real.inner_apply,ha,hb,hc,mul_comm]

local notation "X" => CostaPhysicalHoleCarrier
local notation "μ" => costaPhysicalHoleFlatAreaMeasure
local notation "R" => costaPhysicalHoleBoundaryRiemannianMeasure
local notation "E" => costaArticlePhysicalHoleShiftedRobinExponential
local notation "L" => costaBoundaryPhysicalL2
local notation "V" => costaPhysicalHoleValueL2
local notation "J" => costaWeightedHoleJacobiContinuousOperator
local notation "A" => costaWeightedSourceBoundaryRobinContinuousOperator
attribute [local instance] weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

theorem costaArticle_integral_transposition
    (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
    (α : ℝ≥0) (v : Lp ℝ 2 (μ s)) (Y : Lp ℝ 2 (R H s hs ha))
    (f : C(X s,ℝ)) (g : C(B s,ℝ))
    (he : ∀ w : CostaPhysicalHoleWeightedSource H s hs α,
      inner ℝ (V s (J H s hs α w)) v -
        inner ℝ (V s f) (V s (costaPhysicalHoleWeightedSourceValue H s hs α w)) =
      inner ℝ (L H s hs ha (E H s hs ha * A H s hs hn α w)) Y -
        inner ℝ (L H s hs ha (E H s hs ha * g))
          (L H s hs ha (costaWeightedSourceBoundaryValue H s hs α w)))
    (u : costaCompactC2ScalarDomain) (hh : MemHolder α (costaCompactC2Hessian u)) :
    let b := A H s hs hn α (costaArticleCompactTest H s hs α u hh)
    let ρ := E H s hs ha
    (∫ x : X s, costaCompactJacobiOperator u x.val * v x - f x * u.val x.val ∂μ s) =
      ∫ x : B s, ρ x * b x * Y x - ρ x * g x * u.val x.val ∂R H s hs ha := by
  intro b ρ
  let : IsFiniteMeasure (μ s) := costaPhysicalHoleFlatAreaMeasure_isFinite s
  let : IsFiniteMeasure (R H s hs ha) := costaPhysicalHoleBoundaryRiemannianMeasure_isFinite H s hs ha
  let w := costaArticleCompactTest H s hs α u hh
  have h := he w
  refine Eq.trans ?_ (h.trans ?_)
  · rw [show V s = ContinuousMap.toLp 2 (μ s) ℝ from rfl,mixed_pair]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only [w]
      rw [costaArticleCompactTest_jacobi,costaArticleCompactTest_value]
  · rw [show L H s hs ha = ContinuousMap.toLp 2 (R H s hs ha) ℝ from rfl,mixed_pair]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      have hx : costaWeightedSourceBoundaryValue H s hs α w x = u.val x.val :=
        costaArticleCompactTest_value H s hs α u hh (costaPhysicalBoundaryToHole s x)
      dsimp only [ContinuousMap.mul_apply]
      rw [hx]

theorem CostaArticleConformalPatch.local_transposition
    (H : HoffmanMeeks1985CostaEmbeddedness) (hs : 0 < s)
    (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H) :
    ∃ a : ℝ, 0 < a ∧ a < P.r ∧ ∃ p : ℝ → B s, Continuous p ∧
      (∀ t, |t| ≤ a → (p t).val = π₀ (P.e t)) ∧
      ∀ (α : ℝ≥0), α ≤ 1 →
      ∀ (v : Lp ℝ 2 (μ s)) (Y : Lp ℝ 2 (R H s hs ha)) (f : C(X s,ℝ)) (g : C(B s,ℝ)),
      (∀ w : CostaPhysicalHoleWeightedSource H s hs α,
        inner ℝ (V s (J H s hs α w)) v -
          inner ℝ (V s f) (V s (costaPhysicalHoleWeightedSourceValue H s hs α w)) =
        inner ℝ (L H s hs ha (E H s hs ha * A H s hs hn α w)) Y -
          inner ℝ (L H s hs ha (E H s hs ha * g))
            (L H s hs ha (costaWeightedSourceBoundaryValue H s hs α w))) →
      ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 a →
      let j := fun z => ‖deriv (⇑P.e) z‖ ^ 2
      let k := fun t : ℝ => ‖deriv (⇑P.e) t‖ * E H s hs ha (p t)
      (∫ z in costaArticle_upperHalfDisk P.r,
        (Δ ψ z + j z * costaCompactifiedPotential (π₀ (P.e z)) * ψ z) *
          costaArticle_patch_reading s v P.e z - j z * costaArticle_patch_reading s f P.e z * ψ z) =
      ∫ t in closedBall (0 : ℝ) a, (-fderiv ℝ ψ t Complex.I + k t * s⁻¹ * ψ t) * Y (p t) -
        k t * g (p t) * ψ t := by
  obtain ⟨a,hpos,hlt,p,hp,hval,hm⟩ := P.length_transposition H hs ha hn
  refine ⟨a,hpos,hlt,p,hp,hval,?_⟩
  intro α hl v Y f g he ψ hψ ht j k
  obtain ⟨u,hh,hu,hw⟩ := P.lift_test α hl ψ hψ (ht.trans (ball_subset_ball hlt.le))
  have h := costaArticle_integral_transposition H s hs ha hn α v Y f g he u hh
  have harea := P.area_transposition v f u
  have hlen := hm _ (isCompact_closedBall _ _) (Subset.refl _) Y g α u hh
  have hb := P.test_boundary_support a hlt p hval u (hu.trans (image_mono (image_mono ht)))
  dsimp only at harea hlen h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at harea
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at hlen
    · refine Eq.trans ?_ (harea.symm.trans (h.trans (hlen.trans ?_)))
      · apply setIntegral_congr_fun (costaArticle_upperHalfDisk_compact _).measurableSet
        intro z hz
        have heq := hw z hz.1
        dsimp only [j]
        rw [(laplacian_congr_nhds heq).eq_of_nhds,heq.eq_of_nhds]
      · apply setIntegral_congr_fun isClosed_closedBall.measurableSet
        intro t ht'
        have hr : |t| ≤ a := by simpa [mem_closedBall] using ht'
        have heq := hw (t : ℂ) (by simpa [mem_closedBall] using hr.trans hlt.le)
        dsimp only [k]
        rw [heq.fderiv_eq,heq.eq_of_nhds]
    · intro x hx
      have hout : x.val ∉ tsupport u.val := fun h => hx (hb x h)
      have hd (w : ℂ) : costaCompactC2Gradient u x.val w = 0 :=
        image_eq_zero_of_notMem_tsupport (f := costaCompactScalarDirectionalDerivative u.val w)
          (fun h => hout (costaCompactScalarDirectionalDerivative_tsupport_subset
            (costaCompactC2ContinuousInclusion u) w h))
      rw [costaArticleCompactTest_robin,hd,image_eq_zero_of_notMem_tsupport hout]
      ring
  · intro x hx
    have hout : x.val ∉ tsupport u.val := by
      intro hm'
      apply hx
      rw [P.image_side]
      exact ⟨image_mono (image_mono (ht.trans ((ball_subset_ball hlt.le).trans
        ball_subset_closedBall))) (hu hm'),x.property⟩
    rw [jacobi_outside u _ hout,image_eq_zero_of_notMem_tsupport hout]
    ring

theorem costaArticle_local_weak_robin (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
        (q : B s), ∃ P : CostaArticleConformalPatch s q,
      ∃ a : ℝ, 0 < a ∧ a < P.r ∧ ∃ p : ℝ → B s, Continuous p ∧
        (∀ t, |t| ≤ a → (p t).val = π₀ (P.e t)) ∧
        ∀ (α : ℝ≥0), α ≤ 1 → ∀ (m : ℝ) (hm : 0 < m)
        (hf : ∀ x : B s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular H s ha x)))
        (f : C(X s,ℝ)) (g : C(B s,ℝ))
        (U : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α),
      let W := costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α
      let Y := costaArticleCompletedTrace H s hs ha hn α m hm hf U
      (∀ v, inner ℝ U v - (costaCompactifiedPotentialSup + 1) * inner ℝ (W U) (W v) =
        (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α (-f) g).fromCompletion v) →
      ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 a →
      let j := fun z => ‖deriv (⇑P.e) z‖ ^ 2
      let k := fun t : ℝ => ‖deriv (⇑P.e) t‖ * E H s hs ha (p t)
      (∫ z in costaArticle_upperHalfDisk P.r,
        (Δ ψ z + j z * costaCompactifiedPotential (π₀ (P.e z)) * ψ z) *
          costaArticle_patch_reading s (W U) P.e z - j z * costaArticle_patch_reading s f P.e z * ψ z) =
      ∫ t in closedBall (0 : ℝ) a, (-fderiv ℝ ψ t Complex.I + k t * s⁻¹ * ψ t) * Y (p t) -
        k t * g (p t) * ψ t := by
  let C := costaArticle_conformal_patch_exists H
  let D := costaArticle_boundary_transposition H
  refine ⟨min C.choose D.choose,lt_min C.choose_spec.1 D.choose_spec.1,?_⟩
  intro s hs hd ha hn q
  obtain ⟨P⟩ := C.choose_spec.2 s hs (lt_min_iff.mp hd).1 q
  obtain ⟨a,hpos,hlt,p,hp,hval,h⟩ := P.local_transposition H hs ha hn
  refine ⟨P,a,hpos,hlt,p,hp,hval,?_⟩
  intro α hl m hm hf f g U W Y he
  exact h α hl (W U) Y f g
    (D.choose_spec.2 s hs (lt_min_iff.mp hd).2 ha hn α m hm hf f g U he)

end SteklovLean.Costa
