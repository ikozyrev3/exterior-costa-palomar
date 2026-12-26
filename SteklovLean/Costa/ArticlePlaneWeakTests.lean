module

public import SteklovLean.Costa.ArticleInteriorPoisson

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Filter Metric InnerProductSpace Laplacian
open scoped Topology ContDiff NNReal Laplacian
set_option maxHeartbeats 2000000

theorem costaArticle_periodized_laplacian (f : ℂ → ℝ) (hc : HasCompactSupport f)
    (hf : ContDiff ℝ ∞ f) (u : costaCompactC2ScalarDomain)
    (hu : u.val = costaTorusPeriodization f) :
    costaCompactScalarLaplacian u = costaTorusPeriodization (Δ f) := by
  funext q
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective q
  change costaCompactScalarLaplacian u (costaTorusProjection z) =
    costaTorusPeriodization (Δ f) (costaTorusProjection z)
  rw [costaCompactScalarLaplacian_lift,hu,costaTorusPeriodization_coe,
    show costaTorusPeriodization f ∘ costaTorusProjection = costaLatticePeriodization f from
      funext (costaTorusPeriodization_coe f)]
  have h2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  rw [costaPlane_C2_laplacian_direction_trace _ ((costaLatticePeriodization_contDiff f hc hf).of_le
    (by simp)),costaPlane_C2_laplacian_direction_trace f h2]
  dsimp only
  rw [
    costaLatticePeriodization_mixed_fderiv f hc h2,costaLatticePeriodization_mixed_fderiv f hc h2]
  unfold costaLatticePeriodization
  exact (Summable.tsum_add
    (costaLatticePeriodization_summable _ ((hc.fderiv_apply ℝ 1).fderiv_apply ℝ 1) z)
    (costaLatticePeriodization_summable _ ((hc.fderiv_apply ℝ Complex.I).fderiv_apply ℝ Complex.I) z)).symm

theorem costaArticle_plane_weak_test (K : Set CostaParameterTorus)
    (r : C(CostaParameterTorus,ℝ)) (α : ℝ≥0) (hl : α ≤ 1)
    (he : ∀ t : costaCompactC2ScalarDomain, MemHolder α (costaCompactC2Hessian t) →
      tsupport t.val ⊆ K → (∫ q, costaCompactScalarLaplacian t q * r q ∂costaTorusHaarProbability) = 0)
    (c : ℂ) (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hb : tsupport f ⊆ closedBall c (1/4)) (hk : tsupport f ⊆ costaTorusProjection ⁻¹' K) :
    (∫ z : ℂ, Δ f z * r (costaTorusProjection z)) = 0 := by
  have hc : HasCompactSupport f := (isCompact_closedBall c _).of_isClosed_subset (isClosed_tsupport _) hb
  let p := costaTorusPeriodization f
  have hd : ContDiff ℝ ∞ (p ∘ costaTorusProjection) := by
    rw [show p ∘ costaTorusProjection = costaLatticePeriodization f from
      funext (costaTorusPeriodization_coe f)]
    exact costaLatticePeriodization_contDiff f hc hf
  let u : costaCompactC2ScalarDomain := ⟨p,costaTorus_C2_of_contDiff_cover p
    (costaTorusPeriodization_continuous f hc hf) (hd.of_le (by simp))⟩
  have ht : tsupport u.val ⊆ K := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := costaTorusPeriodization_tsupport_subset_projection_image f hc hq
    exact hk hz
  have h := he u (costaCompactC4_hessian_memHolder u (hd.of_le (by simp)) α hl) ht
  have hz (w : ℂ) (hw : 1 / 4 < ‖w - c‖) : Δ f w = 0 := by
    have hn : w ∉ tsupport f := fun h => hw.not_ge (by simpa [mem_closedBall,dist_eq_norm] using hb h)
    have hd' (v : ℂ) : fderiv ℝ (fun y => fderiv ℝ f y v) w v = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x v)
        (fun h' => hn (tsupport_fderiv_apply_subset ℝ v (tsupport_fderiv_apply_subset ℝ v h')))
    rw [costaPlane_C2_laplacian_direction_trace _ (hf.of_le (by simp)) ]
    dsimp only
    rw [hd',hd',add_zero]
  rw [costaArticle_periodized_laplacian f hc hf u rfl,
    costaTorusPeriodization_integral_pair_centered_small_support _ c hz] at h
  exact h

lemma lap_trace (f : ℂ → ℝ) (hf : ContDiff ℝ 2 f) (z : ℂ) :
    Δ f z = costaFlatHessianTrace (fderiv ℝ (fderiv ℝ f) z) := by
  rw [costaPlane_C2_laplacian_direction_trace f hf]
  dsimp only
  rw [costaPlane_C2_mixed_eq_hessian f hf,costaPlane_C2_mixed_eq_hessian f hf]
  rfl

lemma trace_residual (z : ℂ) (hz : z ≠ 0) :
    costaFlatHessianTrace (costaPlaneLogHessianCutoffRemainder z) = costaPlaneLogResidual z := by
  rw [costaPlaneLogResidual_formula hz,lap_trace _ (costaPlaneLogCutoff.contDiff (n := 2))]
  simp only [costaPlaneLogHessianCutoffRemainder,map_add,map_smul,smul_eq_mul,
    costaFlatHessianTrace_apply,costaSymmetricRealTensor_apply]
  ring

theorem costaArticle_log_test_split (t : ℝ) (ht : 0 < t) (z : ℂ) :
    Δ (costaPlaneRegularizedLocalLogPotential t) z =
      costaPlaneLogDensity t z * costaPlaneLogCutoff z +
        costaFlatHessianTrace (costaPlaneRegularizedLogHessianCutoffRemainder t z) := by
  have hd : costaFlatHessianTrace (costaPlaneRegularizedLogHessian t z) =
      costaPlaneLogDensity t z := by
    have h := costaPlaneRegularizedLogPotential_laplacian t ht z
    rw [lap_trace _ ((costaPlaneRegularizedLogPotential_contDiff t ht).of_le (by simp)),
      costaPlaneRegularizedLogPotential_fderiv t ht] at h
    exact h
  rw [lap_trace _ ((costaPlaneRegularizedLocalLogPotential_contDiff t ht).of_le (by simp)),
    costaPlaneRegularizedLocalLogPotential_hessian_split t ht,map_add,map_smul,hd,smul_eq_mul,mul_comm]

lemma trace_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (g : ℂ → ℝ) (hg : Continuous g) (B : ℝ) (hb : ∀ z, ‖g z‖ ≤ B)
    (R : ℝ → ℂ → E) (r : ℂ → E) (hr : Integrable r volume)
    (hR : ∀ t, 0 < t → Integrable (R t) volume)
    (h : Tendsto (fun t => ∫ z, ‖R t z - r z‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => ∫ z, L (R t z) * g z) (𝓝[>] 0) (𝓝 (∫ z, L (r z) * g z)) := by
  have hi := (L.integrable_comp hr).mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hb)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (show Tendsto (fun t => ‖L‖ * (∫ z, ‖R t z - r z‖) * B) (𝓝[>] 0) (𝓝 0) by
      simpa using (h.const_mul ‖L‖).mul_const B)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hj := (L.integrable_comp (hR t ht)).mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hb)
  rw [← integral_sub hj hi,← integral_const_mul,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hj.sub hi).norm
    ((((hR t ht).sub hr).norm.const_mul ‖L‖).mul_const B) ?_)
  intro z
  dsimp only
  rw [← sub_mul,← map_sub,norm_mul]
  exact mul_le_mul (L.le_opNorm _) (hb z) (norm_nonneg _) (by positivity)

attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
set_option backward.isDefEq.respectTransparency false in
theorem costaArticle_log_test_limit (g : ℂ → ℝ) (hg : Continuous g)
    (B : ℝ) (hb : ∀ z, ‖g z‖ ≤ B) :
    Tendsto (fun t => ∫ z : ℂ, Δ (costaPlaneRegularizedLocalLogPotential t) z * g z)
      (𝓝[>] 0) (𝓝 (g 0 + ∫ z, costaPlaneLogResidual z * g z)) := by
  let f := fun z => costaPlaneLogCutoff z * g z
  have hc : Continuous f := costaPlaneLogCutoff.continuous.mul hg
  have hd := costaPlaneLogDensity_integral_compact_test_tendsto f hc
    costaPlaneLogCutoff.hasCompactSupport.mul_right
  have h0 : f 0 = g 0 := by
    unfold f
    rw [costaPlaneLogCutoff.one_of_mem_closedBall (mem_closedBall_self
      costaPlaneLogCutoff.rIn_pos.le),one_mul]
  rw [h0] at hd
  have hr := trace_limit costaFlatHessianTrace g hg B hb costaPlaneRegularizedLogHessianCutoffRemainder costaPlaneLogHessianCutoffRemainder
    costaPlaneLogHessianCutoffRemainder_integrable
    costaPlaneRegularizedLogHessianCutoffRemainder_integrable
    costaPlaneRegularizedLogHessianCutoffRemainder_norm_sub_integral_tendsto
  have he : (∫ z, costaFlatHessianTrace (costaPlaneLogHessianCutoffRemainder z) * g z) =
      ∫ z, costaPlaneLogResidual z * g z := by
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ z : ℂ ∂volume, z ≠ 0 by simp [ae_iff]] with z hz
    rw [trace_residual z hz]
  rw [he] at hr
  apply (hd.add hr).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hi := (costaPlaneLogDensity_integrable t ht).mul_bdd hc.aestronglyMeasurable
    (Eventually.of_forall (fun z => show ‖f z‖ ≤ B from by
      unfold f
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg costaPlaneLogCutoff.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) costaPlaneLogCutoff.le_one).trans (hb z)))
  have hj := (costaFlatHessianTrace.integrable_comp
    (costaPlaneRegularizedLogHessianCutoffRemainder_integrable t ht)).mul_bdd
      hg.aestronglyMeasurable (Eventually.of_forall hb)
  rw [← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards with z
  rw [costaArticle_log_test_split t ht,add_mul,mul_assoc]

lemma scaled_test (g : ℂ → ℝ) (x : ℂ) (a : ℝ) (ha : 0 < a)
    (t : ℝ) (ht : 0 < t) :
    let L := costaPlaneRegularizedLocalLogPotential t
    (∫ z : ℂ, Δ (fun y => L (a⁻¹ • (x - y))) z * g z) =
      ∫ z : ℂ, Δ L z * g (x - a • z) := by
  intro L
  let F := fun z => Δ (fun y => L (a⁻¹ • (x - y))) z * g z
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
    (fun z => F (x-z)) a (hR := ha.le)
  rw [integral_sub_left_eq_self F,Complex.finrank_real_complex,smul_eq_mul] at h
  have he (z : ℂ) : F (x-a • z) = (a ^ 2)⁻¹ * (Δ L z * g (x-a • z)) := by
    have hL : ContDiff ℝ 2 L :=
      (costaPlaneRegularizedLocalLogPotential_contDiff t ht).of_le (by simp)
    have e : (fun y => L (a⁻¹ • (x-y))) = fun y => L (a⁻¹ • x + (-a⁻¹) • y) := by
      funext y
      rw [smul_sub,neg_smul,sub_eq_add_neg]
    unfold F
    rw [e,costaLaplacian_comp_affine_real_smul_on L isOpen_univ hL.contDiffOn _ _ _
      (mem_univ _),neg_smul,← sub_eq_add_neg,← smul_sub,sub_sub_cancel,
      inv_smul_smul₀ ha.ne',neg_sq,inv_pow,mul_assoc]
  apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 ha.ne'))
  rw [← h,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall he)

theorem costaArticle_plane_weyl (g : ℂ → ℝ) (hg : Continuous g)
    (B : ℝ) (hb : ∀ z, ‖g z‖ ≤ B) (S : Set ℂ)
    (he : ∀ (c : ℂ) (f : ℂ → ℝ), ContDiff ℝ ∞ f →
      tsupport f ⊆ closedBall c (1/4) → tsupport f ⊆ S →
      (∫ z : ℂ, Δ f z * g z) = 0)
    (p : ℂ) (hp : p ∈ interior S) : ContDiffAt ℝ ∞ g p := by
  obtain ⟨d,hd,hds⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let a := min d 1
  have ha : 0 < a := lt_min hd one_pos
  have had : a ≤ d := min_le_left _ _
  have ha1 : a ≤ 1 := min_le_right _ _
  let G := fun y : ℂ => g (a • y)
  let R := convolution costaPlaneLogResidual G (ContinuousLinearMap.mul ℝ ℝ) volume
  have hc : Continuous G := by unfold G; fun_prop
  have hr : ContDiff ℝ ∞ R := costaPlaneLogResidual_hasCompactSupport.contDiff_convolution_left
    (ContinuousLinearMap.mul ℝ ℝ) costaPlaneLogResidual_contDiff hc.locallyIntegrable
  have hsm : ContDiff ℝ ∞ (fun x : ℂ => -R (a⁻¹ • x)) :=
    (hr.comp (show ContDiff ℝ ∞ (fun x : ℂ => a⁻¹ • x) by fun_prop)).neg
  apply hsm.contDiffAt.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds p (half_pos ha)] with x hx
  let b := fun z : ℂ => g (x - a • z)
  have hlim := costaArticle_log_test_limit b (by unfold b; fun_prop) B (fun z => hb _)
  have hz : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (∫ z : ℂ, Δ (costaPlaneRegularizedLocalLogPotential t) z * b z) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    let L := costaPlaneRegularizedLocalLogPotential t
    let f := fun y => L (a⁻¹ • (x-y))
    have hs : tsupport f ⊆ closedBall x (a/4) := by
      apply closure_minimal _ isClosed_closedBall
      intro y hy
      by_contra h
      apply hy
      apply costaPlaneRegularizedLocalLogPotential_zero_outside
      rw [norm_smul,Real.norm_of_nonneg (by positivity),← dist_eq_norm,dist_comm,
        lt_inv_mul_iff₀ ha]
      rw [mem_closedBall,not_le] at h
      linarith
    unfold b
    rw [← scaled_test g x a ha t ht]
    refine he x f ((costaPlaneRegularizedLocalLogPotential_contDiff t ht).comp
      (show ContDiff ℝ ∞ (fun y : ℂ => a⁻¹ • (x-y)) by fun_prop)) (hs.trans
        (closedBall_subset_closedBall (by linarith))) ?_
    intro y hy
    apply hds
    have h1 := mem_closedBall.mp (hs hy)
    exact mem_ball.mpr ((dist_triangle y x p).trans_lt (by linarith [mem_ball.mp hx]))
  have hzero := tendsto_nhds_unique (hlim.congr' hz) tendsto_const_nhds
  have hR : R (a⁻¹ • x) = ∫ z, costaPlaneLogResidual z * b z := by
    apply integral_congr_ae
    filter_upwards with z
    change costaPlaneLogResidual z * g (a • (a⁻¹ • x - z)) = _
    rw [smul_sub,smul_inv_smul₀ ha.ne']
  rw [hR,← eq_neg_iff_add_eq_zero.mpr hzero]
  simp [b]

open Manifold
local notation "T" => CostaParameterTorus

theorem costaArticle_harmonic_cutoff (K : Set T) (hk : IsCompact K)
    (B : Set T) (ho : IsOpen B) (hi : K ⊆ B)
    (r : C(T,ℝ)) (α : ℝ≥0) (hl : α ≤ 1)
    (he : ∀ t : costaCompactC2ScalarDomain, MemHolder α (costaCompactC2Hessian t) →
      tsupport t.val ⊆ closure B →
      (∫ q, costaCompactScalarLaplacian t q * r q ∂costaTorusHaarProbability) = 0) :
    ∃ w : costaCompactC2ScalarDomain, MemHolder α (costaCompactC2Hessian w) ∧
      ∀ q ∈ K, w.val q = r q := by
  obtain ⟨D,hD,hkD,hDB⟩ := normal_exists_closure_subset hk.isClosed ho hi
  obtain ⟨b,h1,h0,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, ℂ) (n := 4) hk.isClosed (show K ⊆ interior D by rwa [hD.interior_eq])
  let w := fun q => b q * r q
  have hc := isCoveringMap_costaTorusProjection.continuous
  have hd : ContDiff ℝ 4 (w ∘ costaTorusProjection) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : costaTorusProjection z ∈ B
    · have hmem : z ∈ interior (costaTorusProjection ⁻¹' closure B) :=
        mem_interior_iff_mem_nhds.mpr (mem_of_superset ((ho.preimage hc).mem_nhds hz)
          (preimage_mono subset_closure))
      have hr := costaArticle_plane_weyl (r ∘ costaTorusProjection) (r.continuous.comp hc)
        ‖r‖ (fun x => r.norm_coe_le_norm _) _ (costaArticle_plane_weak_test _ r α hl he) z hmem
      have hb : ContDiff ℝ 4 (b ∘ costaTorusProjection) :=
        contMDiff_iff_contDiff.mp (b.contMDiff.comp
          (contMDiff_costaTorusProjection.of_le (by simp)))
      exact hb.contDiffAt.mul (hr.of_le (by simp))
    · have hn : costaTorusProjection z ∈ (closure D)ᶜ := fun h => hz (hDB h)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_closure.isOpen_compl.preimage hc).mem_nhds hn] with x hx
      exact mul_eq_zero_of_left (h0 _ (fun h => hx (subset_closure h))) _
  let u : costaCompactC2ScalarDomain := ⟨w,costaTorus_C2_of_contDiff_cover w
    (b.contMDiff.continuous.mul r.continuous) (hd.of_le (by norm_num))⟩
  refine ⟨u,costaCompactC4_hessian_memHolder u hd α hl,?_⟩
  intro q hq
  change b q * r q = r q
  rw [h1.self_of_nhdsSet q hq,one_mul]

/-- Interior C²ᵅ regularity on each compact subset of the actual physical exterior. -/
theorem costaArticle_interior_C2_holder (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
        (α : ℝ≥0), 0 < α → α < 1 → ∀ (m : ℝ) (hm : 0 < m)
        (hf : ∀ q : CostaPhysicalHoleBoundary s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular H s ha q)))
        (f : CostaPhysicalHoleHolderTarget H s α) (g : C(CostaPhysicalHoleBoundary s,ℝ))
        (U : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α),
      let V := costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α
      let F := costaPhysicalHoleHolderTargetToContinuous H s hs α f
      (∀ v, inner ℝ U v - (costaCompactifiedPotentialSup + 1) * inner ℝ (V U) (V v) =
        (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α (-F) g).fromCompletion v) →
      ∀ K : Set T, IsCompact K → K ⊆ interior (costaPhysicalHoleDomain s) →
        ∃ u : costaCompactC2ScalarDomain, MemHolder α (costaCompactC2Hessian u) ∧
          ∀ᵐ q ∂costaPhysicalHoleFlatAreaMeasure s, q.val ∈ K → V U q = u.val q.val := by
  let R := costaArticle_interior_harmonic_remainder H
  refine ⟨R.choose,R.choose_spec.1,?_⟩
  intro s hs hd ha hn α hp hl m hm hf f g U V F he K hk hi
  obtain ⟨B,ho,hkB,hBi⟩ := normal_exists_closure_subset hk.isClosed isOpen_interior hi
  obtain ⟨u,r,hu,hv,hr⟩ := R.choose_spec.2 s hs hd ha hn α hp hl m hm hf f g U he
    (closure B) isClosed_closure.isCompact hBi
  obtain ⟨w,hw,heq⟩ := costaArticle_harmonic_cutoff K hk B ho hkB r α hl.le hr
  refine ⟨u+w,?_,?_⟩
  · apply (costaHolderSourceToCompactC2_range α _).mp
    obtain ⟨a,ha'⟩ := (costaHolderSourceToCompactC2_range α u).mpr hu
    obtain ⟨b,hb'⟩ := (costaHolderSourceToCompactC2_range α w).mpr hw
    exact ⟨a+b,by rw [map_add,ha',hb']⟩
  · filter_upwards [hv] with q hq
    intro hK
    change _ = u.val q.val + w.val q.val
    rw [heq _ hK]
    exact hq (subset_closure (hkB hK))

local notation "μ" => costaTorusHaarProbability

theorem costaArticle_interior_pointwise (s : ℝ) (K : Set T)
    (hi : K ⊆ interior (costaPhysicalHoleDomain s))
    (α : ℝ≥0) (hl : α ≤ 1) (v : Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure s))
    (F : C(CostaPhysicalHoleCarrier s,ℝ))
    (he : ∀ t : costaCompactC2ScalarDomain, MemHolder α (costaCompactC2Hessian t) →
      tsupport t.val ⊆ interior (costaPhysicalHoleDomain s) →
      inner ℝ (costaContinuousToHaarL2 (costaCompactJacobiContinuousOperator t))
        (costaPhysicalHoleZeroExtension s v) =
      inner ℝ (costaCompactC2ToHaarL2 t)
        (costaPhysicalHoleZeroExtension s (costaPhysicalHoleValueL2 s F)))
    (u : costaCompactC2ScalarDomain)
    (hv : ∀ᵐ q ∂costaPhysicalHoleFlatAreaMeasure s, q.val ∈ K → v q = u.val q.val)
    (x : CostaPhysicalHoleCarrier s) (hx : x.val ∈ interior K) :
    costaCompactJacobiOperator u x.val = F x := by
  obtain ⟨a,ha⟩ := F.exists_extension (costaPhysicalHoleDomain_isClosed s).isClosedEmbedding_subtypeVal
  have hF (q : CostaPhysicalHoleCarrier s) : a q.val = F q := DFunLike.congr_fun ha q
  let b := costaCompactJacobiContinuousOperator u - a
  have hae : ∀ᵐ q ∂μ, q ∈ interior K → b q = 0 := by
    apply isOpen_interior.ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ, ℂ)
      (b.continuous.locallyIntegrable.locallyIntegrableOn (interior K))
    intro g hg _ hs
    let t : costaCompactC2ScalarDomain := ⟨g,hg.of_le (by simp)⟩
    have hd : ContDiff ℝ 4 (t.val ∘ costaTorusProjection) :=
      contMDiff_iff_contDiff.mp ((hg.comp contMDiff_costaTorusProjection).of_le (by simp))
    have ht : tsupport t.val ⊆ K := hs.trans interior_subset
    have h := he t (costaCompactC4_hessian_memHolder t hd α hl) (ht.trans hi)
    have hK := hi.trans interior_subset
    have hL := costaArticle_local_pairing s K hK (costaCompactJacobiContinuousOperator t)
      (costaCompactC2ContinuousInclusion u) (fun q hq => costaArticle_jacobi_zero_outside t q
        (fun h' => hq (ht h'))) v hv
    let ν := costaPhysicalHoleFlatAreaMeasure s
    let : IsFiniteMeasure ν := costaPhysicalHoleFlatAreaMeasure_isFinite s
    have hR := costaArticle_local_pairing s K hK (costaCompactC2ContinuousInclusion t) a
      (fun q hq => image_eq_zero_of_notMem_tsupport (f := t.val) (fun h' => hq (ht h')))
      (costaPhysicalHoleValueL2 s F) (by
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν F] with q hq
        exact fun _ => hq.trans (hF q).symm)
    have hsym := integral_costaCompactJacobiOperator_symmetric t u
    have eq : (∫ q, g q * costaCompactJacobiContinuousOperator u q ∂μ) = ∫ q, g q * a q ∂μ :=
      hsym.symm.trans (hL.symm.trans (h.trans hR))
    have hint (c : C(T,ℝ)) : Integrable (fun q => g q * c q) μ :=
      (hg.continuous.mul c.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [smul_eq_mul,b,ContinuousMap.sub_apply,mul_sub]
    rw [integral_sub (hint _) (hint _),eq,sub_self]
  have hz : b x.val = 0 := Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' isOpen_interior.measurableSet).mpr hae)
    isOpen_interior b.continuous.continuousOn continuous_const.continuousOn hx
  exact (sub_eq_zero.mp hz).trans (hF x)


theorem costaArticle_interior_classical (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
        (α : ℝ≥0), 0 < α → α < 1 → ∀ (m : ℝ) (hm : 0 < m)
        (hf : ∀ q : CostaPhysicalHoleBoundary s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular H s ha q)))
        (f : CostaPhysicalHoleHolderTarget H s α) (g : C(CostaPhysicalHoleBoundary s,ℝ))
        (U : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α),
      let V := costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α
      let F := costaPhysicalHoleHolderTargetToContinuous H s hs α f
      (∀ v, inner ℝ U v - (costaCompactifiedPotentialSup + 1) * inner ℝ (V U) (V v) =
        (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α (-F) g).fromCompletion v) →
      ∀ K : Set T, IsCompact K → K ⊆ interior (costaPhysicalHoleDomain s) →
        ∃ u : costaCompactC2ScalarDomain, MemHolder α (costaCompactC2Hessian u) ∧
          (∀ᵐ q ∂costaPhysicalHoleFlatAreaMeasure s, q.val ∈ K → V U q = u.val q.val) ∧
          ∀ q : CostaPhysicalHoleCarrier s, q.val ∈ K → costaCompactJacobiOperator u q.val = F q := by
  let R := costaArticle_interior_C2_holder H
  let J := costaArticle_interior_weak_jacobi H
  refine ⟨min R.choose J.choose,lt_min R.choose_spec.1 J.choose_spec.1,?_⟩
  intro s hs hd ha hn α hp hl m hm hf f g U V F he K hk hi
  obtain ⟨B,ho,hkB,hBi⟩ := normal_exists_closure_subset hk.isClosed isOpen_interior hi
  obtain ⟨u,hu,hv⟩ := R.choose_spec.2 s hs (lt_min_iff.mp hd).1 ha hn α hp hl m hm hf f g U he
    (closure B) isClosed_closure.isCompact hBi
  refine ⟨u,hu,?_,?_⟩
  · filter_upwards [hv] with q hq
    exact fun h => hq (subset_closure (hkB h))
  · intro q hq
    exact costaArticle_interior_pointwise s _ hBi α hl.le (V U) F
      (J.choose_spec.2 s hs (lt_min_iff.mp hd).2 ha hn α m hm hf F g U he) u hv q
      (mem_interior_iff_mem_nhds.mpr (mem_of_superset (ho.mem_nhds (hkB hq)) subset_closure))

end SteklovLean.Costa
