module

public import SteklovLean.Costa.ArticleConformalPullback

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory InnerProductSpace Laplacian Filter Set Metric
open scoped Topology ContDiff
set_option maxHeartbeats 1200000

local notation "G" => costaPlaneLocalizedLogPotential

lemma shifted_log_test (ψ : ℂ → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (ht : tsupport ψ ⊆ ball 0 (1/16 : ℝ)) (x : ℂ) (hx : ‖x‖ ≤ 1/16) :
    (∫ z : ℂ, G (z - x) * Δ ψ z) = ψ x := by
  let f := fun z : ℂ => ψ (z + x)
  have hc : HasCompactSupport ψ := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) (ht.trans ball_subset_closedBall)
  have hfc : HasCompactSupport f := hc.comp_homeomorph (Homeomorph.addRight x)
  have hf : ContDiff ℝ 2 f := hψ.comp (contDiff_id.add contDiff_const)
  have h := costaPlaneLocalizedLogPotential_distributional_laplacian f hf hfc
  have hr (z : ℂ) : costaPlaneLogResidual z * f z = 0 := by
    by_cases hz : z + x ∈ tsupport ψ
    · have hb : ‖z + x‖ < 1/16 := by simpa [mem_ball] using ht hz
      have hl : ‖z‖ < 1/8 := by
        have hle := norm_sub_le (z+x) x
        rw [add_sub_cancel_right] at hle
        linarith
      rw [costaPlaneLogResidual_zero_near_pole z hl,zero_mul]
    · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (f := ψ) hz)
  have hd (z : ℂ) : Δ f z = Δ ψ (z + x) := by
    have ha : AnalyticAt ℂ (fun y : ℂ => y + x) z := analyticAt_id.add analyticAt_const
    have he := costaArticle_holomorphic_laplacian ha hψ.contDiffAt
    simpa [f,Function.comp_def] using he
  rw [← integral_add_right_eq_self (fun z => G (z - x) * Δ ψ z) x]
  simp only [hr,integral_zero,add_zero,hd] at h
  simpa only [add_sub_cancel_right,f,zero_add] using h

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

def costaArticle_log_layer (μ : Measure X) (p : X → ℂ) (g : X → ℝ) (z : ℂ) : ℝ :=
  ∫ t, g t * G (z - p t) ∂μ

omit [SFinite μ] in
lemma layer_prod {p : X → ℂ} (hp : Measurable p) {g : X → ℝ}
    (hg : Integrable g μ) :
    Integrable (fun w : X × ℂ => g w.1 * G (w.2 - p w.1)) (μ.prod volume) := by
  have hm : Measurable G := by
    unfold costaPlaneLocalizedLogPotential costaPlaneLogPotential
    exact costaPlaneLogCutoff.continuous.measurable.mul
      (measurable_const.mul (Real.measurable_log.comp (measurable_id.norm.pow_const 2)))
  apply (integrable_prod_iff (hg.aestronglyMeasurable.comp_fst.mul
    (hm.comp (measurable_snd.sub (hp.comp measurable_fst))).aestronglyMeasurable)).mpr
  refine ⟨ae_of_all _ fun t =>
    (costaPlaneLocalizedLogPotential_integrable.comp_sub_right (p t)).const_mul (g t),?_⟩
  have h (t : X) : (∫ z : ℂ, ‖g t * G (z - p t)‖) = ‖g t‖ * ∫ z : ℂ, ‖G z‖ := by
    simp only [norm_mul,integral_const_mul]
    rw [integral_sub_right_eq_self (fun z => ‖G z‖)]
  exact (hg.norm.mul_const (∫ z : ℂ, ‖G z‖)).congr (ae_of_all _ fun t => (h t).symm)

theorem costaArticle_log_layer_integrable {p : X → ℂ} (hp : Measurable p) {g : X → ℝ}
    (hg : Integrable g μ) : Integrable (costaArticle_log_layer μ p g) :=
  (layer_prod hp hg).integral_prod_right

theorem costaArticle_log_layer_test {p : X → ℂ} (hp : Measurable p) {g : X → ℝ}
    (hg : Integrable g μ) (hb : ∀ᵐ t ∂μ, ‖p t‖ ≤ 1/16)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ 2 ψ) (ht : tsupport ψ ⊆ ball 0 (1/16 : ℝ)) :
    (∫ z : ℂ, costaArticle_log_layer μ p g z * Δ ψ z) = ∫ t, g t * ψ (p t) ∂μ := by
  have hc : HasCompactSupport ψ := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) (ht.trans ball_subset_closedBall)
  have hd := costaPlane_C2_laplacian_continuous ψ hψ
  obtain ⟨C,hC⟩ := (costaPlane_laplacian_hasCompactSupport ψ hc).exists_bound_of_continuous hd
  let F := fun t z => g t * G (z - p t) * Δ ψ z
  have hi : Integrable (Function.uncurry F) (μ.prod volume) :=
    (layer_prod hp hg).mul_bdd (hd.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun w => hC w.2)
  refine Eq.trans ?_ ((integral_integral_swap hi).symm.trans ?_)
  · apply integral_congr_ae
    exact ae_of_all _ fun z => (integral_mul_const (Δ ψ z) (fun t => g t * G (z - p t))).symm
  · apply integral_congr_ae
    filter_upwards [hb] with t ht'
    simp only [F,mul_assoc,integral_const_mul,shifted_log_test ψ hψ ht (p t) ht']

def costaArticle_robin_potential (b : ℝ) (F : ℂ → ℝ) (g : ℝ → ℝ) (z : ℂ) : ℝ :=
  costaArticle_log_layer (volume.restrict (closedBall (0 : ℂ) b)) id F z +
    costaArticle_log_layer (volume.restrict (closedBall (0 : ℝ) b)) Complex.ofReal g z

lemma lap_outside (ψ : ℂ → ℝ) {z : ℂ} (hz : z ∉ tsupport ψ) : Δ ψ z = 0 := by
  have h : ψ =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  rw [(laplacian_congr_nhds h).eq_of_nhds]
  simp

theorem costaArticle_robin_harmonic_remainder {r a b : ℝ} (hbr : b ≤ r) (hba : b ≤ a)
    (hb : b ≤ 1/16) (u F : ℂ → ℝ) (g : ℝ → ℝ)
    (hu : IntegrableOn u (closedBall 0 r)) (hf : IntegrableOn F (closedBall 0 r))
    (hg : IntegrableOn g (closedBall 0 b))
    (he : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 a →
      (∫ z in closedBall (0 : ℂ) r, Δ ψ z * u z - F z * ψ z) =
        ∫ t in closedBall (0 : ℝ) a, g t * ψ t) :
    let v := u - costaArticle_robin_potential b F g
    IntegrableOn v (closedBall 0 b) ∧
    ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 b →
      (∫ z in closedBall (0 : ℂ) b, v z * Δ ψ z) = 0 := by
  intro v
  have hf' := hf.mono_set (closedBall_subset_closedBall hbr)
  let A := costaArticle_log_layer (volume.restrict (closedBall (0 : ℂ) b)) id F
  let B := costaArticle_log_layer (volume.restrict (closedBall (0 : ℝ) b)) Complex.ofReal g
  have hA : Integrable A := costaArticle_log_layer_integrable measurable_id hf'
  have hB : Integrable B := costaArticle_log_layer_integrable Complex.measurable_ofReal hg
  refine ⟨(hu.mono_set (closedBall_subset_closedBall hbr)).sub (hA.add hB).integrableOn,?_⟩
  intro ψ hψ ht
  have h2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  have ht' := ht.trans (ball_subset_ball hb)
  have hvol : (∫ z : ℂ, A z * Δ ψ z) = ∫ z in closedBall (0 : ℂ) b, F z * ψ z := by
    apply costaArticle_log_layer_test measurable_id hf' _ ψ h2 ht'
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hz
    simpa [mem_closedBall] using closedBall_subset_closedBall hb hz
  have hline : (∫ z : ℂ, B z * Δ ψ z) = ∫ t in closedBall (0 : ℝ) b, g t * ψ t := by
    apply costaArticle_log_layer_test Complex.measurable_ofReal hg _ ψ h2 ht'
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with t ht
    simpa [mem_closedBall] using closedBall_subset_closedBall hb ht
  have h := he ψ hψ (ht.trans (ball_subset_ball hba))
  have hv (d : ℝ) (hd : b ≤ d) : (∫ z in closedBall (0 : ℂ) d, F z * ψ z) =
      ∫ z : ℂ, F z * ψ z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
      (fun h => hz (ball_subset_closedBall (ball_subset_ball hd (ht h)))))
  have hl (d : ℝ) (hd : b ≤ d) : (∫ t in closedBall (0 : ℝ) d, g t * ψ t) =
      ∫ t : ℝ, g t * ψ t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t h
    have hn : (t : ℂ) ∉ tsupport ψ := fun h' => h (by
      simpa [mem_closedBall] using ball_subset_closedBall (ball_subset_ball hd (ht h')))
    rw [image_eq_zero_of_notMem_tsupport hn,mul_zero]
  have hd := costaPlane_C2_laplacian_continuous ψ h2
  have hi := hu.mul_continuousOn hd.continuousOn (isCompact_closedBall _ _)
  have hu' : IntegrableOn (fun z => Δ ψ z * u z) (closedBall 0 r) := by simpa [mul_comm] using hi
  rw [integral_sub hu' (hf.mul_continuousOn hψ.continuous.continuousOn
    (isCompact_closedBall _ _)),hv r hbr,hl a hba] at h
  rw [hv b le_rfl] at hvol
  rw [hl b le_rfl] at hline
  have heq (f : ℂ → ℝ) (d : ℝ) (hd : b ≤ d) :
      (∫ z in closedBall (0 : ℂ) d, f z * Δ ψ z) = ∫ z : ℂ, f z * Δ ψ z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact mul_eq_zero_of_right _ (lap_outside ψ
      (fun h => hz (ball_subset_closedBall (ball_subset_ball hd (ht h)))))
  simp_rw [mul_comm (Δ ψ _) (u _)] at h
  rw [heq u r hbr] at h
  have hc := isCompact_closedBall (0 : ℂ) b
  have iA := hA.integrableOn.mul_continuousOn hd.continuousOn hc
  have iB := hB.integrableOn.mul_continuousOn hd.continuousOn hc
  change (∫ z in closedBall (0 : ℂ) b, (u z - (A z + B z)) * Δ ψ z) = 0
  simp_rw [sub_mul,add_mul]
  have iAB : IntegrableOn (fun z => A z * Δ ψ z + B z * Δ ψ z) (closedBall 0 b) := iA.add iB
  rw [integral_sub (hi.mono_set (closedBall_subset_closedBall hbr)) iAB,
    integral_add iA iB,heq u b le_rfl,heq A b le_rfl,heq B b le_rfl]
  linarith

open scoped NNReal


end SteklovLean.Costa
