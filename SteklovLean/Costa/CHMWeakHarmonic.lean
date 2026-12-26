module

public import SteklovLean.Costa.ArticlePlaneWeakTests
public import SteklovLean.Costa.ArticleRobinVolume
public import SteklovLean.Costa.PlaneCompactLocalization

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Metric Filter InnerProductSpace Laplacian
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 800000

theorem chmLocalWeyl {U : Set ℂ} (hU : IsOpen U) {u : ℂ → ℝ} (hc : ContinuousOn u U)
    (he : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∫ z : ℂ, u z * Δ ψ z) = 0) : HarmonicOnNhd u U := by
  intro x hx
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  let S := closedBall x r
  have hk : IsCompact S := isCompact_closedBall _ _
  let f : C(S,ℝ) := ⟨_,continuousOn_iff_continuous_domRestrict.mp (hc.mono hs)⟩
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn (hc.mono hs)
  have h0 := (norm_nonneg _).trans (hM _ (mem_closedBall_self hr.le))
  obtain ⟨g,hg,hfg⟩ := f.exists_restrict_eq_forall_mem_of_closed
    (t := Icc (-M) M) (fun p => abs_le.mp (hM p p.property))
    ⟨0,neg_nonpos.mpr h0,h0⟩ hk.isClosed
  have hgu : EqOn g u S := fun z hz => DFunLike.congr_fun hfg ⟨z,hz⟩
  have hw (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (ht : tsupport ψ ⊆ S) :
      (∫ z : ℂ, Δ ψ z * g z) = 0 := by
    rw [← he ψ hψ (hk.of_isClosed_subset (isClosed_tsupport _) ht) (ht.trans hs)]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ tsupport ψ
    · rw [hgu (ht hz),mul_comm]
    have h : ψ =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with t h
      exact image_eq_zero_of_notMem_tsupport h
    rw [(laplacian_congr_nhds h).eq_of_nhds]
    simp
  have hd : ContDiffAt ℝ ∞ g x := costaArticle_plane_weyl g g.continuous M
    (fun z => abs_le.mpr (hg z)) S (fun _ ψ hψ _ ht => hw ψ hψ ht) x
    (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds x hr))
  have h2 : ContDiffAt ℝ 2 u x := (hd.of_le (by simp)).congr_of_eventuallyEq
    (hgu.symm.eventuallyEq_of_mem (closedBall_mem_nhds x hr))
  obtain ⟨δ,hδ,v,hv,hvu⟩ := costa_contDiff_two_localize_compact {x} (isCompact_singleton)
    u (by simpa)
  let B := ball x (min r δ)
  have hB : B ⊆ S := (ball_subset_ball (min_le_left _ _)).trans ball_subset_closedBall
  have hv' : EqOn v u B := by
    intro z hz
    apply hvu
    rw [cthickening_singleton _ hδ.le]
    exact ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hz)
  have hΔ := costaPlane_C2_laplacian_continuous v hv
  have hae : ∀ᵐ z : ℂ ∂volume, z ∈ B → Δ v z = 0 := by
    apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hΔ.locallyIntegrable.locallyIntegrableOn _)
    intro ψ hψ hcp ht
    simp only [smul_eq_mul]
    simp_rw [mul_comm (ψ _)]
    rw [← costaPlane_C2_green_identity v ψ hv (hψ.of_le (by simp)) hcp,
      ← he ψ hψ hcp (ht.trans (hB.trans hs))]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ tsupport ψ
    · rw [hv' (ht hz)]
    have h : ψ =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with t h
      exact image_eq_zero_of_notMem_tsupport h
    rw [(laplacian_congr_nhds h).eq_of_nhds]
    simp
  have hb : B ∈ 𝓝 x := ball_mem_nhds _ (lt_min hr hδ)
  refine ⟨h2,(laplacian_congr_nhds (hv'.symm.eventuallyEq_of_mem hb)).trans ?_⟩
  exact (Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' isOpen_ball.measurableSet).mpr hae)
    isOpen_ball hΔ.continuousOn (continuous_const (y := (0:ℝ))).continuousOn).eventuallyEq_of_mem hb

theorem chmLocalPoisson_remainder {b : ℝ} (hb : b ≤ 1/16) {F u : ℂ → ℝ}
    (hf : MemLp F 2 (volume.restrict (closedBall 0 b)))
    (hu : ∀ z ∈ ball (0:ℂ) b \ {0}, ContDiffAt ℝ 2 u z ∧ Δ u z = F z) :
    (∃ C : ℝ, ∀ x y : ℂ, x ∈ closedBall (0:ℂ) b → y ∈ closedBall (0:ℂ) b →
      |costaArticle_volume_layer b F x - costaArticle_volume_layer b F y| ≤ C * dist x y ^ (1/4:ℝ)) ∧
    HarmonicOnNhd (u - costaArticle_volume_layer b F) (ball 0 b \ {0}) := by
  let S := closedBall (0:ℂ) b
  let U := ball (0:ℂ) b \ {0}
  let V := costaArticle_volume_layer b F
  have hs : U ⊆ S := fun _ h => ball_subset_closedBall h.1
  have ho : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  obtain ⟨C,hC⟩ := costaArticle_robin_potential_holder hb
    (by norm_num : (0:ℝ) < 1/4) (by norm_num) hf (show MemLp (fun _ : ℝ => (0:ℝ)) 2 (volume.restrict (closedBall 0 b)) from MemLp.zero)
  have h (x y : ℂ) (hx : x ∈ S) (hy : y ∈ S) :
      |V x - V y| ≤ C * dist x y ^ (1/4:ℝ) := by
    have hn (t : ℂ) (ht : t ∈ S) : ‖t‖ ≤ 1/16 := by
      simpa [mem_closedBall] using closedBall_subset_closedBall hb ht
    simpa [V,costaArticle_volume_layer,costaArticle_robin_potential,costaArticle_log_layer]
      using hC x y (hn x hx) (hn y hy)
  have hv : ContinuousOn V S := by
    intro z hz
    apply tendsto_iff_dist_tendsto_zero.mpr
    have ht : Tendsto (fun w : ℂ => C * dist w z ^ (1/4 : ℝ)) (𝓝[S] z) (𝓝 0) := by
      simpa [Real.zero_rpow] using (show Continuous (fun w : ℂ =>
        C * dist w z ^ (1/4 : ℝ)) by fun_prop (disch := norm_num)).continuousWithinAt
        (x := z) (s := S) |>.tendsto
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
    filter_upwards [self_mem_nhdsWithin] with w hw
    simpa [Real.dist_eq] using h w z hw hz
  have hc : ContinuousOn u U := fun z hz => (hu z hz).1.continuousAt.continuousWithinAt
  refine ⟨⟨C,h⟩,chmLocalWeyl ho (hc.sub (hv.mono hs)) ?_⟩
  intro ψ hψ hcp ht
  have h2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  let : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  have hi : IntegrableOn F S := hf.integrable (by norm_num)
  have htest : (∫ z : ℂ, V z * Δ ψ z) = ∫ z in S, F z * ψ z := by
    apply costaArticle_log_layer_test measurable_id hi _ ψ h2
      (fun z hz => ball_subset_ball hb (ht hz).1)
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hz
    simpa [mem_closedBall] using closedBall_subset_closedBall hb hz
  obtain ⟨δ,hδ,v,hv',he⟩ := costa_contDiff_two_localize_compact _ hcp u
    (fun z hz => (hu z (ht hz)).1)
  have heq (z : ℂ) (hz : z ∈ tsupport ψ) : v =ᶠ[𝓝 z] u := by
    apply he.eventuallyEq_of_mem
    exact mem_of_superset (ball_mem_nhds z hδ)
      (fun t ht => ball_subset_closedBall ht |> closedBall_subset_cthickening_singleton _ _ |>
        cthickening_subset_of_subset _ (singleton_subset_iff.mpr hz))
  have hzero (z : ℂ) (hz : z ∉ tsupport ψ) : Δ ψ z = 0 := by
    have h' : ψ =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with t h'
      exact image_eq_zero_of_notMem_tsupport h'
    rw [(laplacian_congr_nhds h').eq_of_nhds]
    simp
  have hl : (fun z => (u - V) z * Δ ψ z) = fun z => v z * Δ ψ z - V z * Δ ψ z := by
    funext z
    by_cases hz : z ∈ tsupport ψ
    · rw [Pi.sub_apply,sub_mul,(heq z hz).eq_of_nhds]
    simp [hzero z hz]
  have hd := costaPlane_C2_laplacian_continuous ψ h2
  have hi' : Integrable (fun z => V z * Δ ψ z) := by
    have hvs : IntegrableOn (fun z => V z * Δ ψ z) S :=
      (hv.mul hd.continuousOn).integrableOn_compact (isCompact_closedBall _ _)
    have hi'' := hvs.integrable_indicator isClosed_closedBall.measurableSet
    convert hi'' using 1
    ext z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
    rw [indicator_of_notMem hz,hzero z (fun h => hz (hs (ht h))),mul_zero]
  rw [hl,integral_sub (f := fun z => v z * Δ ψ z) ((hv'.continuous.mul hd).integrable_of_hasCompactSupport
    ((costaPlane_laplacian_hasCompactSupport ψ hcp).mul_left)) hi',htest,
    costaPlane_C2_green_identity v ψ hv' h2 hcp,sub_eq_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (f := fun z => Δ v z * ψ z)]
  · apply setIntegral_congr_fun isClosed_closedBall.measurableSet
    intro z _
    by_cases hz : z ∈ tsupport ψ
    · dsimp only
      rw [(laplacian_congr_nhds (heq z hz)).eq_of_nhds,(hu z (ht hz)).2]
    simp [image_eq_zero_of_notMem_tsupport hz]
  · intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hs (ht h))),mul_zero]

end SteklovLean.Costa
