module

public import SteklovLean.Costa.ArticleRobinRegularity
public import SteklovLean.Costa.CHMWeakHarmonic
public import SteklovLean.HarmonicInteriorGradientEstimate

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Metric Filter InnerProductSpace Laplacian
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 900000

theorem chmPunctured_memLp {b M : ℝ} {F : ℂ → ℝ}
    (hf : ∀ z ∈ closedBall (0:ℂ) b \ {0}, ContinuousAt F z ∧ |F z| ≤ M) :
    MemLp F 2 (volume.restrict (closedBall (0:ℂ) b)) := by
  let S := closedBall (0:ℂ) b \ {0}
  have he : closedBall (0:ℂ) b =ᵐ[volume] S := by
    filter_upwards [show ∀ᵐ z : ℂ ∂volume, z ≠ 0 by simp [ae_iff]] with z hz
    simp [S,hz]
  rw [Measure.restrict_congr_set he]
  have hs : MeasurableSet S := isClosed_closedBall.measurableSet.diff (measurableSet_singleton _)
  let : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono sdiff_subset) (isCompact_closedBall _ _).measure_lt_top⟩
  have hc : ContinuousOn F S := fun z hz => (hf z hz).1.continuousWithinAt
  apply MemLp.of_bound (hc.aestronglyMeasurable hs) M
  filter_upwards [ae_restrict_mem hs] with z hz using (hf z hz).2

theorem chmPunctured_holder {b M : ℝ} (hb : 0 < b) (hs : b ≤ 1/16) {F u : ℂ → ℝ}
    (hf : MemLp F 2 (volume.restrict (closedBall 0 b)))
    (hu : ∀ z ∈ ball (0:ℂ) b \ {0}, ContDiffAt ℝ 2 u z ∧ Δ u z = F z ∧ |u z| ≤ M) :
    ∃ v : ℂ → ℝ, CostaArticleHolderOn (1/4) (closedBall 0 (b/2)) v ∧
      v =ᶠ[𝓝[≠] 0] u := by
  obtain ⟨⟨C,hC⟩,hh⟩ := chmLocalPoisson_remainder hs hf
    (u := u) (fun z hz => ⟨(hu z hz).1,(hu z hz).2.1⟩)
  let V := costaArticle_volume_layer b F
  have hv : CostaArticleHolderOn (1/4) (closedBall (0:ℂ) b) V := by
    apply CostaArticleHolderOn.of_bound (M := C.toNNReal)
    intro x hx y hy
    simpa using (hC x y hx hy).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _)
      (Real.rpow_nonneg dist_nonneg _))
  obtain ⟨L,hL⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    (hv.continuousOn (by norm_num))
  obtain ⟨H,hH,he⟩ := HarmonicInteriorGradientEstimate.exists_harmonic_extension_full
    hb (show 0 < |M| + |L| + 1 by positivity) hh (by
      intro z hz
      exact (abs_sub _ _).trans ((add_le_add ((hu z hz).2.2.trans (le_abs_self _))
        ((hL z (ball_subset_closedBall hz.1)).trans (le_abs_self _))).trans
        (le_add_of_nonneg_right zero_le_one)))
  have hi : closedBall (0:ℂ) (b/2) ⊆ ball 0 b := closedBall_subset_ball (half_lt_self hb)
  have hd : ContDiffOn ℝ 2 H (closedBall 0 (b/2)) :=
    fun z hz => (hH z (hi hz)).1.contDiffWithinAt
  obtain ⟨K,hK⟩ := hd.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  refine ⟨fun z => H z + V z,(CostaArticleHolderOn.of_lip hK (show (1/4:ℝ≥0) < 1 by norm_num).le
    (isCompact_closedBall _ _)).add (hv.mono (hi.trans ball_subset_closedBall)),?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hb)]
    with z hn hz
  rw [he ⟨hz,hn⟩,Pi.sub_apply]; exact sub_add_cancel _ _

theorem chmPunctured_C2 {b M : ℝ} (hb : 0 < b) (hs : b ≤ 1/16) {F u : ℂ → ℝ}
    (hf : CostaArticleHolderOn (1/4) (closedBall 0 b) F)
    (hu : ∀ z ∈ ball (0:ℂ) b \ {0}, ContDiffAt ℝ 2 u z ∧ Δ u z = F z ∧ |u z| ≤ M) :
    ∃ v : ℂ → ℝ, ContDiffAt ℝ 2 v 0 ∧ v =ᶠ[𝓝[≠] 0] u := by
  obtain ⟨P,hP,_,he⟩ := costaArticle_disk_poisson hb hs (by norm_num : (0:ℝ≥0) < 1/4)
    (by norm_num) hf.choose_spec
  have ho : IsOpen (ball (0:ℂ) b \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hh : HarmonicOnNhd (u-P) (ball (0:ℂ) b \ {0}) := by
    intro z hz
    refine ⟨(hu z hz).1.sub hP.contDiffAt,?_⟩
    filter_upwards [ho.mem_nhds hz] with w hw
    rw [(hu w hw).1.laplacian_sub hP.contDiffAt,(hu w hw).2.1,he (ball_subset_closedBall hw.1)]
    simp
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0:ℂ) b).exists_bound_of_continuousOn
    hP.continuous.continuousOn
  obtain ⟨H,hH,heq⟩ := HarmonicInteriorGradientEstimate.exists_harmonic_extension_full
    hb (show 0 < |M| + |L| + 1 by positivity) hh (by
      intro z hz
      exact (abs_sub _ _).trans ((add_le_add ((hu z hz).2.2.trans (le_abs_self _))
        ((hL z (ball_subset_closedBall hz.1)).trans (le_abs_self _))).trans
        (le_add_of_nonneg_right zero_le_one)))
  refine ⟨H+P,(hH 0 (mem_ball_self hb)).1.add hP.contDiffAt,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hb)]
    with z hn hz
  rw [Pi.add_apply,heq ⟨hz,hn⟩,Pi.sub_apply,sub_add_cancel]

/-- A bounded classical solution at an isolated puncture extends to C².
The potential only needs one continuous derivative near the puncture. -/
theorem chmPunctured_removable {u V : ℂ → ℝ} {M : ℝ} (hv : ContDiffAt ℝ 1 V 0)
    (hu : ∀ᶠ z in 𝓝[≠] (0:ℂ), ContDiffAt ℝ 2 u z ∧ Δ u z + V z * u z = 0 ∧ |u z| ≤ M) :
    ∃ v : ℂ → ℝ, ContDiffAt ℝ 2 v 0 ∧ v =ᶠ[𝓝[≠] 0] u := by
  rw [eventually_nhdsWithin_iff] at hu
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.and (hv.eventually (by norm_num)))
  let b := min r (1/16)
  have hb : 0 < b := lt_min hr (by norm_num)
  have hl : b ≤ 1/16 := min_le_right _ _
  have hd : ContDiffOn ℝ 1 (-V) (closedBall 0 b) := fun z hz =>
    (hs (closedBall_subset_closedBall (min_le_left _ _) hz)).2.neg.contDiffWithinAt
  let F := fun z => -V z * u z
  have hp (z : ℂ) (hz : z ∈ closedBall (0:ℂ) b \ {0}) :
      ContDiffAt ℝ 2 u z ∧ Δ u z = F z ∧ |u z| ≤ M := by
    obtain ⟨h1,h2,h3⟩ := (hs (closedBall_subset_closedBall (min_le_left _ _) hz.1)).1 hz.2
    exact ⟨h1,by rw [show F z = -(V z * u z) by simp [F]]; exact eq_neg_of_add_eq_zero_left h2,h3⟩
  obtain ⟨A,hA⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hd.continuousOn
  have hf : MemLp F 2 (volume.restrict (closedBall 0 b)) := by
    apply chmPunctured_memLp (M := |A| * M)
    intro z hz
    have hz' := (hs (closedBall_subset_closedBall (min_le_left _ _) hz.1)).2
    refine ⟨hz'.continuousAt.neg.mul (hp z hz).1.continuousAt,?_⟩
    rw [show F z = -V z * u z from rfl,abs_mul]
    exact mul_le_mul ((hA z hz.1).trans (le_abs_self _)) (hp z hz).2.2
      (abs_nonneg _) (abs_nonneg _)
  obtain ⟨v,hv',he⟩ := chmPunctured_holder hb hl hf (u := u) (M := M)
    (fun z hz => hp z ⟨ball_subset_closedBall hz.1,hz.2⟩)
  obtain ⟨K,hK⟩ := hd.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hh := CostaArticleHolderOn.of_lip hK (show (1/4:ℝ≥0) < 1 by norm_num).le (isCompact_closedBall _ _)
  obtain ⟨s,hsp,hse⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (eventually_nhdsWithin_iff.mp he)
  let a := min s (b/2)
  have ha : 0 < a := lt_min hsp (half_pos hb)
  have ha' : a ≤ b := (min_le_right _ _).trans (half_le_self hb.le)
  apply chmPunctured_C2 (M := M) ha (ha'.trans hl) (((hh.mono (closedBall_subset_closedBall ha')).mul
    (hv'.mono (closedBall_subset_closedBall (min_le_right _ _))) (by norm_num) (isCompact_closedBall _ _)))
  intro z hz
  have hz' := ball_subset_closedBall hz.1
  have he' : v z = u z := hse (closedBall_subset_closedBall (min_le_left _ _) hz') hz.2
  rw [he']
  exact hp z ⟨closedBall_subset_closedBall ha' hz',hz.2⟩

end SteklovLean.Costa
