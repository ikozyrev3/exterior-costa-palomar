module

public import SteklovLean.Costa.SolvedHeightLimit

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Metric Filter Set Topology
open scoped ContDiff
set_option maxHeartbeats 1200000

variable {D : CostaBackground} {u : ℝ → CostaSquareTorus → ℝ} {C r : ℝ}

/-- A compact part of the regular surface away from zero can be covered by
one compact set in the parameter plane. All its points lie over the given
ambient compact, even when the lift crosses a period seam. -/
theorem costaAmbient_compact_lift (ha : costaChallengeIsArticleBackground D)
    {K : Set Space} (hk : IsCompact K) (hn : (0 : Space) ∉ K) :
    ∃ L : Set ℂ, IsCompact L ∧ L ⊆ costaLimitDomain ∧
      costaSquareProjection '' L = {p | p ∈ costaRegular ∧ D.position p ∈ K} ∧
      {p | p ∈ costaRegular ∧ D.position p ∈ interior K} ⊆ costaSquareProjection '' interior L := by
  let : T2Space CostaSquareTorus := inferInstanceAs (T2Space CostaParameterTorus)
  let T := {p | p ∈ costaRegular ∧ D.position p ∈ K}
  have ht : IsCompact T := by
    have he : T = (fun p : costaRegularTorusOpen => p.val) '' (costaEuclideanTorusMap ⁻¹' K) := by
      ext p
      change (p ∈ costaRegular ∧ D.position p ∈ K) ↔ _
      rw [ha.1,costaChallenge_regular]
      constructor
      · exact fun h => ⟨⟨p,h.1⟩,h.2,rfl⟩
      · rintro ⟨q,hq,rfl⟩
        exact ⟨q.property,hq⟩
    rw [he]
    exact (isCompact_costaEuclideanTorusMap_preimage hk).image continuous_subtype_val
  obtain ⟨R,hR⟩ := (isCompact_univ (X := CostaParameterTorus)).isBounded.subset_ball
    (costaTorusProjection 0)
  let L := closedBall (0:ℂ) R ∩ costaSquareProjection ⁻¹' T
  have hπ : Continuous costaSquareProjection := isCoveringMap_costaTorusProjection.continuous
  refine ⟨L,(isCompact_closedBall _ _).inter_right (ht.isClosed.preimage hπ),?_,?_,?_⟩
  · intro z hz
    refine ⟨hz.2.1,fun h => hn ?_⟩
    rw [← D.position_zero,← h]
    exact hz.2.2
  · apply Subset.antisymm (image_subset_iff.mpr inter_subset_right)
    intro p hp
    obtain ⟨z,hz,hr⟩ := costaTorusProjection_exists_lift_in_ball p 0 (hR (mem_univ p))
    have he : costaSquareProjection z = p := hz
    exact ⟨z,⟨mem_closedBall.mpr hr.le,show costaSquareProjection z ∈ T by rw [he]; exact hp⟩,he⟩
  · rintro p ⟨hp,hk'⟩
    obtain ⟨z,hz,hr⟩ := costaTorusProjection_exists_lift_in_ball p 0 (hR (mem_univ p))
    have he : costaSquareProjection z = p := hz
    have ho : IsOpen (costaSquareProjection ⁻¹' costaRegular) := by
      rw [costaChallenge_regular]
      exact isOpen_costaRegularTorusDomain.preimage hπ
    have hreg : costaSquareProjection ⁻¹' costaRegular ∈ 𝓝 z :=
      ho.mem_nhds (show costaSquareProjection z ∈ costaRegular by rwa [he])
    have hcont := (D.position_smooth.continuousOn z (mem_of_mem_nhds hreg)).continuousAt hreg
    refine ⟨z,mem_interior_iff_mem_nhds.mpr (inter_mem (mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr hr)) ball_subset_closedBall) ?_),he⟩
    exact inter_mem hreg (hcont (show K ∈ 𝓝 (D.position (costaSquareProjection z)) by
      rw [he]; exact mem_interior_iff_mem_nhds.mp hk'))

/-- The same small displacement bound holds on the whole moving exterior,
including the noncompact ends and the shrinking boundary. -/
theorem costaAmbient_displacement (ha : costaChallengeIsArticleBackground D)
    (hC : 0 ≤ C) (hr : 0 < r)
    (hb : ∀ s ∈ Ioo 0 r, ∀ p ∈ costaRegular, s ≤ ‖D.position p‖ →
      |u s p| ≤ C*s*min ‖D.position p‖ 1) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ p ∈ costaRegular, s ≤ ‖D.position p‖ →
      dist (D.deform (u s) p) (D.position p) < δ := by
  obtain ⟨B,hB,ht⟩ := costaArticleCutoffFlowAmbientMap_time_distance_bound
    D.radius D.outerRadius D.radius_pos D.radius_gap D.normalExtension D.normalExtension_smooth
  have hf : ∀ x s t, dist (D.flow s x) (D.flow t x) ≤ B * |s-t| := by
    rw [ha.2.2.2.2.2.2.1]
    exact ht
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hlim : Tendsto (fun s : ℝ => B*(2*(C*s))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((hid.const_mul C).const_mul 2).const_mul B
  filter_upwards [Ioo_mem_nhdsGT hr,hlim.eventually (gt_mem_nhds hδ)] with s hs hsmall
  intro p hp hsp
  have hn := norm_pos_iff.mp (hs.1.trans_le hsp)
  have hθ := D.theta_bound p hp
  have hu := (hb s hs p hp hsp).trans (mul_le_of_le_one_right
    (mul_nonneg hC hs.1.le) (min_le_right _ _))
  have htime : |u s p / D.theta p| ≤ 2*(C*s) := by
    rw [abs_div,abs_of_pos (by linarith : 0 < D.theta p),div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hθ (mul_nonneg hC hs.1.le)]
  have hd := hf (D.position p) (u s p / D.theta p) 0
  rw [D.flow_zero _ hn,sub_zero] at hd
  exact (hd.trans (mul_le_mul_of_nonneg_left htime (by linarith))).trans_lt hsmall

/-- A compact shell and an open neighborhood with a common positive margin.
The lower bound also places the full lifted shell in the moving exterior. -/
theorem costaAmbient_shell {K : Set Space} (hk : IsCompact K) (hn : (0 : Space) ∉ K) :
    ∃ (U S : Set Space) (a : ℝ), IsOpen U ∧ K ⊆ U ∧ IsCompact S ∧ 0 < a ∧
      (∀ x ∈ S, a ≤ ‖x‖) ∧ ∀ x ∈ U, ∀ y, dist x y < a → y ∈ interior S := by
  obtain ⟨b,hb,hlo⟩ := hk.exists_forall_le' continuous_norm.continuousOn
    (fun x hx => norm_pos_iff.mpr (show x ≠ 0 by rintro rfl; contradiction))
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  let a := b/4
  have ha : 0 < a := by unfold a; positivity
  let U := {x : Space | 2*a < ‖x‖ ∧ ‖x‖ < R+a}
  let S := closedBall (0:Space) (R+2*a) ∩ {x | a ≤ ‖x‖}
  refine ⟨U,S,a,(isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const),?_,
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm),
    ha,fun _ h => h.2,?_⟩
  · intro x hx
    exact ⟨by unfold a; linarith [hlo x hx],lt_add_of_le_of_pos (hR x hx) ha⟩
  · rintro x ⟨h₁,h₂⟩ y hy
    have h := abs_lt.mp ((abs_norm_sub_norm_le x y).trans_lt (by rwa [← dist_eq_norm]))
    apply mem_interior_iff_mem_nhds.mpr
    apply inter_mem
    · apply mem_of_superset (isOpen_ball.mem_nhds _) ball_subset_closedBall
      rw [mem_ball,dist_zero_right]
      linarith
    · exact continuous_norm.continuousAt (le_mem_nhds (by linarith : a < ‖y‖))

/-- The pieces of the limiting and scaled surfaces meeting an ambient
compact away from zero are parametrized on a common fixed open domain.
The compact closure used for the estimates lies strictly outside the hole.
The preimage inclusions exclude extra sheets from outside this domain
modulo the period lattice. -/
def CostaAmbientSmoothLimit (D : CostaBackground) (u : ℝ → CostaSquareTorus → ℝ) : Prop :=
  ∀ K : Set Space, IsCompact K → (0 : Space) ∉ K →
    ∃ (U : Set Space) (L : Set ℂ), IsOpen U ∧ K ⊆ U ∧ IsCompact L ∧ L ⊆ costaLimitDomain ∧
      {p | p ∈ costaRegular ∧ D.position p ∈ U} ⊆ costaSquareProjection '' interior L ∧
      (D.position '' costaRegular) ∩ U = ((D.position ∘ costaSquareProjection) '' interior L) ∩ U ∧
      (∀ᶠ s in 𝓝[>] (0:ℝ),
        (∀ z ∈ L, s < ‖D.position (costaSquareProjection z)‖) ∧
        let E := {p | p ∈ costaRegular ∧ s ≤ ‖D.position p‖}
        {p | p ∈ E ∧ D.deform (u s) p ∈ U} ⊆ costaSquareProjection '' interior L ∧
        (D.deform (u s) '' E) ∩ U =
          ((D.deform (u s) ∘ costaSquareProjection) '' interior L) ∩ U) ∧
      ∀ n : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ s in 𝓝[>] (0:ℝ),
        (∀ z ∈ L, ContDiffAt ℝ ∞ (D.deform (u s) ∘ costaSquareProjection) z) ∧
        ∀ z ∈ L, ‖iteratedFDeriv ℝ n (D.deform (u s) ∘ costaSquareProjection) z -
          iteratedFDeriv ℝ n (D.position ∘ costaSquareProjection) z‖ < δ

theorem costaAmbient_image_eq {f : CostaSquareTorus → Space} {U : Set Space}
    {E : Set CostaSquareTorus} {L : Set ℂ}
    (hs : {p | p ∈ E ∧ f p ∈ U} ⊆ costaSquareProjection '' L)
    (hl : ∀ z ∈ L, costaSquareProjection z ∈ E) :
    (f '' E) ∩ U = ((f ∘ costaSquareProjection) '' L) ∩ U := by
  ext y
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,hy⟩
    obtain ⟨z,hz,rfl⟩ := hs ⟨hp,hy⟩
    exact ⟨⟨z,hz,rfl⟩,hy⟩
  · rintro ⟨⟨z,hz,rfl⟩,hy⟩
    exact ⟨⟨_,hl z hz,rfl⟩,hy⟩

theorem costaAmbient_smoothLimit (ha : costaChallengeIsArticleBackground D)
    (hu : D.SmoothLimit u) (hC : 0 ≤ C) (hr : 0 < r)
    (hb : ∀ s ∈ Ioo 0 r, ∀ p ∈ costaRegular, s ≤ ‖D.position p‖ →
      |u s p| ≤ C*s*min ‖D.position p‖ 1) :
    CostaAmbientSmoothLimit D u := by
  intro K hk hn
  obtain ⟨U,S,a,ho,hku,hs,hpos,hlo,hm⟩ := costaAmbient_shell hk hn
  have hzero : (0:Space) ∉ S := by
    intro h
    exact (not_le_of_gt hpos) (by simpa using hlo 0 h)
  obtain ⟨L,hL,hreg,he,hi⟩ := costaAmbient_compact_lift ha hs hzero
  have hbase : {p | p ∈ costaRegular ∧ D.position p ∈ U} ⊆ costaSquareProjection '' interior L := by
    rintro p ⟨hp,hp'⟩
    exact hi ⟨hp,hm _ hp' _ (by rwa [dist_self])⟩
  refine ⟨U,L,ho,hku,hL,hreg,hbase,costaAmbient_image_eq hbase
    (fun _ h => (hreg (interior_subset h)).1),?_,hu L hL hreg⟩
  filter_upwards [Ioo_mem_nhdsGT hpos,costaAmbient_displacement ha hC hr hb a hpos] with s hs' hd
  have hrad (z) (hz : z ∈ L) : s < ‖D.position (costaSquareProjection z)‖ := by
    have h := he.le (show costaSquareProjection z ∈ costaSquareProjection '' L from ⟨z,hz,rfl⟩)
    exact hs'.2.trans_le (hlo _ h.2)
  let E := {p | p ∈ costaRegular ∧ s ≤ ‖D.position p‖}
  have hpre : {p | p ∈ E ∧ D.deform (u s) p ∈ U} ⊆ costaSquareProjection '' interior L := by
    rintro p ⟨⟨hp,hp'⟩,hy⟩
    exact hi ⟨hp,hm _ hy _ (hd p hp hp')⟩
  exact ⟨hrad,hpre,costaAmbient_image_eq hpre (fun z hz =>
    ⟨(hreg (interior_subset hz)).1,(hrad z (interior_subset hz)).le⟩)⟩


end SteklovLean.Costa
