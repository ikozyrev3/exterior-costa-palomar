module

public import SteklovLean.Costa.ArticleWeightLipschitz
public import SteklovLean.Costa.FlowEndTaylor
public import SteklovLean.Costa.PhysicalDomainBoundaryHalfCharts

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Metric Set
open scoped NNReal Topology

variable (H : HoffmanMeeks1985CostaEmbeddedness)

theorem costaWeight_center_bound (ε : ℝ) (hε : 0 < ε) (p x : CostaPhysicalHoleCarrier ε)
    (hx : x ∈ ball p (costaPhysicalHoleWeight H ε p / (8 * Real.pi))) :
    costaPhysicalHoleWeight H ε x ≤
      (1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap H) : ℝ)) *
        costaPhysicalHoleWeight H ε p := by
  let W := costaPhysicalHoleWeight H ε
  have hd : dist x p ≤ W p := (mem_ball.mp hx).le.trans
    (div_le_self (costaPhysicalHoleWeight_pos H ε hε p).le (by linarith [Real.pi_gt_three]))
  have hl := (costaPhysicalHoleWeight_lipschitzWith H ε).dist_le_mul x p
  rw [Real.dist_eq] at hl
  rw [add_mul,one_mul,add_comm,← sub_le_iff_le_add]
  exact (le_abs_self _).trans (hl.trans (mul_le_mul_of_nonneg_left hd (by positivity)))

lemma patch_aux (A W : ℂ → ℝ) (o : ℂ) (L : ℝ) (hL : 0 ≤ L)
    (ha : 0 < A o) (hw : 0 < W o) (h₁ : Continuous A) (h₂ : Continuous W) :
    ∃ c > 0, ∃ r > 0, r ≤ 1/4 ∧ ∀ z ∈ ball o r,
      c ≤ A z ∧ c ≤ W z ∧ ∀ p : ℝ, W z ≤ (1+L)*p → c ≤ p := by
  let c := min (A o / 2) (W o / 2 / (1+L))
  have hc : 0 < c := by unfold c; positivity
  have ht : ∀ᶠ z in 𝓝 o, A o / 2 < A z ∧ W o / 2 < W z :=
    (h₁.continuousAt.eventually (lt_mem_nhds (half_lt_self ha))).and
      (h₂.continuousAt.eventually (lt_mem_nhds (half_lt_self hw)))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨c,hc,min r (1/4),by positivity,min_le_right _ _,?_⟩
  intro z hz
  obtain ⟨ha',hw'⟩ := hs (ball_subset_ball (min_le_left _ _) hz)
  have hc' : c ≤ W o / 2 / (1+L) := min_le_right _ _
  refine ⟨(min_le_left _ _).trans ha'.le,hc'.trans
    ((div_le_self (by positivity) (by linarith : 1 ≤ 1+L)).trans hw'.le),?_⟩
  intro p hp
  exact hc'.trans ((div_le_iff₀ (by positivity : 0 < 1+L)).mpr
    ((hw'.le.trans hp).trans_eq (mul_comm _ _)))

set_option maxHeartbeats 1200000
theorem costaResidual_patch {o : ℂ}
    (ho : costaTorusProjection o ≠ costaTorusProjection omega) :
    ∃ c > 0, ∃ r > 0, r ≤ 1/4 ∧ ∀ ε : ℝ, ∀ _hε : 0 < ε, ε < c →
      ball o r ⊆ costaPhysicalHoleInteriorLift ε ∧
      (∀ z : costaPhysicalHoleInteriorLift ε, z.val ∈ ball o r →
        c ≤ costaPhysicalHoleWeight H ε (costaPhysicalHoleInteriorReading ε z)) ∧
      ∀ z : costaPhysicalHoleInteriorLift ε, z.val ∈ ball o r →
        ∀ p : CostaPhysicalHoleCarrier ε, costaPhysicalHoleInteriorReading ε z ∈
          ball p (costaPhysicalHoleWeight H ε p / (8 * Real.pi)) →
          c ≤ costaPhysicalHoleWeight H ε p := by
  obtain ⟨c,hc,r,hr,hr',h⟩ := patch_aux
    (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
    (costaArticleSaddleWeight H ∘ costaTorusProjection) o
    (nnHolderNorm 1 (costaArticleSaddleWeightCMap H)) (by positivity)
    (costaInvariantTorusSaddleScale_pos _ ho) (costaArticleSaddleWeight_pos H _ ho)
    (costaInvariantTorusSaddleScale_continuous.comp isCoveringMap_costaTorusProjection.continuous)
    ((costaArticleSaddleWeight_continuous H).comp isCoveringMap_costaTorusProjection.continuous)
  refine ⟨c,hc,r,hr,hr',?_⟩
  intro ε hε hsmall
  refine ⟨fun z hz => costaPhysicalHoleDomain_interior_of_strictScale ε (costaTorusProjection z)
    (hsmall.trans_le (h z hz).1), fun z hz => (h z.val hz).2.1,?_⟩
  intro z hz p hp
  exact (h z.val hz).2.2 (costaPhysicalHoleWeight H ε p)
    (costaWeight_center_bound H ε hε p (costaPhysicalHoleInteriorReading ε z) hp)

lemma costaEnd_not_regular {o : ℂ} (ho : o ∈ ({0,1/2,Complex.I/2} : Set ℂ)) :
    o ∉ costaRegularParameters := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ho
  rcases ho with rfl|rfl|rfl
  · exact fun h => h.1 (zero_mem _)
  · exact fun h => h.2.1 (by rw [sub_self]; exact zero_mem _)
  · exact fun h => h.2.2 (by rw [sub_self]; exact zero_mem _)

lemma costaEnd_ne_saddle {o : ℂ} (ho : o ∈ ({0,1/2,Complex.I/2} : Set ℂ)) :
    costaTorusProjection o ≠ costaTorusProjection omega := by
  intro h
  apply costaEnd_not_regular ho
  apply (mem_costaRegularTorusDomain o).mp
  change costaTorusProjection o ∈ costaRegularTorusDomain
  rw [h]
  exact (mem_costaRegularTorusDomain omega).mpr omega_mem_costaRegularParameters

lemma costaPatch_distance {ε : ℝ} (α : ℝ≥0) (hα : α ≤ 1) {o : ℂ}
    (x y : costaPhysicalHoleInteriorLift ε) (hx : x.val ∈ ball o (1/4))
    (hy : y.val ∈ ball o (1/4)) :
    ‖x.val-y.val‖ ≤ dist (costaPhysicalHoleInteriorReading ε x)
      (costaPhysicalHoleInteriorReading ε y) ^ (α : ℝ) := by
  change ‖x.val-y.val‖ ≤ dist (costaTorusProjection x.val) (costaTorusProjection y.val) ^ (α : ℝ)
  rw [costaTorusProjection_dist_eq_on_quarter_ball o hx hy,← dist_eq_norm]
  apply Real.self_le_rpow_of_le_one dist_nonneg _ (by exact_mod_cast hα)
  have ht := dist_triangle x.val o y.val
  rw [dist_comm o] at ht
  linarith [mem_ball.mp hx,mem_ball.mp hy]

variable {ε : ℝ}

lemma costaPatch_lift {o : ℂ} {r : ℝ} (hi : ball o r ⊆ costaPhysicalHoleInteriorLift ε)
    (x : {p : CostaPhysicalHoleCarrier ε // p.val ∈ costaRegularTorusDomain})
    (hx : x.val.val ∈ ball (costaTorusProjection o) r) :
    ∃ z : costaPhysicalHoleInteriorLift ε, z.val ∈ ball o r ∧
      costaPhysicalHoleInteriorReading ε z = x.val ∧ z.val ∈ costaRegularParameters := by
  obtain ⟨z,hz,hb⟩ := costaTorusProjection_exists_lift_in_ball x.val.val o (mem_ball.mp hx)
  refine ⟨⟨z,hi hb⟩,hb,Subtype.ext hz,(mem_costaRegularTorusDomain z).mp ?_⟩
  change costaTorusProjection z ∈ costaRegularTorusDomain
  rw [hz]
  exact x.property

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000

def CostaPatchEstimate (D : CostaBackground) (α : ℝ≥0) (a : CostaParameterTorus) : Prop :=
  ∃ c > 0, ∃ r > 0, ∃ s > 0, ∃ M ≥ 0, ∀ (ε : ℝ) (hε : 0 < ε), ε < c →
    ∀ u v : CostaPhysicalHoleWeightedSource H ε hε α, ‖u‖ + ‖v‖ ≤ s →
    ∀ p : CostaPhysicalHoleCarrier ε,
    ∀ x y : {q : CostaPhysicalHoleCarrier ε // q.val ∈ costaRegularTorusDomain},
      x.val.val ∈ ball a r → y.val.val ∈ ball a r →
      x.val ∈ ball p (costaPhysicalHoleWeight H ε p / (8 * Real.pi)) →
      y.val ∈ ball p (costaPhysicalHoleWeight H ε p / (8 * Real.pi)) →
      let R := costaRegularCarrierResidual D H ε hε α
      let B := M * (‖u‖ + ‖v‖) * ‖u-v‖
      ‖R u y - R v y‖ ≤ B ∧
      ‖(R u x - R v x) - (R u y - R v y)‖ ≤ B * dist x.val y.val ^ (α : ℝ)

theorem costaPatchEstimate_end (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (α : ℝ≥0) (hα : α ≤ 1) {o : ℂ} (ho : o ∈ ({0,1/2,Complex.I/2} : Set ℂ)) :
    CostaPatchEstimate H D α (costaTorusProjection o) := by
  obtain ⟨c,hc,r,hr,hr',h⟩ := costaResidual_patch H (costaEnd_ne_saddle ho)
  obtain ⟨d,hd,s,hs,M,hM,he⟩ := costaSourceResidual_end H α D ha ho c hc
  refine ⟨c,hc,min r d,lt_min hr hd,s,hs,M,hM,?_⟩
  intro ε hε hsmall u v huv p x y hx hy hpx hpy R B
  obtain ⟨hi,hw,hc'⟩ := h ε hε hsmall
  have hsub := (ball_subset_ball (x := o) (min_le_left r d)).trans hi
  obtain ⟨z,hz,ez,hzr⟩ := costaPatch_lift hsub x hx
  obtain ⟨w,hw',ew,hwr⟩ := costaPatch_lift hsub y hy
  have hz' := ball_subset_ball (min_le_left r d) hz
  have hw'' := ball_subset_ball (min_le_left r d) hw'
  rw [← ez] at hpx
  rw [← ew] at hpy
  have hne (b : ℂ) (hb : b ∈ costaRegularParameters) : b ≠ o :=
    fun h => costaEnd_not_regular ho (h ▸ hb)
  have hdist := costaPatch_distance α hα z w (ball_subset_ball hr' hz') (ball_subset_ball hr' hw'')
  have ht := he ε hε u v huv p (ball o r) (convex_ball _ _) hi (hc' z hz' p hpx) hw z w
    (hne _ hzr) (hne _ hwr) (by simpa [dist_eq_norm] using (lt_min_iff.mp (mem_ball.mp hz)).2)
    (by simpa [dist_eq_norm] using (lt_min_iff.mp (mem_ball.mp hw')).2) hz' hw'' hpx hpy hdist
  have lift (b : costaPhysicalHoleInteriorLift ε)
      (q : {t : CostaPhysicalHoleCarrier ε // t.val ∈ costaRegularTorusDomain})
      (e : costaPhysicalHoleInteriorReading ε b = q.val) (a : CostaPhysicalHoleWeightedSource H ε hε α) :
      R a q = costaSourceResidual H ε hε α D a b := by
    unfold R costaSourceResidual
    rw [costaRegularCarrierResidual_cover D H ε hε α a q b.val (congrArg Subtype.val e),
      ← e,costaCarrierTimeJet_lift]
  rw [lift w y ew u,lift w y ew v,lift z x ez u,lift z x ez v,← ez,← ew]
  exact ht

theorem costaPatchEstimate_regular (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (α : ℝ≥0) (hα : α ≤ 1) {o : ℂ} (hreg : o ∈ costaRegularParameters)
    (ho : costaTorusProjection o ≠ costaTorusProjection omega) :
    CostaPatchEstimate H D α (costaTorusProjection o) := by
  obtain ⟨c,hc,r,hr,hr',h⟩ := costaResidual_patch H ho
  have hn : costaEuclideanCover o ≠ 0 := by
    intro he
    have h₁ := (costaEuclideanTorusMap_lift hreg).trans
      (he.trans costaSaddleParameter_position.symm)
    exact ho (congrArg Subtype.val (H h₁))
  obtain ⟨d,hd,hsub'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.Eventually.and (isOpen_costaRegularParameters.mem_nhds hreg)
      ((contDiffAt_costaEuclideanCover hreg).continuousAt.eventually_ne hn))
  obtain ⟨s,hs,M,hM,he⟩ := costaSourceResidual_compact H α D ha
    (closedBall o d) (isCompact_closedBall _ _) (fun _ hz => (hsub' hz).1)
    (fun _ hz => (hsub' hz).2) c hc
  refine ⟨c,hc,min r d,lt_min hr hd,s,hs,M,hM,?_⟩
  intro ε hε hsmall u v huv p x y hx hy hpx hpy R B
  obtain ⟨hi,hw,hc'⟩ := h ε hε hsmall
  have hsub := (ball_subset_ball (x := o) (min_le_left r d)).trans hi
  obtain ⟨z,hz,ez,hzr⟩ := costaPatch_lift hsub x hx
  obtain ⟨w,hw',ew,hwr⟩ := costaPatch_lift hsub y hy
  have hz' := ball_subset_ball (min_le_left r d) hz
  have hw'' := ball_subset_ball (min_le_left r d) hw'
  rw [← ez] at hpx
  rw [← ew] at hpy
  have hdist := costaPatch_distance α hα z w (ball_subset_ball hr' hz') (ball_subset_ball hr' hw'')
  have ht := he ε hε u v huv p (ball o r) (convex_ball _ _) hi (hc' z hz' p hpx) hw z w
    (ball_subset_closedBall (ball_subset_ball (min_le_right r d) hz))
    (ball_subset_closedBall (ball_subset_ball (min_le_right r d) hw')) hz' hw'' hpx hpy hdist
  have lift (b : costaPhysicalHoleInteriorLift ε)
      (q : {t : CostaPhysicalHoleCarrier ε // t.val ∈ costaRegularTorusDomain})
      (e : costaPhysicalHoleInteriorReading ε b = q.val) (a : CostaPhysicalHoleWeightedSource H ε hε α) :
      R a q = costaSourceResidual H ε hε α D a b := by
    unfold R costaSourceResidual
    rw [costaRegularCarrierResidual_cover D H ε hε α a q b.val (congrArg Subtype.val e),
      ← e,costaCarrierTimeJet_lift]
  rw [lift w y ew u,lift w y ew v,lift z x ez u,lift z x ez v,← ez,← ew]
  exact ht

theorem costaPatchEstimate_off_saddle (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (α : ℝ≥0) (hα : α ≤ 1) (q : CostaParameterTorus) (hq : q ≠ costaTorusProjection omega) :
    CostaPatchEstimate H D α q := by
  by_cases hr : q ∈ costaRegularTorusDomain
  · let o := Quotient.out q
    have he : costaTorusProjection o = q := Quotient.out_eq q
    rw [← he] at hr hq ⊢
    exact costaPatchEstimate_regular H D ha α hα ((mem_costaRegularTorusDomain o).mp hr) hq
  have h : q = 0 ∨ q = costaTorusProjection (1/2) ∨ q = costaTorusProjection (Complex.I/2) := by
    by_contra hn
    push Not at hn
    exact hr hn
  rcases h with rfl|rfl|rfl
  · have he : costaTorusProjection 0 = 0 := rfl
    rw [← he]
    exact costaPatchEstimate_end H D ha α hα (by simp)
  · exact costaPatchEstimate_end H D ha α hα (by simp)
  · exact costaPatchEstimate_end H D ha α hα (by simp)

lemma uniform_patch_constants {ι : Type} [Finite ι] (c s M : ι → ℝ)
    (hc : ∀ i, 0 < c i) (hs : ∀ i, 0 < s i) :
    ∃ t > 0, ∃ L ≥ 0, ∀ i, t ≤ c i ∧ t ≤ s i ∧ M i ≤ L := by
  classical
  let := Fintype.ofFinite ι
  let T := insert 1 (Finset.univ.image fun i => min (c i) (s i))
  have ht : T.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨T.min' ht,?_,∑ i, |M i|,by positivity,?_⟩
  · have h := T.min'_mem ht
    simp only [T,Finset.mem_insert,Finset.mem_image] at h
    rcases h with h|⟨i,_,h⟩
    · rw [h]; norm_num
    rw [← h]
    exact lt_min (hc i) (hs i)
  intro i
  have h := T.min'_le (min (c i) (s i))
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  exact ⟨(le_min_iff.mp h).1,(le_min_iff.mp h).2,(le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))⟩

set_option maxHeartbeats 9000000 in
theorem costaPatchEstimate_compact (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (α : ℝ≥0) (hα : α ≤ 1) (S : Set CostaParameterTorus) (hs : IsCompact S)
    (ho : costaTorusProjection omega ∉ S) :
    ∃ t > 0, ∃ δ > 0, ∃ L ≥ 0, ∀ (ε : ℝ) (hε : 0 < ε), ε < t →
    ∀ u v : CostaPhysicalHoleWeightedSource H ε hε α, ‖u‖ + ‖v‖ ≤ t →
    ∀ p : CostaPhysicalHoleCarrier ε,
    ∀ x y : {q : CostaPhysicalHoleCarrier ε // q.val ∈ costaRegularTorusDomain},
      x.val.val ∈ S → dist x.val y.val < δ →
      x.val ∈ ball p (costaPhysicalHoleWeight H ε p / (8 * Real.pi)) →
      y.val ∈ ball p (costaPhysicalHoleWeight H ε p / (8 * Real.pi)) →
      let R := costaRegularCarrierResidual D H ε hε α
      let B := L * (‖u‖ + ‖v‖) * ‖u-v‖
      ‖R u y - R v y‖ ≤ B ∧
      ‖(R u x - R v x) - (R u y - R v y)‖ ≤ B * dist x.val y.val ^ (α : ℝ) := by
  classical
  have h (z : S) := costaPatchEstimate_off_saddle H D ha α hα z.val
    (fun he => ho (he ▸ z.property))
  unfold CostaPatchEstimate at h
  choose c hc r hr s hS M hM hp using h
  let U := fun z : S => ball z.val (r z)
  obtain ⟨I,hI⟩ := hs.elim_finite_subcover U (fun _ => isOpen_ball) (by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hr _)⟩)
  have cover : S ⊆ ⋃ i : I, U i.val := by
    intro z hz
    obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp (hI hz)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hz'⟩
  obtain ⟨δ,hδ,hball⟩ := lebesgue_number_lemma_of_metric hs (fun i : I =>
    show IsOpen (U i.val) from isOpen_ball) cover
  obtain ⟨t,ht,L,hL,hbound⟩ := uniform_patch_constants (fun i : I => c i.val)
    (fun i => s i.val) (fun i => M i.val) (fun i => hc _) (fun i => hS _)
  refine ⟨t,ht,δ,hδ,L,hL,?_⟩
  intro ε hε hsmall u v huv p x y hx hy hpx hpy R B
  obtain ⟨i,hi⟩ := hball _ hx
  obtain ⟨h₁,h₂,h₃⟩ := hbound i
  have hym : y.val.val ∈ ball x.val.val δ := by
    rw [mem_ball,dist_comm]
    exact hy
  obtain ⟨h₄,h₅⟩ := hp i.val ε hε (hsmall.trans_le h₁) u v (huv.trans h₂) p x y
    (hi (mem_ball_self hδ)) (hi hym) hpx hpy
  have hB : M i.val * (‖u‖+‖v‖) * ‖u-v‖ ≤ B := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (add_nonneg (norm_nonneg u) (norm_nonneg v))) (norm_nonneg _)
  exact ⟨h₄.trans hB,h₅.trans (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg dist_nonneg _))⟩

end SteklovLean.Costa
