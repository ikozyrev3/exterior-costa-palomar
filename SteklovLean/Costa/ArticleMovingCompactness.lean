module

public import SteklovLean.Costa.ArticleUniformLocalRellich

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Filter Metric
open scoped NNReal Topology ContDiff
set_option maxHeartbeats 2000000
local notation "μ" => costaTorusHaarProbability
local notation "π" => costaTorusProjection

lemma cover_glue (S : Set CostaParameterTorus) (hS : IsCompact S)
    (F : Set CostaTorusHaarL2)
    (hl : ∀ q ∈ S, ∃ A : Set CostaParameterTorus, IsOpen A ∧ q ∈ A ∧
      TotallyBounded (costaHaarRestriction A '' F)) :
    TotallyBounded (costaHaarRestriction S '' F) := by
  classical
  by_cases he : S.Nonempty
  · choose A ho hm ht using fun q : S => hl q q.property
    have hcover : S ⊆ ⋃ q, A q := fun q hq => mem_iUnion.mpr ⟨⟨q,hq⟩,hm _⟩
    obtain ⟨t,hsub⟩ := hS.elim_finite_subcover A ho hcover
    have hcov : S ⊆ ⋃ i : t, A i.val := by
      simpa only [iUnion_subtype] using hsub
    obtain ⟨q,hq⟩ := he
    obtain ⟨i,_⟩ := mem_iUnion.mp (hcov hq)
    let : Nonempty ↥t := ⟨i⟩
    apply totallyBounded_of_finite_cover_L2_restrictions μ S (fun i : t => A i.val) _ hcov
    intro j
    let P : Lp ℝ 2 (costaTorusHaarProbability.restrict (A j.val)) →L[ℝ]
        Lp ℝ 2 (costaTorusHaarProbability.restrict (S ∩ A j.val)) :=
      LpMeasureRestriction.continuous (Measure.restrict_mono inter_subset_right le_rfl)
    apply ((ht j.val).image P.uniformContinuous).subset
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨_,⟨x,hx,rfl⟩,?_⟩
    apply Lp.ext
    have h (T : Set CostaParameterTorus) (hT : S ∩ A j.val ⊆ T) :
        ⇑(LpMeasureRestriction.continuous (𝕜 := ℝ)
          (Measure.restrict_mono hT le_rfl) (costaHaarRestriction T x)) =ᵐ[
            costaTorusHaarProbability.restrict (S ∩ A j.val)] ⇑x :=
      (LpMeasureRestriction.continuous_coe_ae (𝕜 := ℝ) _ _).trans
        ((LpMeasureRestriction.continuous_coe_ae (𝕜 := ℝ) Measure.restrict_le_self x).filter_mono
          (ae_mono (Measure.restrict_mono hT le_rfl)))
    exact (h _ inter_subset_right).trans (h _ inter_subset_left).symm
  rw [not_nonempty_iff_eq_empty.mp he]
  apply (Set.finite_singleton 0).totallyBounded.subset
  rintro _ ⟨x,_,rfl⟩
  apply mem_singleton_iff.mpr
  apply Lp.ext
  simp [Filter.EventuallyEq]

/-- Compactness on every fixed compact subset of the punctured torus,
uniform for a moving sequence with bounded shifted energy. -/
theorem costaArticle_moving_away (H : HoffmanMeeks1985CostaEmbeddedness)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    (ha : ∀ n, r n < costaBoundaryAtlasRadius H) (hn : ∀ n, r n < costaBoundaryNormalRadius H)
    (α : ℕ → ℝ≥0)
    (U : ∀ n, costaArticlePhysicalHoleEnergyCompletion H (r n) (hr n) (ha n) (hn n) (α n))
    (B : ℝ) (hB : 0 ≤ B) (hU : ∀ n, ‖U n‖ ≤ B)
    (S : Set CostaParameterTorus) (hS : IsCompact S) (hs : π omega ∉ S) :
    let w := fun n => costaPhysicalHoleZeroExtension (r n)
      (costaArticlePhysicalHoleCompletedValueL2 H (r n) (hr n) (ha n) (hn n) (α n) (U n))
    TotallyBounded (costaHaarRestriction S '' range w) := by
  intro w
  apply cover_glue S hS
  intro q hq
  have hpos := costaInvariantTorusSaddleScale_pos q (fun h => hs (h ▸ hq))
  have hsur : Function.Surjective π := QuotientAddGroup.mk_surjective
  obtain ⟨c,rfl⟩ := hsur q
  let d := costaInvariantTorusSaddleScale (π c) / 2
  have hd : 0 < d := half_pos hpos
  let T := {x | d < costaInvariantTorusSaddleScale x}
  have ht : IsOpen T := isOpen_lt continuous_const costaInvariantTorusSaddleScale_continuous
  let W := ball c (1/4) ∩ π ⁻¹' T
  have hw : IsOpen W := isOpen_ball.inter (ht.preimage isCoveringMap_costaTorusProjection.continuous)
  have hcw : c ∈ W := ⟨mem_ball_self (by norm_num),half_lt_self hpos⟩
  obtain ⟨a,ha',hw'⟩ := Metric.isOpen_iff.mp hw c hcw
  let ψ : ContDiffBump c := ⟨a/4,a/2,by positivity,by linarith⟩
  let K := ball c ψ.rIn
  have hku : K ⊆ W := (ball_subset_ball (show ψ.rIn ≤ a by change a/4 ≤ a; linarith)).trans hw'
  have hψ : tsupport (⇑ψ) ⊆ W := by
    rw [ψ.tsupport_eq]
    exact (closedBall_subset_ball (show ψ.rOut < a from half_lt_self ha')).trans hw'
  have hop : IsOpenMap π := QuotientAddGroup.isOpenMap_coe
  have hpk := hop K isOpen_ball
  refine ⟨π '' K,hpk,⟨c,mem_ball_self ψ.rIn_pos,rfl⟩,?_⟩
  obtain ⟨F,hF,hh⟩ := costaArticle_uniform_patch_rellich H c W K hku inter_subset_left
    isOpen_ball.measurableSet hpk.measurableSet ψ ψ.contDiff ψ.hasCompactSupport hψ
    (fun _ hz => ψ.one_of_mem_closedBall (ball_subset_closedBall hz)) B hB
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hr0.eventually (gt_mem_nhds hd))
  apply (hF.union (((finite_Iio N).image (fun n => costaHaarRestriction (π '' K) (w n))).totallyBounded)).subset
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  by_cases h : n < N
  · exact Or.inr ⟨n,h,rfl⟩
  left
  refine hh _ (hr n) (ha n) (hn n) (α n) ?_ (U n) (hU n)
  intro z hz
  exact ⟨hz.1,interior_maximal (show T ⊆ costaPhysicalHoleDomain (r n) from
    fun _ hx => (hN n (le_of_not_gt h)).le.trans (le_of_lt hx)) ht hz.2⟩

/-- Strong compactness of normalized weak character modes in one fixed
Haar space. The limit retains its full mass and the article symmetry. -/
theorem costaArticle_weak_mode_strong_subseq
    (H : HoffmanMeeks1985CostaEmbeddedness)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    (ha : ∀ n, r n < costaBoundaryAtlasRadius H) (hn : ∀ n, r n < costaBoundaryNormalRadius H)
    (α : ℕ → ℝ≥0)
    (U : ∀ n, costaArticlePhysicalHoleEnergyCompletion H (r n) (hr n) (ha n) (hn n) (α n))
    (hU : ∀ n, U n ∈ costaArticleCharacterEnergySubmodule H (r n) (hr n) (ha n) (hn n) (α n)) :
    let V := fun n => costaArticlePhysicalHoleCompletedValueL2 H (r n) (hr n) (ha n) (hn n) (α n)
    let w := fun n => costaPhysicalHoleZeroExtension (r n) (V n (U n))
    (∀ n, ‖V n (U n)‖ = 1) →
    (∀ n v, inner ℝ (U n) v =
      (costaCompactifiedPotentialSup + 1) * inner ℝ (V n (U n)) (V n v)) →
    ∃ z ∈ costaHaarL2Invariants, ‖z‖ = 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (w ∘ φ) atTop (𝓝 z) := by
  intro V w h1 hmode
  refine costaArticle_weak_mode_subseq_of_away H r hr hr0 ha hn α U hU h1 hmode ?_
  intro ρ hρ
  have he (n) : ‖U n‖^2 = costaCompactifiedPotentialSup + 1 := by
    have h := hmode n (U n)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,h1,one_pow,mul_one] at h
    exact h
  have hb (n) : ‖U n‖ ≤ ‖U 0‖ :=
    le_of_sq_le_sq (le_of_eq ((he n).trans (he 0).symm)) (norm_nonneg _)
  exact costaArticle_moving_away H r hr hr0 ha hn α U _ (norm_nonneg _) hb _
    isOpen_ball.isClosed_compl.isCompact (fun h => h (mem_ball_self hρ))

end SteklovLean.Costa
