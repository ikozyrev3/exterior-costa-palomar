module

public import SteklovLean.Costa.ArticleCompactPairingBound
public import SteklovLean.Costa.ArticleMovingCompactness
public import SteklovLean.Costa.ArticleSignedWeakLoads
public import SteklovLean.Costa.FullHolderJacobiInverse

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter
open scoped NNReal Topology RealInnerProductSpace
set_option maxHeartbeats 3000000

theorem costaArticle_weak_mode_limit
    (H : HoffmanMeeks1985CostaEmbeddedness)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    (ha : ∀ n, r n < costaBoundaryAtlasRadius H) (hn : ∀ n, r n < costaBoundaryNormalRadius H)
    (α : ℝ≥0)
    (U : ∀ n, costaArticlePhysicalHoleEnergyCompletion H (r n) (hr n) (ha n) (hn n) α)
    (hU : ∀ n, U n ∈ costaArticleCharacterEnergySubmodule H (r n) (hr n) (ha n) (hn n) α) :
    let V := fun n => costaArticlePhysicalHoleCompletedValueL2 H (r n) (hr n) (ha n) (hn n) α
    let w := fun n => costaPhysicalHoleZeroExtension (r n) (V n (U n))
    (∀ n, ‖V n (U n)‖ = 1) →
    (∀ n v, inner ℝ (U n) v =
      (costaCompactifiedPotentialSup + 1) * inner ℝ (V n (U n)) (V n v)) →
    ∃ z ∈ costaHaarL2Invariants, ‖z‖ = 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (w ∘ φ) atTop (𝓝 z) ∧
      ∀ u : costaCompactC2ScalarDomain, MemHolder α (costaCompactC2Hessian u) →
        u.val (costaTorusProjection omega) = 0 →
        inner ℝ (costaContinuousToHaarL2 (costaCompactJacobiContinuousOperator u)) z = 0 := by
  intro V w h1 hmode
  obtain ⟨z,hz,hz1,φ,hφ,hw⟩ :=
    costaArticle_weak_mode_strong_subseq H r hr hr0 ha hn (fun _ => α) U hU h1 hmode
  refine ⟨z,hz,hz1,φ,hφ,hw,?_⟩
  intro u hh hu
  have he (n) : ‖U n‖^2 = costaCompactifiedPotentialSup + 1 := by
    have h := hmode n (U n)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,h1,one_pow,mul_one] at h
    exact h
  have hb (n) : ‖U n‖ ≤ ‖U 0‖ :=
    le_of_sq_le_sq (le_of_eq ((he n).trans (he 0).symm)) (norm_nonneg _)
  obtain ⟨a,ha',ht⟩ := costaArticle_weak_mode_pairing_bound H
  obtain ⟨b,hb',_,hf⟩ := costaPhysicalHoleBoundary_conformalFactor_uniform_lower_bound H
  let m := 2 * Real.pi / 3
  have hm : 0 < m := by unfold m; positivity
  let C := 2 / Real.sqrt m * ((1 + 2 * Real.pi) * ‖costaCompactC2Gradient u‖)
  let J := costaContinuousToHaarL2 (costaCompactJacobiContinuousOperator u)
  have hsmall : Tendsto (r ∘ φ) atTop (𝓝 0) := hr0.comp hφ.tendsto_atTop
  have hlim : Tendsto (fun i => |inner ℝ J ((w ∘ φ) i)|) atTop (𝓝 |inner ℝ J z|) :=
    (tendsto_const_nhds.inner hw).abs
  have hle : |inner ℝ J z| ≤ 0 * (C * ‖U 0‖) := by
    apply le_of_tendsto_of_tendsto hlim (hsmall.mul_const _)
    filter_upwards [hsmall.eventually (gt_mem_nhds ha'),hsmall.eventually (gt_mem_nhds hb')]
      with i hi hi'
    refine (ht _ (hr (φ i)) hi (ha _) (hn _) α m hm (hf _ (hr _) hi') (U (φ i))
      (hmode _) u hh hu).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb _) (by positivity))
      (hr _).le
  rw [zero_mul] at hle
  exact abs_nonpos_iff.mp hle

/-- Signed averages of C² data are Jacobi images of admissible saddle-zero tests. -/
theorem costaArticle_compact_test_dense (hN : CostaNoEquivariantKernel)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (z : CostaTorusHaarL2) (hz : z ∈ costaHaarL2Invariants)
    (ht : ∀ u : costaCompactC2ScalarDomain, MemHolder α (costaCompactC2Hessian u) →
      u.val (costaTorusProjection omega) = 0 →
      inner ℝ (costaContinuousToHaarL2 (costaCompactJacobiContinuousOperator u)) z = 0) :
    z = 0 := by
  suffices h : inner ℝ z z = 0 from inner_self_eq_zero.mp h
  have hc : IsClosed {y : CostaTorusHaarL2 | inner ℝ y z = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  refine costaCompactC2ToHaarL2_denseRange.induction_on (p := fun y => inner ℝ y z = 0) z hc ?_
  intro v
  let w := costaCompactC2ArticleAverage v
  let f : CostaCompactHolderTarget α := compactHolderOfMemHolder α
    (costaCompactC2ContinuousInclusion w) (costaCompactC2_memHolder α hα1.le w)
  have hf : ∀ e : costaArticleSymmetryGroup, ∀ q,
      costaHolderTargetToContinuous α f (costaArticleFullTorusAction e q) =
        costaArticleCharacter e * costaHolderTargetToContinuous α f q :=
    costaCompactC2ArticleAverage_equivariant v
  let x := costaFullHolderJacobiInverse hN α hα hα1 f
  let u := costaHolderSourceToCompactC2 α x
  have hu : u.val (costaTorusProjection omega) = 0 := by
    let e := costaArticleDihedralEquiv (.sr 3)
    have he : costaArticleCharacter e = -1 := costaDihedralCharacter_named_generators.2.2
    have hh := costaFullHolderJacobiInverse_equivariant hN α hα hα1 f hf e
      (costaTorusProjection omega)
    rw [costaArticleFullTorusAction_projection_saddle,he,neg_one_mul] at hh
    exact eq_zero_of_neg_eq hh.symm
  have hj : costaHolderJacobi α hα1.le x = f :=
    costaFullHolderJacobiInverse_solves hN α hα hα1 f hf
  have he : costaCompactJacobiHaarL2Operator u = costaHaarL2Average (costaCompactC2ToHaarL2 v) :=
    (costaHolderJacobi_HaarL2 α hα1.le x).symm.trans
      ((congrArg (costaHolderTargetToHaarL2 α) hj).trans (costaCompactC2ToHaarL2_average v))
  change inner ℝ (costaCompactC2ToHaarL2 v) z = 0
  rw [← costaHaarL2Average_inner_invariant _ z hz,← he]
  exact ht u (costaHolderSource_canonicalHessian_memHolder α x) hu

theorem costaArticle_weak_kernel_zero (H : HoffmanMeeks1985CostaEmbeddedness)
    (hN : CostaNoEquivariantKernel) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
        (u : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α),
      u ∈ costaArticleCharacterEnergySubmodule H s hs ha hn α →
      (∀ v, inner ℝ u v = (costaCompactifiedPotentialSup + 1) *
        inner ℝ (costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α u)
          (costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α v)) → u = 0 := by
  by_contra! h
  obtain ⟨d,_,hd,hd0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose r hr hrd ha hn u hu he hnz using fun n => h (d n) (hd n)
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd0
      (fun n => (hr n).le) (fun n => (hrd n).le)
  let V := fun n => costaArticlePhysicalHoleCompletedValueL2 H (r n) (hr n) (ha n) (hn n) α
  let U := fun n => ‖V n (u n)‖⁻¹ • u n
  have hnorm (n) : ‖V n (U n)‖ = 1 := by
    have hp : ‖V n (u n)‖ ≠ 0 := by
      intro hz
      have hx := he n (u n)
      rw [norm_eq_zero.mp hz,inner_zero_left,mul_zero] at hx
      exact hnz n (inner_self_eq_zero.mp hx)
    unfold U
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ hp]
  have hm (n) (v) : inner ℝ (U n) v =
      (costaCompactifiedPotentialSup + 1) * inner ℝ (V n (U n)) (V n v) := by
    unfold U
    rw [real_inner_smul_left,map_smul,real_inner_smul_left,he n,mul_left_comm]
  obtain ⟨z,hz,hz1,_,_,_,ht⟩ := costaArticle_weak_mode_limit H r hr hr0 ha hn α U
    (fun n => Submodule.smul_mem _ _ (hu n)) hnorm hm
  rw [costaArticle_compact_test_dense hN α hα hα1 z hz ht,norm_zero] at hz1
  exact zero_ne_one hz1

theorem costaArticle_signed_mixed_unique
    (H : HoffmanMeeks1985CostaEmbeddedness)
    (hN : CostaNoEquivariantKernel) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
        (m : ℝ) (hm : 0 < m)
        (hf : ∀ q : CostaPhysicalHoleBoundary s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular H s ha q)))
        (f : C(CostaPhysicalHoleCarrier s, ℝ)) (g : C(CostaPhysicalHoleBoundary s, ℝ)),
      (∀ e q, f (costaPhysicalHoleAction s e q) = costaArticleCharacter e * f q) →
      (∀ e q, g (costaPhysicalBoundaryAction s e q) = costaArticleCharacter e * g q) →
      let S := costaArticleCharacterEnergySubmodule H s hs ha hn α
      let V := costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α
      let L := (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α f g).fromCompletion
      let Q := fun u v => inner ℝ u v - (costaCompactifiedPotentialSup + 1) * inner ℝ (V u) (V v)
      ∃! u, u ∈ S ∧ ∀ v, Q u v = L v := by
  obtain ⟨a,ha',ht⟩ := costaArticle_signed_mixed_solvability H
  obtain ⟨b,hb,hk⟩ := costaArticle_weak_kernel_zero H hN α hα hα1
  refine ⟨min a b,lt_min ha' hb,?_⟩
  intro s hs hd ha hn m hm hf f g hV hB S V L Q
  have hz : ∀ u ∈ S, (∀ v, Q u v = 0) → u = 0 :=
    fun u hu he => hk s hs (lt_min_iff.mp hd).2 ha hn u hu (fun v => sub_eq_zero.mp (he v))
  obtain ⟨u,hu,he⟩ := (ht s hs (lt_min_iff.mp hd).1 ha hn α m hm hf f g hV hB).mpr
    (fun x hx h => by rw [hz x hx h,map_zero])
  refine ⟨u,⟨hu,he⟩,?_⟩
  rintro x ⟨hx,hxe⟩
  apply sub_eq_zero.mp
  refine hz _ (S.sub_mem hx hu) ?_
  intro v
  have hsub : Q (x-u) v = Q x v - Q u v := by
    unfold Q
    rw [inner_sub_left,map_sub,inner_sub_left,mul_sub]
    ring
  exact hsub.trans (sub_eq_zero.mpr ((hxe v).trans (he v).symm))

end SteklovLean.Costa
