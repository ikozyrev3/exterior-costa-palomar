module

public import SteklovLean.Costa.ArticleCompactTests
public import SteklovLean.Costa.ArticleUniformBoundaryTrace
public import SteklovLean.Costa.SaddleArticleBoundarySquaredLevelHessian

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set
open scoped NNReal
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
attribute [local instance] weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace
set_option maxHeartbeats 4000000

theorem costaArticleBoundary_small_lift (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ → ∀ q : CostaPhysicalHoleBoundary s,
      ∃ z : ℂ, q.val = costaTorusProjection z ∧ dist z omega ≤ s := by
  obtain ⟨a,ha,hg⟩ := costaPhysicalHoleBoundary_global_article_curve_eq_implies_period H
  obtain ⟨b,hb,hc⟩ := saddleRescaledSphereLevel_global_article_boundary_chart_size_control
  obtain ⟨c,hc',hr⟩ := saddleRescaledSphereLevel_existsUnique_radial_root
  refine ⟨min a (min b c),lt_min ha (lt_min hb hc'),?_⟩
  intro s hs hd q
  obtain ⟨h1,h2,h3⟩ := (show s < a ∧ s < b ∧ s < c by simpa using hd)
  obtain ⟨r,_,_,hl,_,_,_,_,hcov,_⟩ := hg s hs h1
  obtain ⟨r',_,_,hl',hsize,_⟩ := hc s hs h2 1 (by simp)
  have he : r = r' := by
    funext t
    obtain ⟨_,_,hu⟩ := hr s hs h3 _ (saddleUnitCircleDirection_norm (y := 1) (by simp) t)
    exact (hu _ (hl t)).trans (hu _ (hl' t)).symm
  obtain ⟨t,_,ht⟩ := hcov q.val q.property
  refine ⟨_,ht,?_⟩
  rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (div_pos hs Real.pi_pos),he]
  apply le_trans (mul_le_mul_of_nonneg_left (hsize t).2.2 (div_pos hs Real.pi_pos).le)
  rw [div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) hs.le

theorem costaCompactTest_lift_bound (u : costaCompactC2ScalarDomain)
    (h : u.val (costaTorusProjection omega) = 0) (z : ℂ) :
    ‖u.val (costaTorusProjection z)‖ ≤ ‖costaCompactC2Gradient u‖ * dist z omega := by
  have hl : LipschitzWith ‖costaCompactC2Gradient u‖₊ (u.val ∘ costaTorusProjection) :=
    lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      (fun x => (costaCompactC2Gradient_hasFDerivAt u x).differentiableAt) (by
        intro x
        rw [(costaCompactC2Gradient_hasFDerivAt u x).fderiv]
        exact (costaCompactC2Gradient u).norm_coe_le_norm _)
  simpa only [Function.comp_apply,h,dist_zero_right,coe_nnnorm] using hl.dist_le_mul z omega

theorem costaArticleCompactTest_robin_bound (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
        (α : ℝ≥0) (u : costaCompactC2ScalarDomain) (hh : MemHolder α (costaCompactC2Hessian u)),
      u.val (costaTorusProjection omega) = 0 →
      ‖costaArticlePhysicalHoleShiftedRobinExponential H s hs ha *
        costaWeightedSourceBoundaryRobinContinuousOperator H s hs hn α
          (costaArticleCompactTest H s hs α u hh)‖ ≤
        (1 + 2 * Real.pi) * ‖costaCompactC2Gradient u‖ := by
  obtain ⟨a,ha',hl⟩ := costaArticleBoundary_small_lift H
  obtain ⟨b,hb,_,he⟩ := costaPhysicalHoleBoundary_conformalFactor_uniform_bounds H
  refine ⟨min a b,lt_min ha' hb,?_⟩
  intro s hs hd ha hn α u hh hu
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro q
  obtain ⟨z,hz,hdz⟩ := hl s hs (lt_min_iff.mp hd).1 q
  have hv : ‖u.val q.val‖ ≤ ‖costaCompactC2Gradient u‖ * s := by
    rw [hz]
    exact (costaCompactTest_lift_bound u hu z).trans
      (mul_le_mul_of_nonneg_left hdz (norm_nonneg _))
  let p := costaConformalLogFactor (costaPhysicalBoundaryToRegular H s ha q)
  have hp : Real.exp p ≤ 2 * Real.pi := (he s hs (lt_min_iff.mp hd).2 q).2
  rw [ContinuousMap.mul_apply,costaArticleCompactTest_robin]
  change ‖Real.exp p * (Real.exp (-p) * _ + _)‖ ≤ _
  rw [mul_add,← mul_assoc,Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos p).ne',one_mul,
    add_mul,one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine ((costaCompactC2Gradient u q.val).le_opNorm _).trans ?_
    rw [costaBoundaryFlatOutwardNormal_norm H s hs hn q,mul_one]
    exact (costaCompactC2Gradient u).norm_coe_le_norm _
  · rw [norm_mul,norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      norm_inv,Real.norm_eq_abs,abs_of_pos hs]
    apply mul_le_mul hp _ (by positivity) (by positivity)
    rw [inv_mul_le_iff₀ hs,mul_comm]
    exact hv

end SteklovLean.Costa
