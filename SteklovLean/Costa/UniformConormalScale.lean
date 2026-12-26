module

public import SteklovLean.Costa.SaddleRobinCoefficientHolder
public import SteklovLean.Costa.UniformBoundaryTangent

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped NNReal ContDiff Manifold
set_option maxHeartbeats 1400000

theorem costaBoundary_rescaled_disk_lift (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ q : CostaPhysicalHoleBoundary ε, ∃ y : ℂ, ‖y‖ ≤ 2 ∧
        q.val = costaTorusProjection (omega + (ε / Real.pi) • y) := by
  obtain ⟨K,hK,a,ha,hv⟩ := saddleRescaledSphereLevel_global_article_boundary_value_estimate
  obtain ⟨b,hb,hc⟩ := costaPhysicalHoleBoundary_exists_single_global_article_curve H
  obtain ⟨c,hc',hu⟩ := saddleRescaledSphereLevel_existsUnique_radial_root
  refine ⟨min (min a b) (min c (min 1 K⁻¹)),by positivity,?_⟩
  intro ε hε h q
  simp only [lt_min_iff] at h
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄,h₅⟩ := h
  obtain ⟨R,_,_,hR⟩ := hv ε hε h₁ 1 (by simp)
  obtain ⟨S,_,_,hS,_,_,_,_,hcover⟩ := hc ε hε h₂
  have he : S = R := by
    funext t
    obtain ⟨_,_,hu'⟩ := hu ε hε h₃ (saddleUnitCircleDirection 1 t)
      (saddleUnitCircleDirection_norm (by norm_num) t)
    exact (hu' _ (hS t)).trans (hu' _ ⟨(hR t).1,(hR t).2.1,(hR t).2.2.1⟩).symm
  subst S
  obtain ⟨t,_,ht⟩ := hcover q.val q.property
  refine ⟨saddleRescaledBoundaryArticleCoordinate ε R 1 t,?_,ht⟩
  have hk : ε * K < 1 := by rw [← one_div] at h₅; exact (lt_div_iff₀ hK).mp h₅
  have hh := norm_sub_norm_le (saddleRescaledBoundaryArticleCoordinate ε R 1 t)
    (saddleUnitCircleDirection 1 t)
  rw [saddleUnitCircleDirection_norm (by norm_num)] at hh
  nlinarith [(hR t).2.2.2,mul_le_mul_of_nonneg_left
    (show ε ^ 2 ≤ ε by nlinarith) hK.le]

theorem costaBoundaryConormalScale_rescaled_identity
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM) (q : CostaPhysicalHoleBoundary ε)
    (y : ℂ) (hqprojection : q.val = costaTorusProjection (omega + (ε / Real.pi) • y)) :
    costaSaddleNormalizedRobinCoefficientRescaled ε y =
      Real.pi * costaBoundaryConormalScale hHM ε hεatlas q := by
  let z := omega + (ε / Real.pi) • y
  have hqregular : q.val ∈ costaRegularTorusDomain :=
    costaPhysicalBoundary_mem_regular hHM ε hεatlas q
  have hzregular : z ∈ costaRegularParameters := by
    apply (mem_costaRegularTorusDomain z).mp
    change costaTorusProjection z ∈ costaRegularTorusDomain
    rw [← hqprojection]
    exact hqregular
  let p : costaRegularTorusOpen := ⟨q.val, hqregular⟩
  have hp : p = costaPhysicalBoundaryToRegular hHM ε hεatlas q := rfl
  have hdensity : costaSaddleMetricDensity z = costaConformalMetricFactor p := by
    rw [costaSaddleMetricDensity_eq_conformalMetricFactor z hzregular]
    congr 1
    apply Subtype.ext
    exact hqprojection.symm
  rw [costaBoundaryConormalScale_eq_exp_neg, Real.exp_neg, exp_costaConformalLogFactor,
    ← hp, ← hdensity, ← div_eq_mul_inv]
  rfl

theorem costaBoundaryConormalScale_quadratic (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ C > 0, ∃ δ > 0, ∀ ε (_hε : 0 < ε), ε < δ →
      ∀ hat : ε < costaBoundaryAtlasRadius H,
      ∀ α : ℝ≥0, α ≤ 1 →
      ∃ E : C(CostaPhysicalHoleBoundary ε,ℝ),
        (∀ p, E p = costaBoundaryConormalScale H ε hat p - 1 / Real.pi) ∧
        MemHolder α E ∧ costaScaledHolderSize ε α E ≤ C * ε ^ 2 := by
  obtain ⟨a,ha,hl⟩ := costaBoundary_rescaled_disk_lift H
  obtain ⟨A,hA,B,hB,_,_,b,hb,hj⟩ :=
    costaSaddleNormalizedRobinCoefficient_rescaled_C2_uniform_bound 2 (by norm_num)
  obtain ⟨c,hc,hd⟩ :=
    costaSaddleNormalizedRobinCoefficient_rescaled_contDiffAt_on_fixed_ball 2 (by norm_num)
  refine ⟨A + (2*A+B), by positivity, min (min a b) (min c (1/4)), by positivity, ?_⟩
  intro ε hε h hat α hα
  simp only [lt_min_iff] at h
  obtain ⟨⟨he₁,he₂⟩,he₃,he₄⟩ := h
  let := costaPhysicalBoundaryChartedSpace H ε hε hat
  let := costaPhysicalBoundary_isManifold H ε hε hat
  let E : C(CostaPhysicalHoleBoundary ε,ℝ) :=
    ⟨fun p => costaBoundaryConormalScale H ε hat p - 1 / Real.pi,
      (contMDiff_costaBoundaryConormalScale H ε hε hat).continuous.sub continuous_const⟩
  let F := costaSaddleNormalizedRobinCoefficientRescaled ε
  have heq (p : CostaPhysicalHoleBoundary ε) (y : ℂ)
      (hy : p.val = costaTorusProjection (omega + (ε / Real.pi) • y)) :
      F y - 1 = Real.pi * E p := by
    change F y - 1 = Real.pi * (costaBoundaryConormalScale H ε hat p - 1 / Real.pi)
    unfold F
    rw [costaBoundaryConormalScale_rescaled_identity H ε hat p y hy,mul_sub,
      mul_div_cancel₀ _ Real.pi_ne_zero]
  have hsup : ‖E‖ ≤ A * ε ^ 2 := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro p
    obtain ⟨y,hy,hp⟩ := hl ε hε he₁ p
    have hv : |F y - 1| ≤ A * ε ^ 2 := (hj ε y hε he₂ hy).1
    rw [heq p y hp,abs_mul,abs_of_pos Real.pi_pos,← Real.norm_eq_abs] at hv
    exact (le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])).trans hv
  have hball (y : ℂ) (hy : ‖y‖ ≤ 2) :
      omega + (ε / Real.pi) • y ∈ ball omega (1/4) := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos hε Real.pi_pos),div_mul_eq_mul_div,div_lt_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  have hdiff (y : ℂ) (hy : y ∈ closedBall (0 : ℂ) 2) : DifferentiableAt ℝ F y :=
    (hd ε hε he₃ y (by simpa using hy)).differentiableAt (by norm_num)
  have hder (y : ℂ) (hy : y ∈ closedBall (0 : ℂ) 2) : ‖fderiv ℝ F y‖ ≤ B * ε ^ 2 := by
    simpa [F,norm_iteratedFDeriv_one] using (hj ε y hε he₂ (by simpa using hy)).2.1
  refine ⟨E,fun _ => rfl,?_⟩
  rw [add_mul]
  refine costaScaledHolderSize_of_scaled_lipschitz ε hε α hα E _ _ hsup
    (by nlinarith [show 0 ≤ B * ε ^ 2 by positivity]) ?_
  intro p q
  obtain ⟨x,hx,hp⟩ := hl ε hε he₁ p
  obtain ⟨y,hy,hq⟩ := hl ε hε he₁ q
  have hdist : dist p q = (ε / Real.pi) * ‖y-x‖ := by
    change dist p.val q.val = _
    rw [hp,hq,costaTorusProjection_dist_eq_on_quarter_ball omega (hball x hx) (hball y hy),
      dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos hε Real.pi_pos),norm_sub_rev]
  have hv := (convex_closedBall (0 : ℂ) 2).norm_image_sub_le_of_norm_fderiv_le
    (f := F) (C := B * ε ^ 2) hdiff hder (show x ∈ closedBall (0 : ℂ) 2 by simpa using hx)
      (show y ∈ closedBall (0 : ℂ) 2 by simpa using hy)
  rw [show F y - F x = Real.pi * (E q - E p) by
        linarith [heq p x hp,heq q y hq],norm_mul,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
      norm_sub_rev (E q)] at hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show B ≤ 2*A+B by linarith) (sq_nonneg ε)) dist_nonneg)
  rw [hdist]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hv hε.le]

theorem costaScaledHolderSize_smul {X F : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : ℝ) (hs : 0 < s) (α : ℝ≥0) (f : C(X,ℝ)) (v : C(X,F))
    (hf : MemHolder α f) (hv : MemHolder α v) :
    let w : C(X,F) := ⟨fun p => f p • v p, f.continuous.smul v.continuous⟩
    MemHolder α w ∧ costaScaledHolderSize s α w ≤
      costaScaledHolderSize s α f * costaScaledHolderSize s α v := by
  intro w
  let I := ContinuousLinearMap.id ℝ F
  let L : C(X,F →L[ℝ] F) :=
    ⟨fun p => f p • I, f.continuous.smul continuous_const⟩
  have hi : ‖I‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun x => by simp [I])
  have hl : HolderWith (nnHolderNorm α f) α L := by
    apply compactHolderWith_of_dist_bound
    intro x y
    change dist (f x • I) (f y • I) ≤ _
    rw [dist_eq_norm,← sub_smul,norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) hi).trans ?_
    simpa only [dist_eq_norm] using hf.holderWith.dist_le x y
  have hsize : costaScaledHolderSize s α L ≤ costaScaledHolderSize s α f := by
    apply add_le_add
    · apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
      intro p
      change ‖f p • I‖ ≤ _
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hi).trans (f.norm_coe_le_norm p)
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl.nnholderNorm_le) (by positivity)
  exact ⟨compactHolder_clm_apply_memHolder α L v hl.memHolder hv,
    (costaScaledHolderSize_apply s hs α L v hl.memHolder hv).trans
      (mul_le_mul_of_nonneg_right hsize (by unfold costaScaledHolderSize; positivity))⟩

theorem costaBoundaryMUnitConormal_quadratic (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ K > 0, ∃ δ > 0, ∀ ε (_hε : 0 < ε), ε < δ →
      ∀ hn : ε < costaBoundaryNormalRadius H, ∀ α : ℝ≥0, α ≤ 1 →
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      ∃ W : C(CostaPhysicalHoleBoundary ε,ℂ),
        (∀ p, W p = (show ℂ from costaBoundaryMUnitConormal H ε hat p) -
          (1 / Real.pi : ℝ) • costaBoundaryFlatOutwardNormal ε p) ∧
        MemHolder α W ∧ costaScaledHolderSize ε α W ≤ K * ε ^ 2 := by
  obtain ⟨A,hA,a,ha,hE⟩ := costaBoundaryConormalScale_quadratic H
  obtain ⟨b,hb,hN⟩ := costaBoundaryFlatOutwardNormal_scaled_holder H
  refine ⟨A * (1 + 8 * Real.pi ^ 2),by positivity,min a b,lt_min ha hb,?_⟩
  intro ε hε h hn α hα hat
  let := costaPhysicalBoundaryChartedSpace H ε hε hat
  let N : C(CostaPhysicalHoleBoundary ε,ℂ) :=
    ⟨costaBoundaryFlatOutwardNormal ε,
      (contMDiff_costaBoundaryFlatOutwardNormal H ε hε hn).continuous⟩
  obtain ⟨E,he,hem,hes⟩ := hE ε hε (lt_min_iff.mp h).1 hat α hα
  obtain ⟨hnm,hns⟩ := hN ε hε (lt_min_iff.mp h).2 hn α hα
  obtain ⟨hm,hs⟩ := costaScaledHolderSize_smul ε hε α E N hem hnm
  refine ⟨⟨fun p => E p • N p,E.continuous.smul N.continuous⟩,?_,hm,hs.trans ?_⟩
  · intro p
    change E p • N p = _
    rw [he,sub_smul]
    rfl
  · rw [mul_right_comm A]
    exact mul_le_mul hes hns (by unfold costaScaledHolderSize; positivity) (by positivity)


end SteklovLean.Costa
