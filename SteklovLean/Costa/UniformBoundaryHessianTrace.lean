module

public import SteklovLean.Costa.CompactHolderProducts
public import SteklovLean.Costa.WeightedBoundaryHolderReadings

@[expose] public section

/-! Scale-independent estimates on the full physical frontier. -/
noncomputable section
namespace SteklovLean.Costa
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
open scoped NNReal

variable {X Y F : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restriction to a weight level controls even pairs outside the local
Hölder radius, without any dependence on a covering number. -/
theorem costa_scaled_level_pair (α : ℝ≥0) (w : C(X,ℝ)) (hw : ∀ x, 0 < w x)
    (u : ScaledLocalHolderSpace (F := F) α w)
    (i : Y → X) (hi : Isometry i) (s : ℝ) (hs : 0 < s) (he : ∀ p, w (i p) = s)
    (p q : Y) :
    let f := scaledLocalHolderToContinuous α w hw u
    s ^ (1 + (α : ℝ)) * ‖f (i p) - f (i q)‖ ≤
      (1 + 2 * (8 * Real.pi) ^ (α : ℝ)) * ‖u‖ * dist p q ^ (α : ℝ) := by
  intro f
  have hval (r : Y) : s * ‖f (i r)‖ ≤ ‖u‖ := by
    have h := ((scaledLocalHolderSpace_norm_iff α w hw u ‖u‖
      (norm_nonneg _)).mp le_rfl).1 (i r)
    rwa [he] at h
  by_cases hpq : p = q
  · subst q
    rw [sub_self,norm_zero,mul_zero]
    positivity
  by_cases hn : dist p q < s / (8 * Real.pi)
  · let a : LocalWeightedHolderPairs X (fun x => w x / (8 * Real.pi)) :=
      ⟨(i p,i p,i q),hi.injective.ne hpq,by
        change dist (i p) (i p) < w (i p) / _
        rw [dist_self,he]; positivity,by
        change dist (i q) (i p) < w (i p) / _
        rwa [hi.dist_eq,dist_comm,he]⟩
    have h := scaledLocalHolderSpace_pair_bound α w hw u a
    change w (i p) ^ (1 + (α : ℝ)) * ‖f (i p) - f (i q)‖ ≤
      ‖u.val.2‖ * dist (i p) (i q) ^ (α : ℝ) at h
    rw [he,hi.dist_eq] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (show ‖u.val.2‖ ≤ ‖u‖ from le_max_right _ _).trans
      (le_mul_of_one_le_left (norm_nonneg _) (by exact le_add_of_nonneg_right (by positivity)))
  have hfar : s ≤ 8 * Real.pi * dist p q := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (le_of_not_gt hn)
  have hpow := Real.rpow_le_rpow hs.le hfar α.coe_nonneg
  rw [Real.mul_rpow (by positivity) dist_nonneg] at hpow
  have hsub : s * ‖f (i p) - f (i q)‖ ≤ 2 * ‖u‖ := by
    have h := mul_le_mul_of_nonneg_left (norm_sub_le (f (i p)) (f (i q))) hs.le
    rw [mul_add] at h
    linarith [hval p,hval q]
  rw [Real.rpow_add hs,Real.rpow_one]
  calc
    _ = s ^ (α : ℝ) * (s * ‖f (i p) - f (i q)‖) := by ring
    _ ≤ ((8 * Real.pi) ^ (α : ℝ) * dist p q ^ (α : ℝ)) * (2 * ‖u‖) :=
      mul_le_mul hpow hsub (by positivity) (by positivity)
    _ ≤ _ := by nlinarith [show 0 ≤ ‖u‖ * dist p q ^ (α : ℝ) by positivity]

variable (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (hr : s < costaArticleScaleRadius H) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource H s hs α)
local notation "B" => costaWeightedSourceBoundaryHessian H s hs α u

include hr in
theorem costaBoundaryHessian_scaled_sup (q : CostaPhysicalHoleBoundary s) :
    s * ‖B q‖ ≤ ‖u‖ := by
  let w := costaPhysicalHoleWeight H s
  have h := ((scaledLocalHolderSpace_norm_iff α w (costaPhysicalHoleWeight_pos H s hs)
    u.val.2.2 ‖u.val.2.2‖ (norm_nonneg _)).mp le_rfl).1 (costaPhysicalBoundaryToHole s q)
  rw [show w (costaPhysicalBoundaryToHole s q) = s from
    costaPhysicalHoleWeight_on_frontier H s hr _ q.property] at h
  exact h.trans ((le_max_right _ _).trans (le_max_right _ _))

include hr in
theorem costaBoundaryHessian_scaled_pair (p q : CostaPhysicalHoleBoundary s) :
    s ^ (1 + (α : ℝ)) * ‖B p - B q‖ ≤
      (1 + 2 * (8 * Real.pi) ^ (α : ℝ)) * ‖u‖ * dist p q ^ (α : ℝ) := by
  have h := costa_scaled_level_pair α (costaPhysicalHoleWeight H s)
    (costaPhysicalHoleWeight_pos H s hs) u.val.2.2 (costaPhysicalBoundaryToHole s)
    (costaPhysicalBoundaryToHole_isometry s) s hs
    (fun z => costaPhysicalHoleWeight_on_frontier H s hr _ z.property) p q
  have hu : ‖u.val.2.2‖ ≤ ‖u‖ := (le_max_right _ _).trans (le_max_right _ _)
  exact h.trans (by gcongr)

include hr in
theorem costaBoundaryHessian_scaled_norm :
    s * ‖B‖ + s ^ (1 + (α : ℝ)) * (nnHolderNorm α B : ℝ) ≤
      (2 + 2 * (8 * Real.pi) ^ (α : ℝ)) * ‖u‖ := by
  let K := (1 + 2 * (8 * Real.pi) ^ (α : ℝ)) * ‖u‖ / s ^ (1 + (α : ℝ))
  have hK : 0 ≤ K := by unfold K; positivity
  have hB : HolderWith (Real.toNNReal K) α B := by
    apply compactHolderWith_of_dist_bound
    intro p q
    rw [Real.coe_toNNReal _ hK,dist_eq_norm]
    unfold K
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact costaBoundaryHessian_scaled_pair H s hs hr α u p q
  have hsemi : (nnHolderNorm α B : ℝ) ≤ K := by
    exact (show (nnHolderNorm α B : ℝ) ≤ (Real.toNNReal K : ℝ) by
      exact_mod_cast hB.nnholderNorm_le).trans_eq (Real.coe_toNNReal _ hK)
  have hh := (le_div_iff₀ (by positivity : 0 < s ^ (1 + (α : ℝ)))).mp hsemi
  have hn : ‖B‖ ≤ ‖u‖ / s := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro q
    rw [le_div_iff₀ hs,mul_comm]
    exact costaBoundaryHessian_scaled_sup H s hs hr α u q
  linarith [(le_div_iff₀ hs).mp hn]

section Product
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def costaScaledHolderSize (s : ℝ) (α : ℝ≥0) (g : C(X,F)) : ℝ :=
  ‖g‖ + s ^ (α : ℝ) * (nnHolderNorm α g : ℝ)

theorem costaScaledHolderSize_apply (δ : ℝ) (hδ : 0 < δ) (β : ℝ≥0)
    (f : C(X,E →L[ℝ] F)) (g : C(X,E)) (hf : MemHolder β f) (hg : MemHolder β g) :
    costaScaledHolderSize δ β
      (⟨fun x => f x (g x), f.continuous.clm_apply g.continuous⟩ : C(X,F)) ≤
      costaScaledHolderSize δ β f * costaScaledHolderSize δ β g := by
  let h : C(X,F) := ⟨fun x => f x (g x), f.continuous.clm_apply g.continuous⟩
  have hn : ‖h‖ ≤ ‖f‖ * ‖g‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    exact ((f x).le_opNorm _).trans
      (mul_le_mul (f.norm_coe_le_norm x) (g.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg f))
  have hsemi : (nnHolderNorm β h : ℝ) ≤
      ‖f‖ * (nnHolderNorm β g : ℝ) + (nnHolderNorm β f : ℝ) * ‖g‖ := by
    exact_mod_cast compactHolder_clm_apply_seminorm_bound β f g hf hg
  unfold costaScaledHolderSize
  refine (add_le_add hn (mul_le_mul_of_nonneg_left hsemi (by positivity))).trans ?_
  nlinarith [show 0 ≤ δ ^ (β : ℝ) * (nnHolderNorm β f : ℝ) *
    (δ ^ (β : ℝ) * (nnHolderNorm β g : ℝ)) by positivity]

end Product

include hr in
theorem costaBoundaryHessian_scaled_contraction
    (T P : C(CostaPhysicalHoleBoundary s,ℂ)) (hT : MemHolder α T) (hP : MemHolder α P) :
    let J : C(CostaPhysicalHoleBoundary s,ℝ) :=
      ⟨fun q => B q (T q) (P q), ((B).continuous.clm_apply T.continuous).clm_apply P.continuous⟩
    MemHolder α J ∧
    s * costaScaledHolderSize s α J ≤ (2 + 2 * (8 * Real.pi) ^ (α : ℝ)) * ‖u‖ *
      costaScaledHolderSize s α T * costaScaledHolderSize s α P := by
  intro J
  let A : C(CostaPhysicalHoleBoundary s,ℂ →L[ℝ] ℝ) :=
    ⟨fun q => B q (T q), (B).continuous.clm_apply T.continuous⟩
  have hB := costaWeightedSourceBoundaryHessian_memHolder H s hs α u
  have hA : MemHolder α A := compactHolder_clm_apply_memHolder α B T hB hT
  refine ⟨compactHolder_clm_apply_memHolder α A P hA hP,?_⟩
  have hn := costaBoundaryHessian_scaled_norm H s hs hr α u
  rw [Real.rpow_add hs,Real.rpow_one,mul_assoc,← mul_add] at hn
  have hT0 : 0 ≤ costaScaledHolderSize s α T := by unfold costaScaledHolderSize; positivity
  have hP0 : 0 ≤ costaScaledHolderSize s α P := by unfold costaScaledHolderSize; positivity
  calc
    _ ≤ s * (costaScaledHolderSize s α A * costaScaledHolderSize s α P) :=
      mul_le_mul_of_nonneg_left (costaScaledHolderSize_apply s hs α A P hA hP) hs.le
    _ ≤ s * (costaScaledHolderSize s α B * costaScaledHolderSize s α T *
          costaScaledHolderSize s α P) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (costaScaledHolderSize_apply s hs α B T hB hT) hP0) hs.le
    _ ≤ _ := by
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn hT0) hP0

end SteklovLean.Costa
