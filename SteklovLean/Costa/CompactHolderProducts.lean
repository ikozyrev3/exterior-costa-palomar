module

public import SteklovLean.Costa.CompactHolderBanach

@[expose] public section

/-! Quantitative Holder control of covector evaluation on compact carriers,
and its continuous-bilinear and scalar multiplication consequences. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace SteklovLean.Costa
open scoped Topology NNReal

section Generic
variable {X E F G : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

local instance compactHolderProductOperatorNormedAddCommGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance compactHolderProductOperatorNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance

lemma compactHolder_clm_apply_holderWith (α : ℝ≥0)
    (f : C(X, E →L[ℝ] F)) (u : C(X, E)) (hf : MemHolder α f) (hu : MemHolder α u) :
    HolderWith (‖f‖₊ * nnHolderNorm α u + nnHolderNorm α f * ‖u‖₊) α (fun x => f x (u x)) := by
  apply compactHolderWith_of_dist_bound
  intro x y
  have hU : ‖u x - u y‖ ≤ (nnHolderNorm α u : ℝ) * dist x y ^ (α : ℝ) := by
    simpa only [dist_eq_norm] using hu.holderWith.dist_le x y
  have hF : ‖f x - f y‖ ≤ (nnHolderNorm α f : ℝ) * dist x y ^ (α : ℝ) := by
    simpa only [dist_eq_norm] using hf.holderWith.dist_le x y
  have heq : f x (u x) - f y (u y) = f x (u x - u y) + (f x - f y) (u y) := by
    simp only [map_sub, sub_apply]
    abel
  rw [dist_eq_norm, heq]
  calc
    _ ≤ ‖f x (u x - u y)‖ + ‖(f x - f y) (u y)‖ := norm_add_le _ _
    _ ≤ ‖f x‖ * ‖u x - u y‖ + ‖f x - f y‖ * ‖u y‖ :=
      add_le_add ((f x).le_opNorm _) ((f x - f y).le_opNorm _)
    _ ≤ ‖f‖ * ((nnHolderNorm α u : ℝ) * dist x y ^ (α : ℝ)) +
        ((nnHolderNorm α f : ℝ) * dist x y ^ (α : ℝ)) * ‖u‖ :=
      add_le_add (mul_le_mul (f.norm_coe_le_norm x) hU (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul hF (u.norm_coe_le_norm y) (norm_nonneg _)
          (mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg dist_nonneg _)))
    _ = _ := by simp only [NNReal.coe_add, NNReal.coe_mul, coe_nnnorm]; ring

lemma compactHolder_clm_apply_memHolder (α : ℝ≥0)
    (f : C(X, E →L[ℝ] F)) (u : C(X, E)) (hf : MemHolder α f) (hu : MemHolder α u) :
    MemHolder α (fun x => f x (u x)) :=
  (compactHolder_clm_apply_holderWith α f u hf hu).memHolder

lemma compactHolder_clm_apply_seminorm_bound (α : ℝ≥0)
    (f : C(X, E →L[ℝ] F)) (u : C(X, E)) (hf : MemHolder α f) (hu : MemHolder α u) :
    nnHolderNorm α (fun x => f x (u x)) ≤ ‖f‖₊ * nnHolderNorm α u + nnHolderNorm α f * ‖u‖₊ :=
  (compactHolder_clm_apply_holderWith α f u hf hu).nnholderNorm_le

lemma compactHolder_bilinear_memHolder (α : ℝ≥0)
    (B : E →L[ℝ] F →L[ℝ] G) (f : C(X, E)) (u : C(X, F))
    (hf : MemHolder α f) (hu : MemHolder α u) : MemHolder α (fun x => B (f x) (u x)) := by
  let b : C(X, F →L[ℝ] G) := ⟨fun x => B (f x), B.continuous.comp f.continuous⟩
  have hb : MemHolder α b := by
    have he := hf.comp B.lipschitzWith.holderWith.memHolder
    rw [one_mul] at he
    exact he
  exact compactHolder_clm_apply_memHolder α b u hb hu

end Generic

lemma compactHolder_mul_memHolder {X : Type*} [MetricSpace X] [CompactSpace X]
    (α : ℝ≥0) (f g : C(X, ℝ)) (hf : MemHolder α f) (hg : MemHolder α g) :
    MemHolder α (fun x => f x * g x) :=
  compactHolder_bilinear_memHolder α (ContinuousLinearMap.mul ℝ ℝ) f g hf hg


end SteklovLean.Costa
