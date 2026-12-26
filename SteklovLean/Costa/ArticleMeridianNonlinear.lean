module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import SteklovLean.Costa.ArticlePhysicalContraction

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold
open scoped Manifold ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace
attribute [local instance] weightedHoleTargetNormedAddCommGroup weightedHoleTargetNormedSpace
variable (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
  (t : CostaSmallParameter (costaUniformSequenceCutoff H))
local notation "X" => CostaUniformSequenceSource
local notation "W" => costaPhysicalHoleArticleWeightedTarget


local notation "Ω" => CostaPhysicalHoleCarrier

/-- The two local estimates used for the interior forcing, on the actual
closed carrier with the article's flat metric. -/
def CostaArticleLocalResidualBound (f : C(Ω t.val,ℝ)) (A : ℝ) : Prop :=
  let w := costaPhysicalHoleWeight H t.val
  (∀ x, w x * ‖f x‖ ≤ A) ∧
  ∀ p, ∀ x ∈ Metric.ball p (w p / (8 * Real.pi)),
    ∀ y ∈ Metric.ball p (w p / (8 * Real.pi)),
      w p ^ (1 + (α : ℝ)) * ‖f x - f y‖ ≤ A * dist x y ^ (α : ℝ)

lemma pairBound {f : C(Ω t.val,ℝ)} {A : ℝ}
    (h : CostaArticleLocalResidualBound H α t f A) :
    let w := costaPhysicalHoleWeight H t.val
    ∀ p : LocalWeightedHolderPairs (Ω t.val) (fun x => w x / (8 * Real.pi)),
      ‖localWeightedHolderDifference α (fun x => w x ^ (1 + (α : ℝ)))
        (fun x => w x / (8 * Real.pi)) f p‖ ≤ A := by
  intro w p
  have hw (x) : 0 ≤ w x ^ (1 + (α : ℝ)) :=
    Real.rpow_nonneg (costaPhysicalHoleWeight_pos H t.val t.property.1 x).le _
  rw [localWeightedHolderDifference_norm _ _ _ hw]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr p.property.1) _)).mpr
    (h.2 _ _ p.property.2.1 _ p.property.2.2)

lemma encode {f : C(Ω t.val,ℝ)} {A : ℝ} (ha : 0 ≤ A)
    (h : CostaArticleLocalResidualBound H α t f A)
    (hχ : ∀ a x, f (costaPhysicalHoleAction t.val a x) = costaArticleCharacter a * f x) :
    ∃ u : W H t.val t.property.1 α,
      costaPhysicalHoleHolderTargetToContinuous H t.val t.property.1 α u.val = f := by
  have hm := (LocalWeightedHolderMember_iff_bound α _ _ f).mpr ⟨A,ha,pairBound H α t h⟩
  have hr := costaPhysicalHoleArticleWeightedTarget_reading_range H t.val t.property.1 α
  exact (Set.ext_iff.mp hr f).mpr ⟨hm,hχ⟩

lemma readSize (u : W H t.val t.property.1 α) {A : ℝ} (ha : 0 ≤ A)
    (h : CostaArticleLocalResidualBound H α t
      (costaPhysicalHoleHolderTargetToContinuous H t.val t.property.1 α u.val) A) :
    costaPhysicalHoleHolderTargetSumSize H t.val α u.val ≤ 2*A := by
  have hu := (costaPhysicalHoleHolderTarget_norm_iff H t.val t.property.1 α u.val A ha).mpr
    ⟨h.1,pairBound H α t h⟩
  exact (costaPhysicalHoleHolderTargetSumSize_comparison H t.val α u.val).2.trans
    (mul_le_mul_of_nonneg_left hu (by norm_num))


/-- Construct the signed weighted residual using estimates only on the
small source ball. Outside that ball its value is immaterial. -/
theorem costaArticle_encode_local_residual (M c : ℝ) (hm : 0 < M) (hc : 0 < c)
    (R : X H α t → C(Ω t.val,ℝ)) (h0 : R 0 = 0) :
    let S := costaArticleXSize H α t
    (∀ u, S u ≤ c → ∀ a x, R u (costaPhysicalHoleAction t.val a x) =
      costaArticleCharacter a * R u x) →
    (∀ u v, S u ≤ c → S v ≤ c → CostaArticleLocalResidualBound H α t (R u - R v)
      (M * (S u + S v) * S (u-v))) →
    ∃ Q : X H α t → W H t.val t.property.1 α, Q 0 = 0 ∧
      (∀ u, S u ≤ c → costaPhysicalHoleHolderTargetToContinuous H t.val t.property.1 α (Q u).val = R u) ∧
      ∀ u v, S u ≤ c → S v ≤ c →
        costaPhysicalHoleHolderTargetSumSize H t.val α (Q u - Q v).val ≤
          2*M * (S u + S v) * S (u-v) := by
  intro S hs hd
  have pos (u : X H α t) : 0 ≤ S u := (norm_nonneg _).trans
    (costaPhysicalHoleWeightedArticleSize_comparison H t.val t.property.1 α u.val).1
  have hz : S 0 ≤ c := by
    have h := (costaPhysicalHoleWeightedArticleSize_comparison H t.val t.property.1 α 0).2
    have e := congrArg (fun r : ℝ => 4*r) (norm_zero (E := X H α t))
    exact h.trans ((e.trans (mul_zero _)).le.trans hc.le)
  have nn (u v : X H α t) : 0 ≤ M * (S u + S v) * S (u-v) :=
    mul_nonneg (mul_nonneg hm.le (add_nonneg (pos u) (pos v))) (pos _)
  let L := costaPhysicalHoleHolderTargetToContinuous H t.val t.property.1 α
  have lift (u : X H α t) : ∃ f : W H t.val t.property.1 α, S u ≤ c → L f.val = R u := by
    by_cases hu : S u ≤ c
    · have b := hd u 0 hu hz
      have e : R u - R 0 = R u := (congrArg (R u - ·) h0).trans (sub_zero _)
      have b' := (congrArg (fun f => CostaArticleLocalResidualBound H α t f
        (M * (S u + S 0) * S (u-0))) e).mp b
      have a := encode H α t (nn u 0) b' (hs u hu)
      exact ⟨a.choose,fun _ => a.choose_spec⟩
    · exact ⟨0,fun h => (hu h).elim⟩
  let Q := fun u => (lift u).choose
  have eq (u) (hu : S u ≤ c) : L (Q u).val = R u := (lift u).choose_spec hu
  refine ⟨Q,?_,eq,?_⟩
  · exact Subtype.ext (costaPhysicalHoleHolderTargetToContinuous_injective H t.val t.property.1 α
      ((eq 0 hz).trans (h0.trans (map_zero L).symm)))
  intro u v hu hv
  have h : L (Q u - Q v).val = R u - R v :=
    (map_sub L (Q u).val (Q v).val).trans (congrArg₂ (· - ·) (eq u hu) (eq v hv))
  have b := hd u v hu hv
  have hb := (congrArg (fun f => CostaArticleLocalResidualBound H α t f
    (M * (S u + S v) * S (u-v))) h).mpr b
  exact (readSize H α t (Q u - Q v) (nn u v) hb).trans_eq (by ring)


end SteklovLean.Costa
