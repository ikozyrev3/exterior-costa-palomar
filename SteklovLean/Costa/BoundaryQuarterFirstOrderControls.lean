module

public import SteklovLean.Costa.BoundaryQuarterCoefficient
public import SteklovLean.Costa.ExternalObliqueSchauderFirstOrder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped NNReal
set_option maxHeartbeats 6000000

/-- Quarter rescaling preserves the first-order boundary-vector controls.
The vector acquires a factor four, cancelled by the chain rule for its
first derivative. -/
theorem costaGTQuarter_boundary_firstOrderControls
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (Q : CostaGTFlatObliqueProblem (costaGTQuarterControls K)) (B H : ℝ≥0)
    (hP : CostaGTBoundaryVectorFirstOrderControls K P B H)
    (hβ1 : Q.beta1 = costaGTScaledBeta1 (1/4) P.beta1)
    (hβ2 : Q.beta2 = costaGTScaledBeta2 (1/4) P.beta2) :
    CostaGTBoundaryVectorFirstOrderControls (costaGTQuarterControls K) Q B H := by
  obtain ⟨d₁,d₂,hc₁,hc₂,hd₁,hd₂,hb₁,hb₂,hh₁,hh₂⟩ := hP
  have hmap (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) :
      (1/4:ℝ)*x ∈ costaGTBoundaryIntervalInterior := by
    have hx' := costaGTQuarterDilation_boundary_to_quarter hx
    change (1/4:ℝ)*x ∈ interior (Icc (-(1/32:ℝ)) (1/32))
    rw [interior_Icc]
    exact ⟨by linarith [hx'.1],by linarith [hx'.2]⟩
  have hmap' (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) :
      (1/4:ℝ)*x ∈ costaGTBoundaryInterval := interior_subset (hmap x hx)
  have hdist (x y : ℝ) : dist ((1/4:ℝ)*x) ((1/4:ℝ)*y) ≤ dist x y := by
    simp only [Real.dist_eq,← mul_sub,abs_mul]
    norm_num
    nlinarith [abs_nonneg (x-y)]
  have hholder (d : ℝ → ℝ) (hd : HolderOnWith H K.alpha d costaGTBoundaryInterval) :
      HolderOnWith H (costaGTQuarterControls K).alpha (fun x => d ((1/4:ℝ)*x))
        costaGTBoundaryInterval := by
    have hbound : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
        dist (d ((1/4:ℝ)*x)) (d ((1/4:ℝ)*y)) ≤ (H:ℝ) * dist x y ^ ((costaGTQuarterControls K).alpha : ℝ) := by
      intro x hx y hy
      have h := hd.dist_le (hmap' x hx) (hmap' y hy)
      have hp := Real.rpow_le_rpow (dist_nonneg (x := (1/4:ℝ)*x) (y := (1/4:ℝ)*y))
        (hdist x y) (NNReal.coe_nonneg K.alpha)
      have hc : ((costaGTQuarterControls K).alpha : ℝ) = (K.alpha : ℝ) := rfl
      rw [hc]
      exact h.trans (mul_le_mul_of_nonneg_left hp H.coe_nonneg)
    simpa using costaHolderOnWith_of_dist_bound costaGTBoundaryInterval
      (costaGTQuarterControls K).alpha (H:ℝ) (fun x => d ((1/4:ℝ)*x)) hbound
  have hH₁ := hholder d₁ hh₁
  have hH₂ := hholder d₂ hh₂
  refine ⟨fun x => d₁ ((1/4:ℝ)*x),fun x => d₂ ((1/4:ℝ)*x),
    hH₁.continuousOn (costaGTQuarterControls K).alpha_pos,
    hH₂.continuousOn (costaGTQuarterControls K).alpha_pos,?_ ,?_,?_,?_,hH₁,hH₂⟩
  · intro x hx
    have hp := hd₁ ((1/4:ℝ)*x) (hmap x (interior_subset hx))
    have hcomp := hp.comp x ((hasDerivAt_id x).const_mul (1/4:ℝ))
    rw [hβ1]
    have heq : costaGTScaledBeta1 (1/4) P.beta1 = fun t => (4:ℝ)*P.beta1 ((1/4:ℝ)*t) := by
      funext t; simp only [costaGTScaledBeta1]; ring
    rw [heq]
    convert hcomp.const_mul (4:ℝ) using 1 <;> norm_num <;> ring
  · intro x hx
    have hp := hd₂ ((1/4:ℝ)*x) (hmap x (interior_subset hx))
    have hcomp := hp.comp x ((hasDerivAt_id x).const_mul (1/4:ℝ))
    rw [hβ2]
    have heq : costaGTScaledBeta2 (1/4) P.beta2 = fun t => (4:ℝ)*P.beta2 ((1/4:ℝ)*t) := by
      funext t; simp only [costaGTScaledBeta2]; ring
    rw [heq]
    convert hcomp.const_mul (4:ℝ) using 1 <;> norm_num <;> ring
  · intro x hx
    exact hb₁ _ (hmap' x hx)
  · intro x hx
    exact hb₂ _ (hmap' x hx)

end SteklovLean.Costa
