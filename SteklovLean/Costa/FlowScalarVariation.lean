module

public import SteklovLean.Costa.FlowScalarCurvature

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Variation of the scalar trace at a conformal harmonic chart. The two
mixed accelerations enter through their sum M. -/
theorem flowGramNormal_trace_variation (n : V) (v w A M B : ℝ → V)
    (p q R S T : V) (g : ℝ)
    (hv : HasDerivAt v p 0) (hw : HasDerivAt w q 0)
    (hA : HasDerivAt A R 0) (hM : HasDerivAt M S 0) (hB : HasDerivAt B T 0)
    (ha : ⟪v 0,v 0⟫ = g) (hb : ⟪w 0,w 0⟫ = g) (hab : ⟪v 0,w 0⟫ = 0)
    (hna : ⟪v 0,n⟫ = 0) (hnb : ⟪w 0,n⟫ = 0) (hh : B 0 = -A 0) :
    HasDerivAt (fun t => ⟪flowGramNormal (v t) (w t) n,
      ⟪w t,w t⟫ • A t - ⟪v t,w t⟫ • M t + ⟪v t,v t⟫ • B t⟫)
      (g^2 * (g * ⟪n,R + T⟫ + 2 * (⟪w 0,q⟫ - ⟪v 0,p⟫) * ⟪n,A 0⟫ -
        (⟪v 0,q⟫ + ⟪p,w 0⟫) * ⟪n,M 0⟫)) 0 := by
  have dv := hv.differentiableAt
  have dw := hw.differentiableAt
  have dn := differentiableAt_const (𝕜 := ℝ) (x := (0 : ℝ)) n
  have dN : DifferentiableAt ℝ (fun t => flowGramNormal (v t) (w t) n) 0 := by
    unfold flowGramNormal
    simp only [sq]
    repeat' first | apply DifferentiableAt.sub | apply DifferentiableAt.smul | apply DifferentiableAt.mul | apply DifferentiableAt.inner ℝ | assumption
  have dF := (((hw.inner ℝ hw).smul hA).sub
    ((hv.inner ℝ hw).smul hM)).add ((hv.inner ℝ hv).smul hB)
  convert dN.hasDerivAt.inner ℝ dF using 1
  all_goals try rfl
  have hz : ((fun t => ⟪w t,w t⟫) • A - (fun t => ⟪v t,w t⟫) • M + (fun t => ⟪v t,v t⟫) • B) 0 = 0 := by
    change ⟪w 0,w 0⟫ • A 0 - ⟪v 0,w 0⟫ • M 0 + ⟪v 0,v 0⟫ • B 0 = 0
    rw [ha,hb,hab,hh,zero_smul,sub_zero,smul_neg,add_neg_cancel]
  rw [hz, inner_zero_right, add_zero]
  simp only [ha, hb, hab, hh, zero_smul, smul_neg]
  simp only [flowGramNormal, ha, hb, hab, hna, hnb, zero_pow (by decide : 2 ≠ 0),
    mul_zero, sub_zero, zero_smul, inner_add_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, inner_zero_right, inner_neg_right, real_inner_comm q (w 0), real_inner_comm p (v 0)]
  ring


end SteklovLean.Costa
