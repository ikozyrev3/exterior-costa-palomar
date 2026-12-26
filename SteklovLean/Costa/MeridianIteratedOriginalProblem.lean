module

public import SteklovLean.Costa.MeridianFiveScaledGain
public import SteklovLean.Costa.MeridianRescaledOriginalProblem
public import SteklovLean.Costa.MeridianTangentialScaledVector

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- Repeatedly shrink the original problem. No high-order jet on an intermediate
chart is needed to construct the next one. -/
theorem costaGT_iteratedOriginalProblem (m : ℕ)
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (B : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K P B B)
    (hβ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x ∧
      ContDiffAt ℝ ∞ P.boundaryDerivative x)
    (C : ℝ≥0)
    (hf : ContDiffOn ℝ 2 (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 2
      (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    let r := (1/16:ℝ)^m
    ∃ Kq : CostaGTFlatObliqueControls, ∃ Q : CostaGTFlatObliqueProblem Kq,
      Kq.alpha = K.alpha ∧ Q.b1 = 0 ∧ Q.b2 = 0 ∧ Q.c = 0 ∧
      CostaGTBoundaryVectorFirstOrderControls Kq Q B B ∧
      (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ Q.beta1 x ∧ ContDiffAt ℝ ∞ Q.beta2 x ∧
        ContDiffAt ℝ ∞ Q.boundaryDerivative x) ∧
      Q.a11 = P.a11 ∘ d^[2*m] ∧ Q.a12 = P.a12 ∘ d^[2*m] ∧ Q.a22 = P.a22 ∘ d^[2*m] ∧
      Q.solution = P.solution ∘ d^[2*m] ∧
      (∀ z ∈ costaGTOuterHalfSquare, ∀ w : CostaGTPlane,
        Q.solutionGradient z w = r * P.solutionGradient (d^[2*m] z) w) ∧
      Q.source = (fun z => r^2 * P.source (d^[2*m] z)) := by
  intro d
  induction m with
  | zero =>
    refine ⟨K,P,rfl,hb1,hb2,hc,hP,hβ,rfl,rfl,rfl,rfl,?_,?_⟩ <;> simp
  | succ m ih =>
    obtain ⟨Kq,Q,hα,h1,h2,h3,hctrl,hsm,ha,hb,hc',hsol,hgrad,hsrc⟩ := ih
    obtain ⟨hf',C',hH'⟩ := costaGTQuarter_iterate_CnHolder (2*m) 2 K.alpha C
      (fun q => P.solution (d q)) hf hH
    have he : (fun q => Q.solution (d q)) = (fun q => P.solution (d q)) ∘ d^[2*m] := by
      rw [hsol]
      funext q
      exact congrArg P.solution ((Function.iterate_succ_apply d (2*m) q).symm.trans
        (Function.iterate_succ_apply' d (2*m) q))
    obtain ⟨R,ra,rb,rc,r1,r2,r3,rβ1,rβ2,rsol,rgrad,_,rsrc,_,rbd,rctrl⟩ :=
      costaGTTwiceQuarter_rescale_original_problem Kq Q h1 h2 h3 B B hctrl C'
        (by rw [he]; simpa [d] using hf') (by rw [he,hα]; exact hH')
    have rβ := (costaGTTwiceScaledProblem_vector_regular Kq Q R
      (fun x hx => ⟨(hsm x hx).1,(hsm x hx).2.1⟩) rβ1 rβ2).1
    refine ⟨_,R,hα,r1,r2,r3,rctrl,?_,?_,?_,?_,?_,?_,?_⟩
    · intro x hx
      refine ⟨(rβ x hx).1,(rβ x hx).2,?_⟩
      have hy : (1/16:ℝ)*x ∈ costaGTBoundaryInterval := by
        change x ∈ Icc (-(1/32:ℝ)) (1/32) at hx
        change (1/16:ℝ)*x ∈ Icc (-(1/32:ℝ)) (1/32)
        constructor <;> linarith [hx.1,hx.2]
      rw [rbd]
      exact contDiffAt_const.mul ((hsm _ hy).2.2.comp x (contDiffAt_const.mul contDiffAt_id))
    · rw [ra,ha,Nat.mul_succ]; rfl
    · rw [rb,hb,Nat.mul_succ]; rfl
    · rw [rc,hc',Nat.mul_succ]; rfl
    · rw [rsol,hsol,Nat.mul_succ]; rfl
    · intro z hz w
      have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
        costaGTQuarterHalfSquare_subset_inner.trans
          (fun q hq => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hq).1)
      have hy := hsub (costaGTQuarterDilation_outer_to_quarter (hsub (costaGTQuarterDilation_outer_to_quarter hz)))
      rw [rgrad z hz,hgrad _ hy,Nat.mul_succ,pow_succ']
      rw [mul_assoc]
      rfl
    · rw [rsrc,hsrc,Nat.mul_succ,pow_succ' (1/16:ℝ) m]
      funext z
      change (1/256:ℝ) * (((1/16:ℝ)^m)^2 * P.source (d^[2*m] (d (d z)))) =
        ((1/16:ℝ)*(1/16:ℝ)^m)^2 * P.source (d^[2*m] (d (d z)))
      ring

end SteklovLean.Costa
