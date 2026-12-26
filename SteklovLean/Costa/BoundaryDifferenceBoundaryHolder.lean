module

public import SteklovLean.Costa.BoundaryDifferenceHolderDomain
public import SteklovLean.Costa.BoundaryDifferenceSchauder
public import SteklovLean.Costa.BoundaryDifferenceSup
public import SteklovLean.Costa.BoundaryTraceDerivative

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric

/-- Exact derivative field of the tangentially differenced Robin datum. -/
def costaGTTangentialDifferenceBoundaryDerivative
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K) (h x : ℝ) : ℝ :=
  costaGTBoundaryDifference h P.boundaryDerivative x -
    (costaGTBoundaryDifference h (deriv P.beta1) x * P.solutionGradient (x+h,0) (1,0) +
      costaGTBoundaryDifference h P.beta1 x * P.solutionHessian (x+h,0) ![(1,0),(1,0)]) -
    (costaGTBoundaryDifference h (deriv P.beta2) x * P.solutionGradient (x+h,0) (0,1) +
      costaGTBoundaryDifference h P.beta2 x * P.solutionHessian (x+h,0) ![(1,0),(0,1)])

/-- The actual differentiated Robin datum has uniform supremum and Hölder
bounds when the displayed coefficient derivatives and shifted jets do. -/
theorem costaGTTangentialDifferenceBoundaryDerivative_uniform
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (M L N T h : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hh : h ≠ 0) (hs : |h| ≤ 1/256)
    (hc : ∀ b ∈ [P.beta1,P.beta2],
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ b z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ (deriv b) z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv b z‖ ≤ M) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv (deriv b) z‖ ≤ M) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv b x) (deriv b y) ≤ L * dist x y ^ (K.alpha : ℝ)) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv (deriv b) x) (deriv (deriv b) y) ≤ L * dist x y ^ (K.alpha : ℝ)))
    (hd : (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ P.boundaryDerivative z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv P.boundaryDerivative z‖ ≤ M) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv P.boundaryDerivative x) (deriv P.boundaryDerivative y) ≤ L * dist x y ^ (K.alpha : ℝ)))
    (hj : ∀ f ∈ [
      (fun x => P.solutionGradient (x+h,0) (1,0)),
      (fun x => P.solutionGradient (x+h,0) (0,1)),
      (fun x => P.solutionHessian (x+h,0) ![(1,0),(1,0)]),
      (fun x => P.solutionHessian (x+h,0) ![(1,0),(0,1)])],
      costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) K.alpha N T f) :
    (∀ x ∈ Icc (-(1/128:ℝ)) (1/128),
      HasDerivAt (costaGTTangentialDifferenceBoundarySource K P h)
        (costaGTTangentialDifferenceBoundaryDerivative K P h x) x) ∧
    costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) K.alpha (M+4*(M*N))
      (L+4*(M*T+N*L)) (costaGTTangentialDifferenceBoundaryDerivative K P h) := by
  have hs' : |h| ≤ (1/128:ℝ) := hs.trans (by norm_num)
  have hsub : Icc (-(1/128:ℝ)) (1/128) ⊆ Icc (-(1/64:ℝ)) (1/64) := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hrestrict {f : ℝ → ℝ} {a b : ℝ}
      (hf : costaGTRealHolderBound (Icc (-(1/64:ℝ)) (1/64)) K.alpha a b f) :
      costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) K.alpha a b f :=
    ⟨fun x hx => hf.1 x (hsub hx), fun x hx y hy => hf.2 x (hsub hx) y (hsub hy)⟩
  have q (b : ℝ → ℝ) (hb : b ∈ [P.beta1,P.beta2]) :
      costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) K.alpha M L (costaGTBoundaryDifference h b) ∧
      costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) K.alpha M L (costaGTBoundaryDifference h (deriv b)) := by
    rcases hc b hb with ⟨hb0,hb1,hm1,hm2,hl1,hl2⟩
    obtain ⟨h1,h2,h3,h4⟩ := costaGTBoundaryCoefficient_differences_uniform b M M L L K.alpha h hh hs' hb0 hb1 hm1 hm2 hl1 hl2
    exact ⟨hrestrict ⟨h1,h3⟩,hrestrict ⟨h2,h4⟩⟩
  have q1 := q P.beta1 (by simp)
  have q2 := q P.beta2 (by simp)
  have qd : costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) K.alpha M L
      (costaGTBoundaryDifference h P.boundaryDerivative) :=
    hrestrict ⟨costaGTBoundaryDerivative_difference_norm_le K P M h hh hs' hd.1 hd.2.1,
      costaGTBoundaryDerivative_difference_holder K P L K.alpha h hh hs' hd.1 hd.2.2⟩
  have j1 := hj (fun x => P.solutionGradient (x+h,0) (1,0)) (by simp)
  have j2 := hj (fun x => P.solutionGradient (x+h,0) (0,1)) (by simp)
  have j3 := hj (fun x => P.solutionHessian (x+h,0) ![(1,0),(1,0)]) (by simp)
  have j4 := hj (fun x => P.solutionHessian (x+h,0) ![(1,0),(0,1)]) (by simp)
  have p1 := costaGTRealHolderBound_mul hM hN q1.2 j1
  have p2 := costaGTRealHolderBound_mul hM hN q1.1 j3
  have p3 := costaGTRealHolderBound_mul hM hN q2.2 j2
  have p4 := costaGTRealHolderBound_mul hM hN q2.1 j4
  constructor
  · intro x hx
    have hh' := abs_le.mp hs'
    have hx0 : x ∈ Ioo (-(1/32:ℝ)) (1/32) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hx1 : x+h ∈ Ioo (-(1/32:ℝ)) (1/32) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    exact costaGTTangentialDifferenceBoundarySource_inner_traced_formula K P h x hs' (hsub hx)
      ((hc P.beta1 (by simp)).1 x hx0) ((hc P.beta1 (by simp)).1 (x+h) hx1)
      ((hc P.beta2 (by simp)).1 x hx0) ((hc P.beta2 (by simp)).1 (x+h) hx1)
  · have he := costaGTRealHolderBound_sub (costaGTRealHolderBound_sub qd
      (costaGTRealHolderBound_add p1 p2)) (costaGTRealHolderBound_add p3 p4)
    convert he using 1 <;> try { ring } <;> rfl

/-- Restriction to the horizontal boundary preserves the same real Hölder bounds. -/
theorem costaGTQuarterHolder_restrict_boundary
    (α M L : ℝ) (f : CostaGTPlane → ℝ)
    (hf : costaGTRealHolderBound costaGTQuarterHalfSquare α M L f) :
    costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) α M L (fun x => f (x,0)) := by
  have hmem (x : ℝ) (hx : x ∈ Icc (-(1/128:ℝ)) (1/128)) :
      (x,0) ∈ costaGTQuarterHalfSquare := by
    exact ⟨hx,⟨by norm_num,le_rfl⟩⟩
  constructor
  · intro x hx
    exact hf.1 (x,0) (hmem x hx)
  · intro x hx y hy
    simpa [Prod.dist_eq] using hf.2 (x,0) (hmem x hx) (y,0) (hmem y hy)


end SteklovLean.Costa
