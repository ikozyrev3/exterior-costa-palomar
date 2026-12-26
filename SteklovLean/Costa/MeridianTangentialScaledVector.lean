module

public import SteklovLean.Costa.MeridianDifferentiatedRobinHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- The twice-scaled oblique component is smooth at every point of the
standard closed boundary segment when the original component is smooth there. -/
theorem costaGTTwiceScaledBeta_smooth
    (β : ℝ → ℝ) (hβ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ β x) :
    ∀ x ∈ costaGTBoundaryInterval,
      ContDiffAt ℝ ∞ (costaGTScaledBeta1 (1/4) (costaGTScaledBeta1 (1/4) β)) x := by
  intro x hx
  have hy : (1/16:ℝ)*x ∈ costaGTBoundaryInterval := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have ht : ContDiffAt ℝ ∞ (fun t : ℝ => (1/16:ℝ)*t) x := by fun_prop
  have hh : ContDiffAt ℝ ∞ (fun t => (16:ℝ)*β ((1/16:ℝ)*t)) x :=
    contDiffAt_const.mul ((hβ ((1/16:ℝ)*x) hy).comp x ht)
  convert hh using 1
  funext t
  simp only [costaGTScaledBeta1]
  have he : (1/4:ℝ)*((1/4:ℝ)*t) = (1/16:ℝ)*t := by ring
  rw [he]
  ring

/-- First and second derivatives of the twice-scaled component have finite
Hölder bounds on the closed inner segment, for every exponent at most one. -/
theorem costaGTTwiceScaledBeta_derivatives_holder
    (α : ℝ≥0) (hα : α ≤ 1) (β : ℝ → ℝ)
    (hβ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ β x) :
    let b := costaGTScaledBeta1 (1/4) (costaGTScaledBeta1 (1/4) β)
    ∃ M₁ L₁ M₂ L₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ L₁ ∧ 0 ≤ M₂ ∧ 0 ≤ L₂ ∧
      costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) α M₁ L₁ (deriv b) ∧
      costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) α M₂ L₂ (deriv (deriv b)) := by
  intro b
  have hsub : Icc (-(1/128:ℝ)) (1/128) ⊆ costaGTBoundaryInterval := by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hs (x : ℝ) (hx : x ∈ Icc (-(1/128:ℝ)) (1/128)) : ContDiffAt ℝ ∞ b x :=
    costaGTTwiceScaledBeta_smooth β hβ x (hsub hx)
  have hfirst (x : ℝ) (hx : x ∈ Icc (-(1/128:ℝ)) (1/128)) :
      ContDiffAt ℝ 1 (deriv b) x := (hs x hx).derivWithin (m := 1) (by simp)
  have hsecond (x : ℝ) (hx : x ∈ Icc (-(1/128:ℝ)) (1/128)) :
      ContDiffAt ℝ 1 (deriv (deriv b)) x :=
    ((hs x hx).derivWithin (m := 2) (by simp)).derivWithin (m := 1) (by norm_num)
  have hfirstHolder := costaGTBoundary_small_smooth_holder α hα (deriv b) hfirst
  have hsecondHolder := costaGTBoundary_small_smooth_holder α hα (deriv (deriv b)) hsecond
  obtain ⟨M₁,L₁,hM₁,hL₁,hfirst'⟩ := hfirstHolder
  obtain ⟨M₂,L₂,hM₂,hL₂,hsecond'⟩ := hsecondHolder
  exact ⟨M₁,L₁,M₂,L₂,hM₁,hL₁,hM₂,hL₂,hfirst',hsecond'⟩


/-- The vector of an assembled twice-scaled problem inherits smoothness and
Hölder bounds for both first and second tangential derivatives. -/
theorem costaGTTwiceScaledProblem_vector_regular
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (R : CostaGTFlatObliqueProblem (costaGTQuarterControls (costaGTQuarterControls K)))
    (hβ : ∀ x ∈ costaGTBoundaryInterval,
      ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x)
    (hR1 : R.beta1 = costaGTScaledBeta1 (1/4) (costaGTScaledBeta1 (1/4) P.beta1))
    (hR2 : R.beta2 = costaGTScaledBeta2 (1/4) (costaGTScaledBeta2 (1/4) P.beta2)) :
    (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ R.beta1 x ∧ ContDiffAt ℝ ∞ R.beta2 x) ∧
    (∀ b ∈ [R.beta1,R.beta2], ∃ M₁ L₁ M₂ L₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ L₁ ∧ 0 ≤ M₂ ∧ 0 ≤ L₂ ∧
      costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) K.alpha M₁ L₁ (deriv b) ∧
      costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) K.alpha M₂ L₂ (deriv (deriv b))) := by
  have hs1 := costaGTTwiceScaledBeta_smooth P.beta1 (fun x hx => (hβ x hx).1)
  have hs2 := costaGTTwiceScaledBeta_smooth P.beta2 (fun x hx => (hβ x hx).2)
  have hh1 := costaGTTwiceScaledBeta_derivatives_holder K.alpha K.alpha_lt_one.le P.beta1
    (fun x hx => (hβ x hx).1)
  have hh2 := costaGTTwiceScaledBeta_derivatives_holder K.alpha K.alpha_lt_one.le P.beta2
    (fun x hx => (hβ x hx).2)
  constructor
  · intro x hx
    rw [hR1,hR2]
    exact ⟨hs1 x hx,hs2 x hx⟩
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · rw [hR1]
      exact hh1
    · rw [hR2]
      exact hh2

end SteklovLean.Costa
