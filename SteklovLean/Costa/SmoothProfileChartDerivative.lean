module

public import SteklovLean.Costa.SmoothProfileUniformJet

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped ContDiff NNReal Topology
set_option maxHeartbeats 5000000

/-- First-order control of a smooth meridian profile along any scaled
boundary reading whose value and derivative have the stated Hölder bounds. -/
theorem costaSmoothProfile_scaledCurve_first_order
    (P : ℝ × ℂ → ℂ) (hP : ContDiff ℝ ∞ P) :
    ∃ A > 0, ∃ B : ℝ≥0, ∀ (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (S : Set ℝ) (α ρ M L T : ℝ),
    ∀ (hρ : 0 ≤ ρ) (hM : 0 ≤ M) (hL : 0 ≤ L) (hT : 0 ≤ T),
    ∀ (z dz : ℝ → ℂ),
    (∀ x ∈ S, z x ∈ closedBall (0:ℂ) 2) →
    (∀ x ∈ S, HasDerivAt z (dz x) x) →
    (∀ x ∈ S, ‖dz x‖ ≤ ρ*M) →
    (∀ x ∈ S, ∀ y ∈ S, ‖z x-z y‖ ≤ (ρ*L)*|x-y|^α) →
    (∀ x ∈ S, ∀ y ∈ S, ‖dz x-dz y‖ ≤ (ρ*T)*|x-y|^α) →
      let d : ℝ → ℂ := fun x => fderiv ℝ P (s,z x) (0,dz x)
      (∀ x ∈ S, HasDerivAt (fun x => P (s,z x)) (d x) x ∧ ‖d x‖ ≤ A*(ρ*M)) ∧
      ∀ x ∈ S, ∀ y ∈ S,
        ‖d x-d y‖ ≤ (A*(ρ*T)+(B:ℝ)*(ρ*L)*(ρ*M))*|x-y|^α := by
  obtain ⟨A,hA,B,hjet⟩ := costaSmoothProfile_uniform_first_jet P hP
  refine ⟨A,hA,B,?_⟩
  intro s hs S α ρ M L T hρ hM hL hT z dz hz hd hdb hzH hdH d
  constructor
  · intro x hx
    have hp := (hP.differentiable (by simp) (s,z x)).hasFDerivAt
    have hz' := (hasFDerivAt_const (𝕜 := ℝ) s x).prodMk (hd x hx).hasFDerivAt
    have hchain := (hp.comp x hz').hasDerivAt
    have hbound := (hjet s hs (z x) (hz x hx) (z x) (hz x hx)).2.1
    refine ⟨?_,?_⟩
    · simpa [d,Function.comp_def] using hchain
    · change ‖fderiv ℝ P (s,z x) (0,dz x)‖ ≤ _
      calc
        _ ≤ ‖fderiv ℝ P (s,z x)‖ * ‖(0,dz x)‖ := (fderiv ℝ P (s,z x)).le_opNorm _
        _ ≤ A*(ρ*M) := by
          simp only [Prod.norm_def,norm_zero,zero_le,norm_nonneg,max_eq_right]
          exact mul_le_mul hbound (hdb x hx) (norm_nonneg _) hA.le
  · intro x hx y hy
    let X := fderiv ℝ P (s,z x)
    let Y := fderiv ℝ P (s,z y)
    let a : ℝ × ℂ := (0,dz x)
    let b : ℝ × ℂ := (0,dz y)
    let R := |x-y|^α
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hY : ‖Y‖ ≤ A := (hjet s hs (z y) (hz y hy) (z y) (hz y hy)).2.1
    have hXY : ‖X-Y‖ ≤ (B:ℝ)*(ρ*L)*R := by
      have hh := (hjet s hs (z x) (hz x hx) (z y) (hz y hy)).2.2
      calc
        _ ≤ (B:ℝ)*‖z x-z y‖ := hh
        _ ≤ (B:ℝ)*((ρ*L)*R) := mul_le_mul_of_nonneg_left (hzH x hx y hy) B.coe_nonneg
        _ = _ := by ring
    have ha : ‖a‖ ≤ ρ*M := by simpa [a,Prod.norm_def] using hdb x hx
    have hab : ‖a-b‖ ≤ (ρ*T)*R := by simpa [a,b,Prod.norm_def] using hdH x hx y hy
    change ‖X a-Y b‖ ≤ _
    have heq : X a-Y b = (X-Y) a+Y (a-b) := by simp
    rw [heq]
    calc
      _ ≤ ‖(X-Y) a‖+‖Y (a-b)‖ := norm_add_le _ _
      _ ≤ ‖X-Y‖*‖a‖+‖Y‖*‖a-b‖ := add_le_add ((X-Y).le_opNorm a) (Y.le_opNorm (a-b))
      _ ≤ ((B:ℝ)*(ρ*L)*R)*(ρ*M)+A*((ρ*T)*R) := by
        exact add_le_add (mul_le_mul hXY ha (norm_nonneg _) (by positivity))
          (mul_le_mul hY hab (norm_nonneg _) hA.le)
      _ = _ := by ring

end SteklovLean.Costa
