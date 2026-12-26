module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import SteklovLean.Costa.VariableTimeImmersion

@[expose] public section

/-! Transport of the velocity and tangent under an autonomous flow. -/
noncomputable section
namespace SteklovLean.Costa

/-- The differential of an autonomous flow transports its velocity. -/
theorem flow_jointDifferential_velocity
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (φ : A × ℝ → A) (x : A) (t : ℝ) (w : A)
    (hzero : ∀ y, φ (y, 0) = y)
    (hadd : ∀ s, φ (x, s + t) = φ (φ (x, s), t))
    (hw : HasDerivAt (fun s => φ (x, s)) w 0)
    (L : A × ℝ →L[ℝ] A) (hL : HasFDerivAt φ L (x, t))
    (M : A →L[ℝ] A) (hM : HasFDerivAt (fun y => φ (y, t)) M x) :
    L (0, 1) = M w := by
  have hleft : HasDerivAt (fun s : ℝ => φ (x, s + t)) (L (0, 1)) 0 := by
    have hline : HasDerivAt (fun s : ℝ => (x, s + t)) (0, 1) 0 :=
      (hasDerivAt_const 0 x).prodMk ((hasDerivAt_id 0).add_const t)
    have hL' : HasFDerivAt φ L ((fun s : ℝ => (x, s + t)) 0) := by simpa using hL
    exact hL'.comp_hasDerivAt 0 hline
  have hright : HasDerivAt (fun s : ℝ => φ (φ (x, s), t)) (M w) 0 := by
    have hM' : HasFDerivAt (fun y => φ (y, t)) M (φ (x, 0)) := by
      simpa only [hzero] using hM
    exact hM'.comp_hasDerivAt 0 hw
  have heq : (fun s : ℝ => φ (x, s + t)) = (fun s => φ (φ (x, s), t)) := funext hadd
  rw [heq] at hleft
  exact hleft.unique hright

/-- The fixed-time differential of a differentiable flow is injective
when its inverse time map is differentiable at the image. -/
theorem flow_fixedTime_differential_injective
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (φ : ℝ → A → A) (x : A) (t : ℝ)
    (_hzero : ∀ y, φ 0 y = y) (hundo : ∀ y, φ (-t) (φ t y) = y)
    (M N : A →L[ℝ] A) (hM : HasFDerivAt (φ t) M x)
    (hN : HasFDerivAt (φ (-t)) N (φ t x)) : Function.Injective M := by
  have hcomp := hN.comp x hM
  have heq : φ (-t) ∘ φ t = id := funext hundo
  rw [heq] at hcomp
  have hNM : N.comp M = ContinuousLinearMap.id ℝ A :=
    hcomp.unique (hasFDerivAt_id x)
  intro v w hvw
  have hh := congrArg (fun D : A →L[ℝ] A => D v) hNM
  have hh' := congrArg (fun D : A →L[ℝ] A => D w) hNM
  change N (M v) = v at hh
  change N (M w) = w at hh'
  rw [hvw] at hh
  exact hh.symm.trans hh'

/-- Joint differentiation of an autonomous flow splits into the
fixed-time differential and the transported velocity. -/
theorem flow_jointDifferential_split
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (φ : A × ℝ → A) (x : A) (t : ℝ) (w : A)
    (hzero : ∀ y, φ (y, 0) = y)
    (hadd : ∀ s, φ (x, s + t) = φ (φ (x, s), t))
    (hw : HasDerivAt (fun s => φ (x, s)) w 0)
    (L : A × ℝ →L[ℝ] A) (hL : HasFDerivAt φ L (x, t))
    (M : A →L[ℝ] A) (hM : HasFDerivAt (fun y => φ (y, t)) M x) :
    ∀ v s, L (v, s) = M (v + s • w) := by
  have hv : L (0, 1) = M w := flow_jointDifferential_velocity φ x t w hzero hadd hw L hL M hM
  have hi : ∀ v, L (v, 0) = M v := by
    have hline : HasFDerivAt (fun y : A => (y, t))
        ((ContinuousLinearMap.id ℝ A).prod 0) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have hh := (hL.comp x hline).unique hM
    intro v
    exact congrArg (fun N : A →L[ℝ] A => N v) hh
  intro v s
  have he : (v, s) = (v, 0) + s • ((0, 1) : A × ℝ) := by
    ext <;> simp
  rw [he, map_add, map_smul, hi, hv, ← map_smul, ← map_add]


/-- A differentiable autonomous flow preserves immersion under variable
time when its initial velocity is transverse. -/
theorem flow_variableTime_injective
    {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (φ : A × ℝ → A) (x w : A) (t : ℝ)
    (hzero : ∀ y, φ (y, 0) = y)
    (hadd : ∀ y s r, φ (φ (y, s), r) = φ (y, s + r))
    (hw : HasDerivAt (fun s => φ (x, s)) w 0)
    (L : A × ℝ →L[ℝ] A) (hL : HasFDerivAt φ L (x, t))
    (N : A × ℝ →L[ℝ] A) (hN : HasFDerivAt φ N (φ (x, t), -t))
    (Dx : E →L[ℝ] A) (Dτ : E →L[ℝ] ℝ)
    (hx : Function.Injective Dx)
    (ell : A →L[ℝ] ℝ) (hell : ∀ v, ell (Dx v) = 0) (hw' : ell w ≠ 0) :
    Function.Injective (L.comp (Dx.prod Dτ)) := by
  let M := L.comp ((ContinuousLinearMap.id ℝ A).prod 0)
  let N' := N.comp ((ContinuousLinearMap.id ℝ A).prod 0)
  have hM : HasFDerivAt (fun y => φ (y, t)) M x :=
    hL.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
  have hN' : HasFDerivAt (fun y => φ (y, -t)) N' (φ (x, t)) :=
    hN.comp (φ (x, t)) ((hasFDerivAt_id _).prodMk (hasFDerivAt_const (-t) _))
  have hu : ∀ y, φ (φ (y, t), -t) = y := by
    intro y
    rw [hadd, add_neg_cancel, hzero]
  have hMi : Function.Injective M := by
    have hi := flow_fixedTime_differential_injective
      (fun r y => φ (y, r)) x t hzero hu M N' hM hN'
    exact hi
  have hsplit := flow_jointDifferential_split φ x t w hzero
    (fun s => (hadd x s t).symm) hw L hL M hM
  exact variableTime_differential_injective Dx Dτ L M w hsplit hMi
    (variableTime_transverse_of_covector Dx hx w ell hell hw')


end SteklovLean.Costa
