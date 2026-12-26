module

public import SteklovLean.Costa.CircleDerivativeCoefficients

@[expose] public section

/-! # Absolute Fourier summability from an actual C² periodic readout -/
noncomputable section
namespace SteklovLean.Costa
open Function AddCircle

lemma periodic_real_deriv {F : ℝ → ℂ} (hp : Periodic F 1) : Periodic (deriv F) 1 := by
  intro x
  have he : (fun y ↦ F (y + 1)) = F := funext hp
  have h := congrArg (fun g : ℝ → ℂ ↦ deriv g x) he
  simpa only [deriv_comp_add_const] using h

lemma periodic_liftIoc_circle_coe {F : ℝ → ℂ} (hp : Periodic F 1) (t : ℝ) :
    AddCircle.liftIoc 1 0 F (t : AddCircle (1 : ℝ)) = F t := by
  obtain ⟨x, hx, he⟩ := AddCircle.eq_coe_Ioc (t : AddCircle (1 : ℝ))
  rw [← he, AddCircle.liftIoc_coe_apply (by simpa using hx)]
  have hm : x - t ∈ AddSubgroup.zmultiples (1 : ℝ) := QuotientAddGroup.eq_iff_sub_mem.mp he
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
  have hxt : x = t + (k : ℝ) * 1 := by
    have h : (k : ℝ) * 1 = x - t := by simpa only [zsmul_eq_mul] using hk
    linarith
  rw [hxt]
  exact hp.int_mul k t

def periodicCircleReadout (F : ℝ → ℂ) (hp : Periodic F 1) (hc : Continuous F) :
    C(AddCircle (1 : ℝ), ℂ) :=
  ⟨AddCircle.liftIoc 1 0 F,
    AddCircle.liftIoc_zero_continuous (by simpa only [zero_add] using (hp 0).symm)
      hc.continuousOn⟩

lemma periodicCircleReadout_coe (F : ℝ → ℂ) (hp : Periodic F 1) (hc : Continuous F) (t : ℝ) :
    periodicCircleReadout F hp hc (t : AddCircle (1 : ℝ)) = F t :=
  periodic_liftIoc_circle_coe hp t

lemma summable_fourierCoeff_C2_circle (f : C(AddCircle (1 : ℝ), ℂ))
    (hf : ContDiff ℝ 2 (fun x : ℝ ↦ f (x : AddCircle (1 : ℝ)))) :
    Summable (fourierCoeff f) := by
  let F : ℝ → ℂ := fun x ↦ f (x : AddCircle (1 : ℝ))
  have hp : Periodic F 1 := by
    intro x
    change f ((x + 1 : ℝ) : AddCircle (1 : ℝ)) = f (x : AddCircle (1 : ℝ))
    rw [AddCircle.coe_add_period]
  have hF : ContDiff ℝ 2 F := hf
  have hdF : ContDiff ℝ 1 (deriv F) := hF.deriv'
  have hddF : ContDiff ℝ 0 (deriv (deriv F)) := hdF.deriv'
  let g := periodicCircleReadout (deriv F) (periodic_real_deriv hp) hdF.continuous
  let h := periodicCircleReadout (deriv (deriv F))
    (periodic_real_deriv (periodic_real_deriv hp)) hddF.continuous
  apply summable_fourierCoeff_of_two_circle_derivatives f g h
  · intro x
    change HasDerivAt F (g (x : AddCircle (1 : ℝ))) x
    rw [periodicCircleReadout_coe]
    exact (hF.differentiable (by norm_num) x).hasDerivAt
  · intro x
    have he : (fun t : ℝ ↦ g (t : AddCircle (1 : ℝ))) = deriv F := by
      funext t
      exact periodicCircleReadout_coe _ _ _ t
    rw [he]
    change HasDerivAt (deriv F) (h (x : AddCircle (1 : ℝ))) x
    rw [periodicCircleReadout_coe]
    exact (hdF.differentiable (by norm_num) x).hasDerivAt


end SteklovLean.Costa
