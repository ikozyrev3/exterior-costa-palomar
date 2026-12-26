module

public import SteklovLean.Costa.ActualGTRobinPhysicalCurve

@[expose] public section

/-! The article's global boundary curve discharges the compatibility premise
needed to express its half-open arclength measure as an actual-curve
pushforward over the open period. -/

noncomputable section
set_option linter.style.haveILetI false
namespace SteklovLean.Costa

open MeasureTheory Set
open scoped ContDiff Topology ENNReal

/-- On a full-period article parametrization, the open interval covers the
actual boundary except for the single seam point. This records the image
statement separately from the measure-zero argument, so later chart gluing
can restrict each local transport to genuine chart sources. -/
theorem costaPhysicalHoleFrontierCurve_image_openPeriod_eq_univ_diff_seam
    (p : ℝ) (hp : 0 < p)
    {ε : ℝ}
    (z : ℝ → ℂ)
    (hfront : ∀ t : ℝ,
      costaTorusProjection (z t) ∈ frontier (costaPhysicalHoleDomain ε))
    (e : AddCircle p ≃ₜ CostaPhysicalHoleBoundary ε)
    (heval : ∀ t : ℝ, t ∈ Ico 0 p →
      (e (t : AddCircle p)).val = costaTorusProjection (z t)) :
  let q := costaPhysicalHoleFrontierCurve ε z hfront
  q '' Ioo 0 p = (univ : Set (CostaPhysicalHoleBoundary ε)) \ {q 0} := by
  letI : Fact (0 < p) := ⟨hp⟩
  let q := costaPhysicalHoleFrontierCurve ε z hfront
  let seam := e (0 : AddCircle p)
  have hqeq : ∀ t ∈ Ico 0 p, q t = e (t : AddCircle p) := by
    intro t ht
    apply Subtype.ext
    exact (heval t ht).symm
  have hzero : q 0 = seam := by
    exact hqeq 0 ⟨le_rfl, hp⟩
  have hIcoZero : (0 : ℝ) ∈ Ico 0 p := ⟨le_rfl, hp⟩
  have hIcoZero' : (0 : ℝ) ∈ Ico 0 (0 + p) := by
    simpa only [zero_add] using hIcoZero
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨Set.mem_univ _, ?_⟩
    intro hqt
    have htIco : t ∈ Ico 0 p := ⟨le_of_lt ht.1, ht.2⟩
    have htIco' : t ∈ Ico 0 (0 + p) := by
      simpa only [zero_add] using htIco
    have het : e (t : AddCircle p) = e (0 : AddCircle p) := by
      apply Subtype.ext
      calc
        (e (t : AddCircle p)).val = (q t).val := heval t htIco
        _ = (q 0).val := congrArg Subtype.val hqt
        _ = seam.val := congrArg Subtype.val hzero
        _ = (e (0 : AddCircle p)).val := rfl
    have hcoe : (t : AddCircle p) = (0 : AddCircle p) := e.injective het
    have htEq : t = 0 :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico htIco' hIcoZero').mp hcoe
    exact (ne_of_gt ht.1) htEq
  · rintro ⟨_, hy⟩
    let t : ℝ := ((AddCircle.equivIco p 0 (e.symm y)).val)
    have htIco : t ∈ Ico 0 p := by
      simpa [t, zero_add] using (AddCircle.equivIco p 0 (e.symm y)).property
    have hrepr : (t : AddCircle p) = e.symm y := by
      change ((AddCircle.equivIco p 0 (e.symm y)).val : AddCircle p) = e.symm y
      exact AddCircle.coe_equivIco
    have hteq : t ≠ 0 := by
      intro hteq
      have hrepr0 : e.symm y = (0 : AddCircle p) := by
        calc
          e.symm y = (t : AddCircle p) := hrepr.symm
          _ = 0 := congrArg (fun s : ℝ => (s : AddCircle p)) hteq
      have hyseam : y = seam := by
        simpa [seam] using congrArg e hrepr0
      have hseamEq : y = q 0 := hyseam.trans hzero.symm
      exact hy (by simpa only [mem_singleton_iff] using hseamEq)
    have htpos : 0 < t := lt_of_le_of_ne htIco.1 (Ne.symm hteq)
    have htperiod : t ∈ Ioo 0 p := ⟨htpos, htIco.2⟩
    refine ⟨t, htperiod, ?_⟩
    calc
      q t = e (t : AddCircle p) := hqeq t ⟨htpos.le, htIco.2⟩
      _ = y := by rw [hrepr]; exact e.apply_symm_apply y


end SteklovLean.Costa
