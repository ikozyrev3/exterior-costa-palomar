module

public import SteklovLean.Costa.WeierstrassPrimitive
public import SteklovLean.Costa.WeierstrassSquarePeriod

@[expose] public section

/-! Explicit periods for every actual C¹ lattice-ended path. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set MeasureTheory
open scoped Interval ComplexConjugate

lemma wpQuasiPeriod_one :
    wpQuasiPeriod ⟨1, squarePeriods.ω₁_mem_lattice⟩ = -Real.pi := by
  have hn (t : ℝ) : (t : ℂ) + I / 2 ∉ squareLattice := by
    apply not_mem_squareLattice_of_im_between <;> norm_num [Complex.div_im]
  have h := wp_path_integral_eq_quasiPeriod
    (a := (0 : ℝ)) (b := (1 : ℝ)) (γ := fun t : ℝ ↦ (t : ℂ) + I / 2)
    (γ' := fun _ ↦ (1 : ℂ))
    (fun t _ ↦ by convert! ((hasDerivAt_id t).ofReal_comp.add_const (I / 2)) using 1)
    continuousOn_const (fun t _ ↦ hn t)
    ⟨1, squarePeriods.ω₁_mem_lattice⟩ (by simp; ring)
  have he : (∫ t : ℝ in (0 : ℝ)..1, wp ((t : ℂ) + I / 2) * 1) =
      wpHorizontalPeriod (1 / 2) := by
    simp only [mul_one, wpHorizontalPeriod, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    congr 1
    funext t
    congr 1
    ring
  rw [he, wpHorizontalPeriod_half] at h
  exact h.symm

lemma wpQuasiPeriod_I :
    wpQuasiPeriod ⟨I, squarePeriods.ω₂_mem_lattice⟩ = Real.pi * I := by
  have hn (t : ℝ) : (t : ℂ) + I / 2 ∉ squareLattice := by
    apply not_mem_squareLattice_of_im_between <;> norm_num [Complex.div_im]
  have hr (t : ℝ) : I * ((t : ℂ) + I / 2) ∉ squareLattice := by
    intro h
    have hh := squareLattice.neg_mem (I_mul_mem_squareLattice h)
    simp only [← mul_assoc, I_mul_I, neg_one_mul, neg_neg] at hh
    exact hn t hh
  have h := wp_path_integral_eq_quasiPeriod
    (a := (0 : ℝ)) (b := (1 : ℝ)) (γ := fun t : ℝ ↦ I * ((t : ℂ) + I / 2))
    (γ' := fun _ ↦ I)
    (fun t _ ↦ by convert! (((hasDerivAt_id t).ofReal_comp.add_const (I / 2)).const_mul I) using 1; simp)
    continuousOn_const (fun t _ ↦ hr t)
    ⟨I, squarePeriods.ω₂_mem_lattice⟩ (by simp; ring)
  have he : (∫ t : ℝ in (0 : ℝ)..1, wp (I * ((t : ℂ) + I / 2)) * I) =
      -I * wpHorizontalPeriod (1 / 2) := by
    simp_rw [wp_I_mul]
    have hf : (fun t : ℝ ↦ -wp ((t : ℂ) + I / 2) * I) =
        fun t : ℝ ↦ -I * wp ((t : ℂ) + (1 / 2 : ℂ) * I) := by
      funext t
      rw [show I / 2 = (1 / 2 : ℂ) * I by ring]
      ring
    rw [hf, intervalIntegral.integral_const_mul]
    simp only [wpHorizontalPeriod, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [he, wpHorizontalPeriod_half] at h
  rw [← h]
  ring

lemma wpQuasiPeriod_value (l : squareLattice) :
    wpQuasiPeriod l = -(Real.pi : ℂ) * conj (l : ℂ) := by
  obtain ⟨m, n, he⟩ := PeriodPair.mem_lattice.mp l.property
  let e₁ : squareLattice := ⟨1, squarePeriods.ω₁_mem_lattice⟩
  let e₂ : squareLattice := ⟨I, squarePeriods.ω₂_mem_lattice⟩
  have hl : l = m • e₁ + n • e₂ := by
    apply Subtype.ext
    simpa [e₁, e₂, squarePeriods, zsmul_eq_mul] using he.symm
  change wpQuasiPeriodHom l = _
  rw [hl, map_add, map_zsmul, map_zsmul]
  change m • wpQuasiPeriod e₁ + n • wpQuasiPeriod e₂ = _
  rw [wpQuasiPeriod_one, wpQuasiPeriod_I]
  simp [e₁, e₂, zsmul_eq_mul]
  ring


end SteklovLean.Costa
