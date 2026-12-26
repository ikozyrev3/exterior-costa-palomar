module

public import SteklovLean.Costa.HalfPeriodPositivity
public import SteklovLean.Costa.HorizontalPeriodReduction
public import SteklovLean.Costa.Statement.CHMData
public import SteklovLean.Costa.WeierstrassSquarePeriod

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Complex
open scoped ComplexConjugate Interval

def chmEdge (x : ℝ) : ℂ := x + I / 2
def chmEdgeP (x : ℝ) : ℝ := -(wp (chmEdge x)).re / e₁.re
def chmEdgeD (x : ℝ) : ℝ := -(wpPrime (chmEdge x)).re / e₁.re

lemma chmEdge_regular (x : ℝ) : chmEdge x ∉ squareLattice := by
  rw [show chmEdge x = omega - ((1/2 - x : ℝ) : ℂ) by
    unfold chmEdge omega
    push_cast
    ring]
  exact omega_sub_real_not_mem_squareLattice _

lemma chmEdge_real (x : ℝ) :
    (wp (chmEdge x)).im = 0 ∧ (wpPrime (chmEdge x)).im = 0 := by
  have he : conj (chmEdge x) + (⟨I,squarePeriods.ω₂_mem_lattice⟩ : squareLattice).val =
      chmEdge x := by
    change conj (chmEdge x) + I = _
    simp [chmEdge,map_ofNat]
    ring
  have h := wp_periodic ⟨I,squarePeriods.ω₂_mem_lattice⟩ (conj (chmEdge x))
  have h' := wpPrime_periodic ⟨I,squarePeriods.ω₂_mem_lattice⟩ (conj (chmEdge x))
  rw [he,wp_conj] at h
  rw [he,wpPrime_conj] at h'
  constructor
  · have ht := congrArg im h; rw [conj_im] at ht; linarith
  · have ht := congrArg im h'; rw [conj_im] at ht; linarith

lemma chmEdge_deriv (x : ℝ) : HasDerivAt chmEdgeP (chmEdgeD x) x := by
  have ha : AnalyticAt ℂ wp (chmEdge x) :=
    squarePeriods.analyticOnNhd_weierstrassP _ (chmEdge_regular x)
  have hd := ha.differentiableAt.hasDerivAt
  rw [deriv_wp] at hd
  have he : HasDerivAt chmEdge 1 x := by
    have ht := (hasDerivAt_id x).ofReal_comp.add_const (I/2)
    rw [ofReal_one] at ht
    exact ht
  have h := hd.scomp x he
  simp only [smul_eq_mul,one_mul] at h
  exact ((reCLM.hasFDerivAt.comp_hasDerivAt x h).neg.div_const _)

lemma chmEdge_endpoints : chmEdgeP 0 = 1 ∧ chmEdgeP (1/2) = 0 := by
  have hh : chmEdge (1/2) = omega := by unfold chmEdge omega; push_cast; ring
  unfold chmEdgeP
  rw [hh,wp_omega,show chmEdge 0 = I/2 by simp [chmEdge],wp_I_half]
  simp [e₁_re_pos.ne']

lemma chmEdgeD_ne {x : ℝ} (hx : x ∈ Ioo 0 (1/2 : ℝ)) : chmEdgeD x ≠ 0 := by
  apply div_ne_zero _ e₁_re_pos.ne'
  intro h
  have hp : wpPrime (chmEdge x) = 0 := Complex.ext (neg_eq_zero.mp h) (chmEdge_real x).2
  rcases (wpPrime_zero_iff_half_periods (chmEdge_regular x)).mp hp with h|h|h
  all_goals
    obtain ⟨m,n,hm⟩ := PeriodPair.mem_lattice.mp h
    have hr := congrArg re hm
    simp [squarePeriods,chmEdge,omega] at hr
    have hl : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith [hx.1])
  · have hu : m < (0 : ℤ) := by exact_mod_cast (show (m : ℝ) < 0 by linarith [hx.2])
    omega
  · have hu : m < (0 : ℤ) := by exact_mod_cast (show (m : ℝ) < 0 by linarith [hx.2])
    omega
  · have hu : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by linarith [hx.2])
    have hp : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < m by linarith [hx.1])
    omega

lemma chmEdgeD_neg {x : ℝ} (hx : x ∈ Ioo 0 (1/2 : ℝ)) : chmEdgeD x < 0 := by
  have hc : Continuous chmEdgeP := continuous_iff_continuousAt.mpr fun t => (chmEdge_deriv t).continuousAt
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope chmEdgeP chmEdgeD (by norm_num : (0:ℝ)<1/2)
    hc.continuousOn (fun t _ => chmEdge_deriv t)
  rw [chmEdge_endpoints.1,chmEdge_endpoints.2] at he
  have hd : Continuous chmEdgeD := by
    have h : Continuous (wpPrime ∘ chmEdge) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (hasDerivAt_wpPrime_regular (chmEdge_regular t)).continuousAt.comp
        (show Continuous chmEdge by unfold chmEdge; fun_prop).continuousAt
    exact ((Complex.continuous_re.comp h).neg.div_const _)
  by_contra! h
  rcases le_total y x with hle|hle
  · obtain ⟨a,ha,h0⟩ := intermediate_value_Icc hle hd.continuousOn
      (show (0:ℝ) ∈ Icc (chmEdgeD y) (chmEdgeD x) from ⟨by linarith,h⟩)
    exact chmEdgeD_ne ⟨hy.1.trans_le ha.1,ha.2.trans_lt hx.2⟩ h0
  · obtain ⟨a,ha,h0⟩ := intermediate_value_Icc' hle hd.continuousOn
      (show (0:ℝ) ∈ Icc (chmEdgeD y) (chmEdgeD x) from ⟨by linarith,h⟩)
    exact chmEdgeD_ne ⟨hx.1.trans_le ha.1,ha.2.trans_lt hy.2⟩ h0

lemma chmEdgeP_mem {x : ℝ} (hx : x ∈ Ioo 0 (1/2 : ℝ)) : chmEdgeP x ∈ Ioo 0 1 := by
  have hc : Continuous chmEdgeP := continuous_iff_continuousAt.mpr fun t => (chmEdge_deriv t).continuousAt
  have hm : StrictAntiOn chmEdgeP (Icc 0 (1/2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
    rw [interior_Icc]
    intro t ht
    rw [(chmEdge_deriv t).deriv]
    exact chmEdgeD_neg ht
  have h := hm (left_mem_Icc.mpr (by norm_num)) (Ioo_subset_Icc_self hx) hx.1
  have h' := hm (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr (by norm_num)) hx.2
  rw [chmEdge_endpoints.1] at h
  rw [chmEdge_endpoints.2] at h'
  exact ⟨h',h⟩

lemma chmEdgeD_square (x : ℝ) :
    chmEdgeD x ^ 2 = 4 * e₁.re * (chmEdgeP x * (1 - chmEdgeP x ^ 2)) := by
  have h := congrArg re (wpPrime_sq_article _ (chmEdge_regular x))
  norm_num [pow_succ,mul_re,mul_im,sub_re,
    (chmEdge_real x).1,(chmEdge_real x).2,e₁_im] at h
  unfold chmEdgeD chmEdgeP
  field_simp [e₁_re_pos.ne']
  linear_combination h

lemma chmEdgeB_eval {x : ℝ} (hx : x ∈ Ioo 0 (1/2 : ℝ)) :
    1 / Real.sqrt (chmEdgeP x * (1 - chmEdgeP x ^ 2)) * chmEdgeD x =
      -(2 * Real.sqrt e₁.re) := by
  obtain ⟨h0,h1⟩ := chmEdgeP_mem hx
  have hp : 0 < chmEdgeP x * (1 - chmEdgeP x ^ 2) :=
    mul_pos h0 (by nlinarith)
  have he := e₁_re_pos
  have h := congrArg Real.sqrt (chmEdgeD_square x)
  rw [Real.sqrt_sq_eq_abs,abs_of_neg (chmEdgeD_neg hx),Real.sqrt_mul (by positivity : 0 ≤ 4 * e₁.re),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),Real.sqrt_eq_rpow] at h
  field_simp [Real.sqrt_pos.mpr hp]
  norm_num [← Real.sqrt_eq_rpow] at h
  linarith

lemma chmEdge_substitution (g f : ℝ → ℝ)
    (he : ∀ x ∈ Ioo 0 (1/2 : ℝ), g (chmEdgeP x) * chmEdgeD x = f x) :
    (∫ t in (0:ℝ)..1, g t) = -(∫ x in (0:ℝ)..1/2, f x) := by
  have hc : Continuous chmEdgeP := continuous_iff_continuousAt.mpr fun t => (chmEdge_deriv t).continuousAt
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := 0) (b := 1/2) (g := g) hc.continuousOn (fun x _ => chmEdge_deriv x)
    (fun x hx => (chmEdgeD_neg (by norm_num at hx; exact hx)).le)
  rw [chmEdge_endpoints.1,chmEdge_endpoints.2,intervalIntegral.integral_symm 0 1] at h
  rw [← neg_inj,← h,neg_neg]
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2),
    MeasureTheory.integral_Ioc_eq_integral_Ioo,MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo he

theorem chmPeriodB_one : chmPeriodB 1 = Real.sqrt e₁.re := by
  unfold chmPeriodB
  rw [chmEdge_substitution _ (fun _ => -(2 * Real.sqrt e₁.re))]
  · rw [intervalIntegral.integral_const,smul_eq_mul]; ring
  intro x hx
  norm_num [← Real.sqrt_eq_rpow]
  simpa using chmEdgeB_eval hx

lemma chmEdgeA_eval {x : ℝ} (hx : x ∈ Ioo 0 (1/2 : ℝ)) :
    Real.sqrt (chmEdgeP x / (1 - chmEdgeP x ^ 2)) * chmEdgeD x =
      -(2 * Real.sqrt e₁.re) * chmEdgeP x := by
  obtain ⟨h0,h1⟩ := chmEdgeP_mem hx
  have hp : 0 < 1 - chmEdgeP x ^ 2 := by nlinarith
  have h := chmEdgeB_eval hx
  rw [Real.sqrt_mul h0.le] at h
  rw [Real.sqrt_div h0.le,← h]
  field_simp [Real.sqrt_pos.mpr hp,Real.sqrt_pos.mpr h0]
  rw [Real.sq_sqrt h0.le]

lemma chmEdge_half_integral :
    (∫ x in (0:ℝ)..1/2, wp (chmEdge x)) = -(Real.pi : ℂ) / 2 := by
  let f := wp ∘ chmEdge
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (show AnalyticAt ℂ wp (chmEdge t) from
      squarePeriods.analyticOnNhd_weierstrassP _ (chmEdge_regular t)).continuousAt.comp
        (show Continuous chmEdge by unfold chmEdge; fun_prop).continuousAt
  have he : (fun x : ℝ => f (1 - x)) = f := by
    funext x
    have h : chmEdge (1-x) = -(chmEdge x) +
        (⟨1+I,squareLattice.add_mem squarePeriods.ω₁_mem_lattice squarePeriods.ω₂_mem_lattice⟩ :
          squareLattice).val := by
      change chmEdge (1-x) = -(chmEdge x) + (1+I)
      unfold chmEdge
      push_cast
      ring
    change wp (chmEdge (1-x)) = wp (chmEdge x)
    rw [h]
    exact (wp_periodic ⟨1+I,squareLattice.add_mem squarePeriods.ω₁_mem_lattice squarePeriods.ω₂_mem_lattice⟩ _).trans (wp_neg _)
  have hs := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1/2) f 1
  rw [he,sub_zero,show (1:ℝ)-1/2 = 1/2 by norm_num] at hs
  have hh : (∫ x in (0:ℝ)..1, f x) = -(Real.pi : ℂ) := by
    convert wpHorizontalPeriod_half using 1
    unfold wpHorizontalPeriod f chmEdge
    simp only [Function.comp_apply]
    push_cast
    ring_nf
    simp_rw [add_comm (I * (1 / 2))]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1/2))
    (hc.intervalIntegrable (1/2) 1),← hs] at hh
  change (∫ x in (0:ℝ)..1/2, f x) = _
  linear_combination hh / 2

theorem chmPeriodA_one : chmPeriodA 1 = Real.pi / Real.sqrt e₁.re := by
  have hc : Continuous (wp ∘ chmEdge) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (show AnalyticAt ℂ wp (chmEdge t) from
      squarePeriods.analyticOnNhd_weierstrassP _ (chmEdge_regular t)).continuousAt.comp
        (show Continuous chmEdge by unfold chmEdge; fun_prop).continuousAt
  have h := reCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume) (hc.intervalIntegrable 0 (1/2))
  change (∫ x in (0:ℝ)..1/2, (wp (chmEdge x)).re) =
    (∫ x in (0:ℝ)..1/2, wp (chmEdge x)).re at h
  rw [chmEdge_half_integral] at h
  norm_num at h
  unfold chmPeriodA
  rw [chmEdge_substitution _ (fun x => -(2 * Real.sqrt e₁.re) * chmEdgeP x)]
  · unfold chmEdgeP
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_div,
      intervalIntegral.integral_neg,h]
    field_simp [e₁_re_pos,Real.sqrt_pos.mpr e₁_re_pos]
    rw [div_eq_div_iff e₁_re_pos.ne' (Real.sqrt_pos.mpr e₁_re_pos).ne',Real.mul_self_sqrt e₁_re_pos.le,one_mul]
  intro x hx
  norm_num [← Real.sqrt_eq_rpow]
  simpa using chmEdgeA_eval hx

theorem chmPeriodConstant_one :
    chmPeriodConstant 1 = Real.sqrt (2 * Real.pi / e₁.re) := by
  rw [chmPeriodConstant,chmPeriodA_one,chmPeriodB_one]
  congr 1
  rw [← mul_div_assoc,div_div,Real.mul_self_sqrt e₁_re_pos.le]

end SteklovLean.Costa
