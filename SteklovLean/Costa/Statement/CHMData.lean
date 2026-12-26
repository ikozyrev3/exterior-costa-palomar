module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Tactic

@[expose] public section

/-! Weierstrass data for the general-genus conclusion. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set
open scoped Interval

/-- The two real integrals in the period constant of the CHM data. -/
def chmPeriodA (k : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (t / (1-t^2)) ^ ((k : ℝ) / (k+1 : ℕ))

def chmPeriodB (k : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, 1 / (t^k * (1-t^2)) ^ ((1 : ℝ) / (k+1 : ℕ))

/-- The positive period constant from Fujimori's formula. -/
def chmPeriodConstant (k : ℕ) : ℝ :=
  Real.sqrt (2 * chmPeriodA k / chmPeriodB k)


/-- Endpoint powers with integrable exponents give an integrable product. -/
theorem chm_betaProduct_integrable (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    IntervalIntegrable (fun t : ℝ ↦ t^a * (1-t)^b) volume 0 1 := by
  have hleft : IntervalIntegrable (fun t : ℝ ↦ t^a * (1-t)^b) volume 0 (1/2) := by
    apply (intervalIntegral.intervalIntegrable_rpow' ha).mul_continuousOn
    apply ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
    intro t ht
    left
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1/2)] at ht
    change 1 - t ≠ 0
    exact sub_ne_zero.mpr (by linarith [ht.2])
  have hright : IntervalIntegrable (fun t : ℝ ↦ t^a * (1-t)^b) volume (1/2) 1 := by
    have h : IntervalIntegrable (fun t : ℝ ↦ (1-t)^b) volume (1/2) 1 := by
      convert ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1/2) hb).comp_sub_left 1).symm using 1 <;> norm_num
    apply h.continuousOn_mul
    apply ContinuousOn.rpow_const continuousOn_id
    intro t ht
    left
    rw [uIcc_of_le (by norm_num : (1/2 : ℝ) ≤ 1)] at ht
    exact ne_of_gt (by change 0 < t; linarith [ht.1])
  exact hleft.trans hright

/-- The additional factor from splitting 1 - t² is regular on the interval. -/
theorem chm_powerProduct_integrable (a b c : ℝ) (ha : -1 < a) (hb : -1 < b) :
    IntervalIntegrable (fun t : ℝ ↦ (t^a * (1-t)^b) * (1+t)^c) volume 0 1 := by
  apply (chm_betaProduct_integrable a b ha hb).mul_continuousOn
  apply ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
  intro t ht
  left
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  change 1 + t ≠ 0
  exact ne_of_gt (by linarith [ht.1])

/-- Splitting the real power of the period denominator on the closed interval. -/
theorem chm_periodA_factor (q : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (t / (1-t^2))^q = (t^q * (1-t)^(-q)) * (1+t)^(-q) := by
  have h : 1-t^2 = (1-t)*(1+t) := by ring
  have h₁ : 0 ≤ 1-t := by linarith [ht.2]
  have h₂ : 0 ≤ 1+t := by linarith [ht.1]
  rw [Real.div_rpow ht.1 (by nlinarith [ht.1, ht.2]), h,
    Real.mul_rpow h₁ h₂, Real.rpow_neg h₁, Real.rpow_neg h₂]
  ring

/-- The first period integrand has only integrable endpoint singularities. -/
theorem chm_periodA_integrable (k : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ (t / (1-t^2)) ^ ((k : ℝ)/(k+1 : ℕ)))
      volume 0 1 := by
  let q : ℝ := (k : ℝ)/(k+1 : ℕ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : q < 1 := by
    dsimp [q]
    apply (div_lt_one (by positivity)).2
    exact_mod_cast (Nat.lt_succ_self k)
  have h := chm_powerProduct_integrable q (-q) (-q) (by linarith) (by linarith)
  apply h.congr
  intro t ht
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  exact (chm_periodA_factor q ⟨ht.1.le, ht.2⟩).symm

/-- The second period integrand splits into three real powers. -/
theorem chm_periodB_factor (k : ℕ) (q : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    1 / (t^k * (1-t^2))^q = (t^(-(k : ℝ)*q) * (1-t)^(-q)) * (1+t)^(-q) := by
  have h : 1-t^2 = (1-t)*(1+t) := by ring
  have h₁ : 0 ≤ 1-t := by linarith [ht.2]
  have h₂ : 0 ≤ 1+t := by linarith [ht.1]
  rw [h, Real.mul_rpow (pow_nonneg ht.1.le _) (mul_nonneg h₁ h₂),
    Real.mul_rpow h₁ h₂, ← Real.rpow_natCast_mul ht.1.le,
    show -(k : ℝ)*q = -((k : ℝ)*q) by ring,
    Real.rpow_neg ht.1.le, Real.rpow_neg h₁, Real.rpow_neg h₂]
  ring

theorem chm_periodB_integrable (k : ℕ) (hk : 0 < k) :
    IntervalIntegrable (fun t : ℝ ↦ 1 / (t^k * (1-t^2)) ^ ((1 : ℝ)/(k+1 : ℕ)))
      volume 0 1 := by
  let q : ℝ := 1/(k+1 : ℕ)
  have hq : q < 1 := by
    dsimp [q]
    apply (div_lt_one (by positivity)).2
    exact_mod_cast (show 1 < k+1 by omega)
  have h : -1 < -(k : ℝ)*q := by
    dsimp [q]
    have : 0 < (k : ℝ) + 1 := by positivity
    push_cast
    rw [neg_mul, mul_one_div]
    apply neg_lt_neg
    apply (div_lt_one this).2
    linarith
  have hi := chm_powerProduct_integrable (-(k : ℝ)*q) (-q) (-q) h (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hi ⊢
  have hi' := hi.congr_set_ae Ioo_ae_eq_Ioc
  have hj := (integrableOn_congr_fun (fun t ht ↦ (chm_periodB_factor k q ht).symm)
    measurableSet_Ioo).mp hi'
  exact hj.congr_set_ae Ioo_ae_eq_Ioc.symm

/-- Positivity on the open interval suffices for a positive period integral. -/
theorem chm_integral_pos {f : ℝ → ℝ} (hi : IntervalIntegrable f volume 0 1)
    (hp : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < f t) : 0 < ∫ t in (0 : ℝ)..1, f t := by
  have hn : 0 ≤ᵐ[volume.restrict (Ι (0 : ℝ) 1)] f := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hp t ht).le
  apply (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hn hi).2
  refine ⟨by norm_num, lt_of_lt_of_le ?_ (measure_mono (show
    Ioo (0 : ℝ) 1 ⊆ Function.support f ∩ Ioc 0 1 from ?_))⟩
  · rw [Real.volume_Ioo]
    norm_num
  · intro t ht
    exact ⟨(hp t ht).ne', ht.1, ht.2.le⟩

theorem chm_periodA_pos (k : ℕ) : 0 < chmPeriodA k := by
  unfold chmPeriodA
  apply chm_integral_pos (chm_periodA_integrable k)
  intro t ht
  apply Real.rpow_pos_of_pos
  exact div_pos ht.1 (by nlinarith [ht.1, ht.2])

theorem chm_periodB_pos (k : ℕ) (hk : 0 < k) : 0 < chmPeriodB k := by
  unfold chmPeriodB
  apply chm_integral_pos (chm_periodB_integrable k hk)
  intro t ht
  apply div_pos zero_lt_one
  apply Real.rpow_pos_of_pos
  exact mul_pos (pow_pos ht.1 _) (by nlinarith [ht.1, ht.2])

theorem chm_periodConstant_pos (k : ℕ) (hk : 0 < k) : 0 < chmPeriodConstant k := by
  unfold chmPeriodConstant
  exact Real.sqrt_pos.2 (div_pos (mul_pos (by norm_num) (chm_periodA_pos k))
    (chm_periodB_pos k hk))


end SteklovLean.Costa


