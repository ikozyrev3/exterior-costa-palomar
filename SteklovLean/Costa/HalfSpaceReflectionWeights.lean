module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Topology

/-! Coefficients for smooth extension in the normal variable.
The auxiliary series satisfies A(8x) = (1-x) A(x).
Multiplying by 1-x gives zeros at all powers of 8 including 1. Dividing the resulting
coefficients by 1+8^n therefore gives alternating moments. -/

def raw : ℕ → ℝ
  | 0 => 1
  | n+1 => (-1:ℝ) / ((8:ℝ)^(n+1)-1) * raw n

theorem raw_ratio (n : ℕ) :
    ‖raw (n+1)‖ ≤ (1/4:ℝ) * ‖raw n‖ := by
  rw [raw, norm_mul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (by positivity)]
  have h : (1:ℝ) ≤ 8^n := one_le_pow₀ (by norm_num)
  rw [abs_of_pos (by rw [pow_succ]; linarith)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [div_le_iff₀ (by rw [pow_succ]; linarith)]
  rw [pow_succ]
  linarith

theorem raw_bound (n : ℕ) : ‖raw n‖ ≤ (1/4:ℝ)^n := by
  induction n with
  | zero => simp [raw]
  | succ n ih =>
    rw [pow_succ']
    exact (raw_ratio n).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem raw_summable (x : ℝ) : Summable (fun n => raw n * x^n) := by
  apply summable_of_ratio_norm_eventually_le (show (1/2:ℝ) < 1 by norm_num)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 8 by norm_num)).eventually
    (eventually_ge_atTop (2*|x|+2))] with n hn
  change 2*|x|+2 ≤ (8:ℝ)^n at hn
  have h : 0 < (8:ℝ)^(n+1)-1 := by rw [pow_succ]; linarith [abs_nonneg x]
  rw [raw,pow_succ x,norm_mul,norm_mul,norm_mul,norm_mul,Real.norm_eq_abs,abs_div,
    abs_neg,abs_one,abs_of_pos h,Real.norm_eq_abs x]
  have hb : 1 / ((8:ℝ)^(n+1)-1) * |x| ≤ 1/2 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ h (by norm_num),pow_succ]
    linarith [abs_nonneg x]
  convert mul_le_mul_of_nonneg_right hb (mul_nonneg (norm_nonneg (raw n)) (norm_nonneg (x^n))) using 1
  ring

theorem raw_shift (x : ℝ) :
    (∑' n, raw n * (8*x)^n) = (1-x) * ∑' n, raw n * x^n := by
  have h := (raw_summable (8*x)).sub (raw_summable x)
  have he : ∀ n : ℕ, raw (n+1) * (8*x)^(n+1) - raw (n+1) * x^(n+1) =
      -x * (raw n * x^n) := by
    intro n
    have hn : (8:ℝ)^(n+1)-1 ≠ 0 := ne_of_gt (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))
    rw [raw,mul_pow,pow_succ x]
    field_simp
    ring
  have hs := h.tsum_eq_zero_add
  rw [(raw_summable (8*x)).tsum_sub (raw_summable x)] at hs
  simp only [pow_zero,mul_one,sub_self,zero_add,he,(raw_summable x).tsum_mul_left] at hs
  linarith

theorem raw_zero (k : ℕ) : (∑' n, raw n * ((8:ℝ)^(k+1))^n) = 0 := by
  induction k with
  | zero =>
    simpa using raw_shift 1
  | succ k ih =>
    rw [pow_succ' (8:ℝ) (k+1),raw_shift,ih,mul_zero]

def delta : ℕ → ℝ
  | 0 => 1
  | n+1 => raw (n+1) - raw n

def coeff (n : ℕ) := delta n / (1+(8:ℝ)^n)

theorem delta_sum (x : ℝ) : Summable (fun n => delta n * x^n) := by
  rw [← summable_nat_add_iff 1]
  have h := ((summable_nat_add_iff 1).mpr (raw_summable x)).sub ((raw_summable x).mul_right x)
  simpa only [delta,sub_mul,pow_succ,mul_assoc] using h

theorem delta_zero (k : ℕ) : (∑' n, delta n * ((8:ℝ)^k)^n) = 0 := by
  let x := (8:ℝ)^k
  have h := (raw_summable x).tsum_eq_zero_add
  have he (n : ℕ) : delta (n+1) * x^(n+1) =
      raw (n+1) * x^(n+1) - raw n * x^n * x := by rw [delta,sub_mul,pow_succ,mul_assoc]
  rw [(delta_sum x).tsum_eq_zero_add]
  simp only [he, ((summable_nat_add_iff 1).mpr (raw_summable x)).tsum_sub
    ((raw_summable x).mul_right x), (raw_summable x).tsum_mul_right]
  simp only [raw,delta,pow_zero,mul_one] at h ⊢
  cases k with
  | zero => dsimp [x] at *; norm_num at *; linarith
  | succ k =>
    have hz : (∑' n, raw n * x^n) = 0 := raw_zero k
    rw [hz]
    linarith

theorem coeff_bound (n : ℕ) : ‖coeff n‖ ≤ ‖delta n‖ := by
  rw [coeff,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < 1+(8:ℝ)^n by positivity)]
  exact div_le_self (abs_nonneg _) (by linarith [show 0 < (8:ℝ)^n by positivity])

theorem coeff_sum (x : ℝ) : Summable (fun n => coeff n * x^n) := by
  apply Summable.of_norm_bounded (delta_sum x).norm
  intro n
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (coeff_bound n) (norm_nonneg _)

theorem coeff_nonzero : (∑' n, coeff n) ≠ 0 := by
  have hs : Summable coeff := by simpa using coeff_sum 1
  have ht := (summable_nat_add_iff 1).mpr hs.norm
  have hg := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)
  have hb : ∀ n, ‖coeff (n+1)‖ ≤ (1/4:ℝ)^n * (1/4) := by
    intro n
    have hd : 8 ≤ (8:ℝ)^(n+1) := by rw [pow_succ]; linarith [one_le_pow₀ (show (1:ℝ) ≤ 8 by norm_num) (n := n)]
    rw [coeff,norm_div,Real.norm_eq_abs (1+_),abs_of_pos (by positivity),div_le_iff₀ (by positivity),delta]
    apply (norm_sub_le _ _).trans
    have h := raw_bound (n+1)
    rw [pow_succ] at h
    nlinarith [raw_bound n, show (0:ℝ) < (1/4:ℝ)^n by positivity]
  have hu := ht.tsum_le_tsum hb (hg.mul_right _)
  rw [hg.tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hu
  have hc := (norm_tsum_le_tsum_norm (f := fun n => coeff (n+1)) ht).trans hu
  rw [Real.norm_eq_abs] at hc
  rw [hs.tsum_eq_zero_add,show coeff 0 = 1/2 by norm_num [coeff,delta]]
  linarith [(abs_le.mp hc).1]

theorem coeff_moment (k : ℕ) :
    (∑' n, coeff n * ((8:ℝ)^k)^n) = (-1:ℝ)^k * ∑' n, coeff n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he (n : ℕ) : coeff n * ((8:ℝ)^k)^n + coeff n * ((8:ℝ)^(k+1))^n =
        delta n * ((8:ℝ)^k)^n := by
      rw [pow_succ (8:ℝ) k,mul_pow,coeff]
      have h : 1+(8:ℝ)^n ≠ 0 := by positivity
      field_simp
    have h := (coeff_sum ((8:ℝ)^k)).tsum_add (coeff_sum ((8:ℝ)^(k+1)))
    simp only [he,delta_zero,ih] at h
    rw [pow_succ (-1:ℝ)]
    linarith

/-- Reflection weights for the normal dilations t ↦ -8^n t. -/
def costaReflectionWeight (n : ℕ) : ℝ := (∑' i, coeff i)⁻¹ * coeff n

/-- Absolute convergence survives any finite number of normal derivatives. -/
theorem costaReflectionWeight_summable (k : ℕ) :
    Summable (fun n => ‖costaReflectionWeight n‖ * ((8:ℝ)^n)^k) := by
  have h := ((coeff_sum ((8:ℝ)^k)).mul_left (∑' i, coeff i)⁻¹).norm
  refine h.congr ?_
  intro n
  rw [← mul_assoc,norm_mul,Real.norm_eq_abs (((8:ℝ)^k)^n),abs_of_pos (by positivity),
    ← pow_mul,Nat.mul_comm,pow_mul]
  rfl

/-- All normal derivatives match across the flat boundary, including the value. -/
theorem costaReflectionWeight_moment (k : ℕ) :
    HasSum (fun n => costaReflectionWeight n * (-(8:ℝ)^n)^k) 1 := by
  let a := ∑' n, coeff n
  have h := ((coeff_sum ((8:ℝ)^k)).hasSum.mul_left ((-1:ℝ)^k * a⁻¹))
  rw [coeff_moment,show (-1:ℝ)^k * a⁻¹ * ((-1)^k * a) = 1 by
    rw [mul_mul_mul_comm,← mul_pow,inv_mul_cancel₀ (show a ≠ 0 from coeff_nonzero)]
    simp] at h
  refine h.congr_fun ?_
  intro n
  rw [neg_pow,← pow_mul,Nat.mul_comm,pow_mul]
  unfold costaReflectionWeight
  dsimp [a]
  ring

end SteklovLean.Costa
