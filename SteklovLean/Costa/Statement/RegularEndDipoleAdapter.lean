module

public import Mathlib.Tactic
public import SteklovLean.Costa.Statement.Challenge

@[expose] public section

/-! Compactified graph-tail adapters for the standalone Costa end vocabulary.
These analytic proofs live outside the Mathlib-only statement module. -/

open scoped ContDiff ContMDiff Manifold RealInnerProductSpace Topology
open Filter
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CostaChallenge

/-- Euclidean inversion in the horizontal plane. -/
def articlePlanarInversion (x : Plane) : Plane := (‖x‖ ^ 2)⁻¹ • x
theorem norm_articlePlanarInversion {x : Plane} (hx : x ≠ 0) :
    ‖articlePlanarInversion x‖ = ‖x‖⁻¹ := by
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [articlePlanarInversion, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  field_simp [hxnorm]
/-- A genuine C² height has a quadratic Taylor remainder near the basepoint.
The estimate is obtained from a local bound on its actual second Fréchet
derivative and the integral Taylor formula. -/
theorem exists_quadratic_taylor_remainder_bound
    {f : Plane → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ y : Plane, ‖y‖ < ρ →
        |f y - f 0 - fderiv ℝ f 0 y| ≤ K * ‖y‖ ^ 2 := by
  obtain ⟨U, hU, hfU⟩ := hf.contDiffOn (m := (2 : WithTop ℕ∞)) (by norm_num) (by simp)
  obtain ⟨δU, hδU, hballU⟩ := Metric.mem_nhds_iff.mp hU
  let T := iteratedFDeriv ℝ 2 f
  have hTcont : ContinuousAt T 0 := hf.continuousAt_iteratedFDeriv (by norm_num)
  have hTnear : {z : Plane | T z ∈ Metric.ball (T 0) 1} ∈ 𝓝 (0 : Plane) := by
    change ∀ᶠ z : Plane in 𝓝 (0 : Plane), T z ∈ Metric.ball (T 0) 1
    exact hTcont.eventually (Metric.ball_mem_nhds _ (by norm_num))
  obtain ⟨δT, hδT, hballT⟩ := Metric.mem_nhds_iff.mp hTnear
  let ρ := min δU δT / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρU : ρ ≤ δU := by dsimp [ρ]; have := min_le_left δU δT; linarith
  have hρT : ρ ≤ δT := by dsimp [ρ]; have := min_le_right δU δT; linarith
  have hsubsetU : Metric.ball (0 : Plane) ρ ⊆ U := by
    intro z hz
    apply hballU
    have hz' : dist z 0 < ρ := by simpa only [Metric.mem_ball] using hz
    exact lt_of_lt_of_le hz' hρU
  have hsubsetT : Metric.ball (0 : Plane) ρ ⊆
      {z : Plane | T z ∈ Metric.ball (T 0) 1} := by
    intro z hz
    apply hballT
    have hz' : dist z 0 < ρ := by simpa only [Metric.mem_ball] using hz
    exact lt_of_lt_of_le hz' hρT
  have hfBall : ContDiffOn ℝ 2 f (Metric.ball (0 : Plane) ρ) := hfU.mono hsubsetU
  let K := ‖T 0‖ + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hTbound (z : Plane) (hz : ‖z‖ < ρ) : ‖T z‖ ≤ K := by
    have hzball : z ∈ Metric.ball (0 : Plane) ρ := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hTz := hsubsetT hzball
    change T z ∈ Metric.ball (T 0) 1 at hTz
    have hdiff : ‖T z - T 0‖ < 1 := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hTz
    calc
      ‖T z‖ = ‖(T z - T 0) + T 0‖ := by congr 1; abel
      _ ≤ ‖T z - T 0‖ + ‖T 0‖ := norm_add_le _ _
      _ ≤ 1 + ‖T 0‖ := by linarith
      _ = K := by dsimp [K]; ring
  refine ⟨ρ, hρ, K, hK, ?_⟩
  intro y hy
  have hline : ∀ (t : ℝ) (_ht : t ∈ Set.Icc 0 1),
      ContDiffAt ℝ 2 f (0 + t • y) := by
    intro t ht
    have htNorm : ‖t‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hty : ‖t • y‖ < ρ := by
      rw [norm_smul]
      calc
        ‖t‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right htNorm (norm_nonneg _)
        _ = ‖y‖ := one_mul _
        _ < ρ := hy
    have htyball : t • y ∈ Metric.ball (0 : Plane) ρ := by
      simpa only [Metric.mem_ball, dist_zero_right] using hty
    exact hfBall.contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using htyball))
  have hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv
    (f := f) (x := (0 : Plane)) (y := y) (n := 1) hline
  let G : ℝ → ℝ := fun t => (1 - t) • (T (t • y) (fun _ : Fin 2 => y))
  have hdecomp : f y = f 0 + fderiv ℝ f 0 y + ∫ t in (0 : ℝ)..1, G t := by
    have hsum : (∑ k ∈ Finset.range 2,
        ((Nat.factorial k : ℝ)⁻¹) • iteratedFDeriv ℝ k f 0 (fun _ : Fin k => y)) =
        f 0 + fderiv ℝ f 0 y := by
      norm_num [Finset.sum_range_succ, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply]
    have hTaylor' := hTaylor
    simp only [zero_add] at hTaylor'
    rw [hsum] at hTaylor'
    simpa [G, T, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one] using hTaylor'
  have hIntegral : ‖∫ t in (0 : ℝ)..1, G t‖ ≤ K * ‖y‖ ^ 2 := by
    calc
      ‖∫ t in (0 : ℝ)..1, G t‖ ≤
          (K * ‖y‖ ^ 2) * |(1 : ℝ) - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t ht
        have ht' : t ∈ Set.Ioc (0 : ℝ) 1 := by
          simpa only [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
        have ht0 : 0 ≤ t := ht'.1.le
        have ht1 : t ≤ 1 := ht'.2
        have hty : ‖t • y‖ < ρ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
          calc
            t * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
            _ = ‖y‖ := one_mul _
            _ < ρ := hy
        have hTapp : ‖T (t • y) (fun _ : Fin 2 => y)‖ ≤ K * ‖y‖ ^ 2 := by
          have hOp := (T (t • y)).le_opNorm ![y, y]
          have hvec : (fun _ : Fin 2 => y) = ![y, y] := by ext i; fin_cases i <;> rfl
          rw [hvec]
          calc
            ‖T (t • y) ![y, y]‖ ≤ ‖T (t • y)‖ * (‖y‖ * ‖y‖) := by
              simpa [Fin.prod_univ_two] using hOp
            _ ≤ K * (‖y‖ * ‖y‖) := mul_le_mul_of_nonneg_right (hTbound (t • y) hty) (by positivity)
            _ = K * ‖y‖ ^ 2 := by ring
        have hfactor : 0 ≤ 1 - t ∧ 1 - t ≤ 1 := by constructor <;> linarith
        calc
          ‖G t‖ = (1 - t) * ‖T (t • y) (fun _ : Fin 2 => y)‖ := by
            simp [G, Real.norm_eq_abs, abs_of_nonneg hfactor.1]
          _ ≤ 1 * (K * ‖y‖ ^ 2) :=
            (mul_le_mul_of_nonneg_left hTapp hfactor.1).trans
              (mul_le_mul_of_nonneg_right hfactor.2 (mul_nonneg hK (sq_nonneg _)))
          _ = K * ‖y‖ ^ 2 := by ring
      _ = K * ‖y‖ ^ 2 := by norm_num
  have hrem : f y - f 0 - fderiv ℝ f 0 y = ∫ t in (0 : ℝ)..1, G t := by
    linarith [hdecomp]
  rw [← Real.norm_eq_abs, hrem]
  exact hIntegral
/-- If an end correction extends as a C² function across inversion's origin,
its exterior graph has the exact n=2 logarithmic-plus-dipole remainder. The
constant and dipole are the value and Riesz representative of the actual
first derivative of that extension. -/
theorem exists_exact_planar_dipole_expansion_of_compactified_c2
    (h : Plane → ℝ) (hh : ContDiffAt ℝ 2 h 0) :
    ∃ R C : ℝ, ∃ c : Plane, 0 < R ∧ 0 ≤ C ∧
      ∀ x : Plane, R ≤ ‖x‖ →
        |h (articlePlanarInversion x) -
          (h 0 + inner ℝ c x / ‖x‖ ^ 2)| ≤ C / ‖x‖ ^ 2 := by
  obtain ⟨ρ, hρ, K, hK, hTaylor⟩ := exists_quadratic_taylor_remainder_bound hh
  let c : Plane := (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ h 0)
  have hc : innerSL ℝ c = fderiv ℝ h 0 := by
    ext x
    change inner ℝ c x = fderiv ℝ h 0 x
    simpa only [c] using
      (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Plane)
        (x := x) (y := fderiv ℝ h 0))
  let R : ℝ := 2 / ρ
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R, K, c, hR, hK, ?_⟩
  intro x hxR
  have hxnorm : 0 < ‖x‖ := lt_of_lt_of_le hR hxR
  have hx : x ≠ 0 := norm_pos_iff.mp hxnorm
  have hinvNorm := norm_articlePlanarInversion hx
  have hlarge : 1 / ‖x‖ ≤ 1 / R := by
    exact one_div_le_one_div_of_le hR hxR
  have hsmall : ‖articlePlanarInversion x‖ < ρ := by
    rw [hinvNorm]
    have hval : 1 / R = ρ / 2 := by dsimp [R]; field_simp
    have hlarge' : ‖x‖⁻¹ ≤ ρ / 2 := by
      calc
        ‖x‖⁻¹ = 1 / ‖x‖ := by simp [one_div]
        _ ≤ 1 / R := hlarge
        _ = ρ / 2 := hval
    exact lt_of_le_of_lt hlarge' (by linarith [hρ])
  have hTaylor' := hTaylor (articlePlanarInversion x) hsmall
  have hlinear : fderiv ℝ h 0 (articlePlanarInversion x) =
      inner ℝ c x / ‖x‖ ^ 2 := by
    calc
      fderiv ℝ h 0 (articlePlanarInversion x) = inner ℝ c (articlePlanarInversion x) := by
        have heq := congrArg (fun L : Plane →L[ℝ] ℝ => L (articlePlanarInversion x)) hc
        simpa only [innerSL_apply_apply] using heq.symm
      _ = inner ℝ c x / ‖x‖ ^ 2 := by
        simp [articlePlanarInversion, real_inner_smul_right]
        ring
  have hfinal : |h (articlePlanarInversion x) -
      (h 0 + inner ℝ c x / ‖x‖ ^ 2)| ≤ K * ‖articlePlanarInversion x‖ ^ 2 := by
    simpa only [hlinear, sub_add_eq_sub_sub] using hTaylor'
  rw [hinvNorm] at hfinal
  simpa [div_eq_mul_inv, inv_pow] using hfinal

end CostaChallenge
