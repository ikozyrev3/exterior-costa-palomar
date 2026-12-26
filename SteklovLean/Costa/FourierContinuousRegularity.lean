module

public import Mathlib.Analysis.Real.Pi.Bounds
public import SteklovLean.Costa.ClosedLaplacianFourier

@[expose] public section

/-! Absolute Fourier summability and continuous representatives for the
actual closed Costa torus domain. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology ENNReal

lemma summable_int_one_add_sq_inv :
    Summable (fun m : ℤ ↦ (1 + (m : ℝ) ^ 2)⁻¹) := by
  have h := Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ))
  apply h.of_norm_bounded_eventually
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with m hm
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) ^ 2 := sq_pos_of_ne_zero hm0
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
  simpa only [one_div] using one_div_le_one_div_of_le hp (by linarith :
    (m : ℝ) ^ 2 ≤ 1 + (m : ℝ) ^ 2)

lemma costaFourier_unitShift_inv_sq_le_product (n : Fin 2 → ℤ) :
    ((1 + costaFourierLaplacianEigenvalue n)⁻¹) ^ 2 ≤
      (1 + (n 0 : ℝ) ^ 2)⁻¹ * (1 + (n 1 : ℝ) ^ 2)⁻¹ := by
  have hc : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  have hN := costaFourierLaplacianEigenvalue_nonneg n
  have h0 := sq_nonneg (n 0 : ℝ)
  have h1 := sq_nonneg (n 1 : ℝ)
  have hEig : 1 + (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 ≤
      1 + costaFourierLaplacianEigenvalue n := by
    unfold costaFourierLaplacianEigenvalue
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (add_nonneg h0 h1)]
  have hden : (1 + (n 0 : ℝ) ^ 2) * (1 + (n 1 : ℝ) ^ 2) ≤
      (1 + costaFourierLaplacianEigenvalue n) ^ 2 := by
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ 1 + (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2)
      (by positivity : 0 ≤ 1 + costaFourierLaplacianEigenvalue n)).mpr hEig
    nlinarith [hsq, sq_nonneg ((n 0 : ℝ) ^ 2), sq_nonneg ((n 1 : ℝ) ^ 2), mul_nonneg h0 h1]
  rw [inv_pow, ← mul_inv]
  simpa only [one_div] using one_div_le_one_div_of_le
    (mul_pos (by positivity : 0 < 1 + (n 0 : ℝ) ^ 2)
      (by positivity : 0 < 1 + (n 1 : ℝ) ^ 2)) hden

lemma summable_costaFourier_unitShift_inv_sq :
    Summable (fun n : Fin 2 → ℤ ↦ ((1 + costaFourierLaplacianEigenvalue n)⁻¹) ^ 2) := by
  have hp := summable_int_one_add_sq_inv.mul_of_nonneg summable_int_one_add_sq_inv
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have he := (finTwoArrowEquiv ℤ).summable_iff.mpr hp
  apply Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    costaFourier_unitShift_inv_sq_le_product
  exact he

lemma memℓp_costaFourier_unitShift_inv :
    Memℓp (fun n : Fin 2 → ℤ ↦ (((1 + costaFourierLaplacianEigenvalue n)⁻¹ : ℝ) : ℂ)) 2 := by
  apply memℓp_gen
  have he (n : Fin 2 → ℤ) :
      ‖(((1 + costaFourierLaplacianEigenvalue n)⁻¹ : ℝ) : ℂ)‖ ^ (2 : ℝ) =
        ((1 + costaFourierLaplacianEigenvalue n)⁻¹) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  exact summable_costaFourier_unitShift_inv_sq.congr (fun n ↦ (he n).symm)

lemma memℓp_costaRealFourier_unitShift (f : CostaTorusHaarL2)
    (hf : f ∈ costaHaarLaplacianClosedRealization.domain) :
    Memℓp (fun n ↦ ((1 + costaFourierLaplacianEigenvalue n : ℝ) : ℂ) *
      costaRealHaarFourierCoefficients f n) 2 := by
  have h := (costaRealHaarFourierCoefficients f).property.sub
    ((costaHaarLaplacianClosed_mem_domain_iff_fourier f).mp hf)
  convert! h using 1
  funext n
  change ((1 + costaFourierLaplacianEigenvalue n : ℝ) : ℂ) *
    costaRealHaarFourierCoefficients f n = costaRealHaarFourierCoefficients f n -
      (-(costaFourierLaplacianEigenvalue n : ℂ) * costaRealHaarFourierCoefficients f n)
  simp only [Complex.ofReal_add, Complex.ofReal_one]
  ring

set_option backward.isDefEq.respectTransparency false in
lemma summable_norm_costaRealHaarFourierCoefficients (f : CostaTorusHaarL2)
    (hf : f ∈ costaHaarLaplacianClosedRealization.domain) :
    Summable (fun n ↦ ‖costaRealHaarFourierCoefficients f n‖) := by
  let b : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
    ⟨_, memℓp_costaRealFourier_unitShift f hf⟩
  let w : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 := ⟨_, memℓp_costaFourier_unitShift_inv⟩
  have h := lp.summable_mul (p := 2) (q := 2)
    (by simpa using Real.HolderConjugate.two_two) b w
  convert! h using 1
  funext n
  have hp : 0 < 1 + costaFourierLaplacianEigenvalue n :=
    add_pos_of_pos_of_nonneg zero_lt_one (costaFourierLaplacianEigenvalue_nonneg n)
  change ‖costaRealHaarFourierCoefficients f n‖ =
    ‖((1 + costaFourierLaplacianEigenvalue n : ℝ) : ℂ) *
      costaRealHaarFourierCoefficients f n‖ * ‖(((1 + costaFourierLaplacianEigenvalue n)⁻¹ : ℝ) : ℂ)‖
  rw [norm_mul, Complex.norm_real, Complex.norm_real]
  simp only [Real.norm_eq_abs]
  rw [abs_of_pos hp,
    abs_of_pos (inv_pos.mpr hp), mul_right_comm, mul_inv_cancel₀ hp.ne', one_mul]

lemma costaComplexFourierCharacter_norm_le_one (n : Fin 2 → ℤ) :
    ‖costaComplexFourierCharacter n‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro q
  change ‖UnitAddTorus.mFourier n (costaSquareTorusCoordinates q)‖ ≤ 1
  exact ((UnitAddTorus.mFourier n).norm_coe_le_norm _).trans_eq
    (UnitAddTorus.mFourier_norm (n := n))

lemma summable_costaContinuousFourierSeries (f : CostaTorusHaarL2)
    (hf : f ∈ costaHaarLaplacianClosedRealization.domain) :
    Summable (fun n ↦ costaRealHaarFourierCoefficients f n • costaComplexFourierCharacter n) := by
  apply Summable.of_norm_bounded (summable_norm_costaRealHaarFourierCoefficients f hf)
  intro n
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (costaComplexFourierCharacter_norm_le_one n)

def costaClosedDomainComplexRepresentative (f : CostaTorusHaarL2) : C(CostaParameterTorus, ℂ) :=
  ∑' n, costaRealHaarFourierCoefficients f n • costaComplexFourierCharacter n

lemma costaComplexFourierCharacter_toLp (n : Fin 2 → ℤ) :
    ContinuousMap.toLp 2 costaTorusHaarProbability ℂ (costaComplexFourierCharacter n) =
      costaHaarComplexFourierBasis n := by
  apply Lp.ext
  exact (ContinuousMap.coeFn_toLp costaTorusHaarProbability (costaComplexFourierCharacter n)).trans
    (costaHaarComplexFourierBasis_ae n).symm

lemma costaClosedDomainComplexRepresentative_toLp (f : CostaTorusHaarL2)
    (hf : f ∈ costaHaarLaplacianClosedRealization.domain) :
    ContinuousMap.toLp 2 costaTorusHaarProbability ℂ (costaClosedDomainComplexRepresentative f) =
      costaHaarL2Complexification f := by
  have h := (ContinuousMap.toLp 2 costaTorusHaarProbability ℂ).hasSum
    (summable_costaContinuousFourierSeries f hf).hasSum
  have h' : HasSum (fun n ↦ costaRealHaarFourierCoefficients f n • costaHaarComplexFourierBasis n)
      (ContinuousMap.toLp 2 costaTorusHaarProbability ℂ (costaClosedDomainComplexRepresentative f)) := by
    simpa only [map_smul, costaComplexFourierCharacter_toLp, costaClosedDomainComplexRepresentative] using! h
  exact h'.unique (costaHaarComplexFourierBasis_hasSum (costaHaarL2Complexification f))

def costaClosedDomainContinuousRepresentative (f : CostaTorusHaarL2) : C(CostaParameterTorus, ℝ) :=
  ⟨fun q ↦ (costaClosedDomainComplexRepresentative f q).re,
    Complex.continuous_re.comp (costaClosedDomainComplexRepresentative f).continuous⟩

lemma costaClosedDomainContinuousRepresentative_toLp (f : CostaTorusHaarL2)
    (hf : f ∈ costaHaarLaplacianClosedRealization.domain) :
    costaContinuousToHaarL2 (costaClosedDomainContinuousRepresentative f) = f := by
  have hF := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) costaTorusHaarProbability
    (costaClosedDomainComplexRepresentative f)
  rw [costaClosedDomainComplexRepresentative_toLp f hf] at hF
  apply Lp.ext
  filter_upwards [costaContinuousToHaarL2_coeFn (costaClosedDomainContinuousRepresentative f),
    hF, Complex.ofRealCLM.coeFn_compLpL f] with q hg hFq hfq
  change costaHaarL2Complexification f q = (f q : ℂ) at hfq
  rw [hg]
  change (costaClosedDomainComplexRepresentative f q).re = f q
  rw [← hFq, hfq]
  rfl


end SteklovLean.Costa
