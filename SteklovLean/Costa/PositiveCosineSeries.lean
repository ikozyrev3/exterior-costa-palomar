module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.LinearAlgebra.CrossProduct
public import SteklovLean.Costa.C2CircleFourier
public import SteklovLean.Costa.FourierModeConvergence

@[expose] public section

/-! # A convergent positive-frequency cosine series with the source mode rule -/
noncomputable section
namespace SteklovLean.Costa
open AddCircle

lemma hasSum_positive_cosine_C2 (f : C(AddCircle (1 : ℝ), ℝ))
    (hf : ContDiff ℝ 2 (fun t : ℝ ↦ f (t : AddCircle (1 : ℝ))))
    (he : ∀ t, f (-t) = f t)
    (hq : ∀ t, f (t + ((1 / 4 : ℝ) : AddCircle (1 : ℝ))) = -f t) (x : ℝ) :
    HasSum (fun n : {n : ℕ // n % 4 = 2} ↦
      2 * (fourierCoeff (fun t ↦ (f t : ℂ)) (n.val : ℤ)).re *
        Real.cos (2 * Real.pi * (n.val : ℝ) * x)) (f (x : AddCircle (1 : ℝ))) := by
  let g : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun t ↦ (f t : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hg : ContDiff ℝ 2 (fun t : ℝ ↦ g (t : AddCircle (1 : ℝ))) :=
    Complex.ofRealCLM.contDiff.comp hf
  have hs := summable_fourierCoeff_C2_circle g hg
  have hzero : fourierCoeff g (0 : ℤ) = 0 :=
    fourierCoeff_quarter_antiperiodic g (fun t ↦ by
      change (f (t + ((1 / 4 : ℝ) : AddCircle (1 : ℝ))) : ℂ) = -(f t : ℂ)
      rw [hq, Complex.ofReal_neg]) 0 (by norm_num)
  have hsum := (has_pointwise_sum_fourier_series_of_summable hs
    (x : AddCircle (1 : ℝ))).nat_add_neg
  simp only [smul_eq_mul, hzero, zero_mul, add_zero] at hsum
  have hpair (n : ℕ) :
      fourierCoeff g (n : ℤ) * fourier (n : ℤ) (x : AddCircle (1 : ℝ)) +
        fourierCoeff g (-(n : ℤ)) * fourier (-(n : ℤ)) (x : AddCircle (1 : ℝ)) =
      ((2 * (fourierCoeff (fun t ↦ (f t : ℂ)) (n : ℤ)).re *
        Real.cos (2 * Real.pi * (n : ℝ) * x) : ℝ) : ℂ) := by
    have hge : (g : AddCircle (1 : ℝ) → ℂ) = fun t ↦ (f t : ℂ) := rfl
    rw [hge]
    simpa only [Int.cast_natCast] using even_real_fourier_cosine_pair f he (n : ℤ) x
  simp_rw [hpair] at hsum
  have hr := Complex.reCLM.hasSum hsum
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hr
  apply (hasSum_subtype_iff_of_support_subset ?_).mpr hr
  intro n hn
  by_contra hmod
  have hz : fourierCoeff (fun t ↦ (f t : ℂ)) (n : ℤ) = 0 := by
    apply fourierCoeff_quarter_antiperiodic _ (fun t ↦ by simp only [hq, Complex.ofReal_neg])
    exact_mod_cast hmod
  exact hn (by simp [hz])

/-- The physical angular variable is phi=2*pi*x; the resulting summands
are exactly the cos(n*phi) terms in the source statement. -/
lemma hasSum_positive_cosine_angle_C2 (f : C(AddCircle (1 : ℝ), ℝ))
    (hf : ContDiff ℝ 2 (fun t : ℝ ↦ f (t : AddCircle (1 : ℝ))))
    (he : ∀ t, f (-t) = f t)
    (hq : ∀ t, f (t + ((1 / 4 : ℝ) : AddCircle (1 : ℝ))) = -f t) (φ : ℝ) :
    HasSum (fun n : {n : ℕ // n % 4 = 2} ↦
      2 * (fourierCoeff (fun t ↦ (f t : ℂ)) (n.val : ℤ)).re * Real.cos ((n.val : ℝ) * φ))
      (f ((φ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) := by
  have h := hasSum_positive_cosine_C2 f hf he hq (φ / (2 * Real.pi))
  have ha (n : ℕ) : 2 * Real.pi * (n : ℝ) * (φ / (2 * Real.pi)) = (n : ℝ) * φ := by
    field_simp [Real.pi_ne_zero]
  simpa only [ha] using h

end SteklovLean.Costa
