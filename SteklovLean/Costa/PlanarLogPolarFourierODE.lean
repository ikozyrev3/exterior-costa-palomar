module

public import SteklovLean.Costa.CircleDerivativeCoefficients
public import SteklovLean.Costa.PlanarLogPolarHarmonicity

@[expose] public section

/-! # Angular differentiation of actual Costa circle readouts

This file connects the polar Laplace identity to Fourier coefficients on the
unit-period circle used by the Costa cosine coefficients. -/

noncomputable section

namespace SteklovLean.Costa

open Filter AddCircle InnerProductSpace
open scoped Topology ContDiff


/-- Angular second jet of an actual planar scalar field. -/
def planarLogAngleSecondJet (f : ℂ → ℝ) (t : ℝ)
    (θ : AddCircle (1 : ℝ)) : ℂ :=
  (planarLogAngleSecondScalar f (planarLogRadiusCirclePoint t θ) : ℂ)

lemma hasDerivAt_planeCirclePoint (r x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ planeCirclePoint r (y : AddCircle (1 : ℝ)))
      ((2 * Real.pi * Complex.I) * planeCirclePoint r (x : AddCircle (1 : ℝ))) x := by
  have h := hasDerivAt_fourier (1 : ℝ) (1 : ℤ) x
  simpa [planeCirclePoint, mul_comm, mul_left_comm, mul_assoc] using
    h.const_mul (r : ℂ)

lemma planeCirclePoint_ne_zero {r : ℝ} (hr : r ≠ 0)
    (θ : AddCircle (1 : ℝ)) : planeCirclePoint r θ ≠ 0 := by
  intro hz
  have hn := congrArg norm hz
  rw [norm_planeCirclePoint, norm_zero] at hn
  exact hr (abs_eq_zero.mp hn)

/-- The angular derivative of the actual planar readout is computed from the
real Fréchet derivative of `f`; the factor `2π` comes from the unit-period
circle coordinate. -/
theorem hasDerivAt_planarCircleReadout_angle_of_C2On
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 2 f ({0}ᶜ : Set ℂ))
    {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (f (planeCirclePoint r (y : AddCircle (1 : ℝ))) : ℂ))
      ((2 * Real.pi : ℝ) *
        (planarLogAngleFirstScalar f (planeCirclePoint r (x : AddCircle (1 : ℝ))) : ℂ)) x := by
  let z := planeCirclePoint r (x : AddCircle (1 : ℝ))
  have hz : z ∈ ({0}ᶜ : Set ℂ) := planeCirclePoint_ne_zero hr _
  have hU : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hfat : ContDiffAt ℝ 2 f z := hf.contDiffAt (hU.mem_nhds hz)
  have hp := hasDerivAt_planeCirclePoint r x
  have hcomp := (hfat.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x hp
  have hcomplex := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hcomp
  have hvel : (2 * Real.pi * Complex.I) * z = (2 * Real.pi : ℝ) • (Complex.I * z) := by
    rw [Complex.real_smul]
    push_cast
    ring
  have hderiv : Complex.ofRealCLM (fderiv ℝ f z ((2 * Real.pi * Complex.I) * z)) =
      ((2 * Real.pi : ℝ) * (planarLogAngleFirstScalar f z) : ℂ) := by
    rw [hvel, map_smul]
    simp [planarLogAngleFirstScalar, Complex.ofReal_mul]
  change HasDerivAt
    ((Complex.ofRealCLM ∘ f) ∘ (fun y : ℝ ↦ planeCirclePoint r (y : AddCircle (1 : ℝ))))
    _ x
  rw [← hderiv]
  exact hcomplex

lemma planarLogAngleFirstScalar_contDiffOn {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ 2 f ({0}ᶜ : Set ℂ)) :
    ContDiffOn ℝ 1 (planarLogAngleFirstScalar f) ({0}ᶜ : Set ℂ) := by
  let U : Set ℂ := {0}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  have hDf : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have hvec : ContDiffOn ℝ 1 (fun z : ℂ ↦ Complex.I * z) U := by fun_prop
  unfold planarLogAngleFirstScalar
  exact hDf.clm_apply hvec

/-- The actual angular first jet differentiates to the actual angular second
jet, again with the unit-period `2π` scale. -/
theorem hasDerivAt_planarAngleFirstReadout_of_C2On
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 2 f ({0}ᶜ : Set ℂ))
    {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ planarLogAngleFirstScalar f (planeCirclePoint r (y : AddCircle (1 : ℝ))))
      ((2 * Real.pi : ℝ) *
        planarLogAngleSecondScalar f (planeCirclePoint r (x : AddCircle (1 : ℝ)))) x := by
  let z := planeCirclePoint r (x : AddCircle (1 : ℝ))
  have hz : z ∈ ({0}ᶜ : Set ℂ) := planeCirclePoint_ne_zero hr _
  have hU : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hq : ContDiffOn ℝ 1 (planarLogAngleFirstScalar f) ({0}ᶜ : Set ℂ) :=
    planarLogAngleFirstScalar_contDiffOn hf
  have hqat : ContDiffAt ℝ 1 (planarLogAngleFirstScalar f) z :=
    hq.contDiffAt (hU.mem_nhds hz)
  have hp := hasDerivAt_planeCirclePoint r x
  have hcomp :=
    (hqat.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x hp
  have hvel : (2 * Real.pi * Complex.I) * z = (2 * Real.pi : ℝ) • (Complex.I * z) := by
    rw [Complex.real_smul]
    push_cast
    ring
  have hderiv :
      fderiv ℝ (planarLogAngleFirstScalar f) z ((2 * Real.pi * Complex.I) * z) =
        (2 * Real.pi : ℝ) * planarLogAngleSecondScalar f z := by
    rw [hvel, map_smul]
    simp [planarLogAngleSecondScalar]
  change HasDerivAt
    (planarLogAngleFirstScalar f ∘ (fun y : ℝ ↦ planeCirclePoint r (y : AddCircle (1 : ℝ))))
    _ x
  rw [← hderiv]
  exact hcomp

lemma planarLogAngleSecondScalar_continuousOn {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ 2 f ({0}ᶜ : Set ℂ)) :
    ContinuousOn (planarLogAngleSecondScalar f) ({0}ᶜ : Set ℂ) := by
  let U : Set ℂ := {0}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  have hq : ContDiffOn ℝ 1 (planarLogAngleFirstScalar f) U :=
    planarLogAngleFirstScalar_contDiffOn hf
  have hDq : ContinuousOn (fderiv ℝ (planarLogAngleFirstScalar f)) U :=
    hq.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hvec : ContinuousOn (fun z : ℂ ↦ Complex.I * z) U :=
    continuousOn_const.mul continuousOn_id
  unfold planarLogAngleSecondScalar
  exact hDq.clm_apply hvec

lemma planarLogAngleFirstScalar_continuousOn {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ 2 f ({0}ᶜ : Set ℂ)) :
    ContinuousOn (planarLogAngleFirstScalar f) ({0}ᶜ : Set ℂ) :=
  (planarLogAngleFirstScalar_contDiffOn hf).continuousOn

/-- The coefficient of the angular second jet on the unit-period circle is
the exact `-n²` symbol after accounting for the `2π` coordinate scale. -/
theorem fourierCoeff_planarLogAngleSecondJet_eq
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 2 f ({0}ᶜ : Set ℂ))
    {t : ℝ} (ht : Real.exp t ≠ 0) (n : ℤ) :
    fourierCoeff (planarLogAngleSecondJet f t) n =
      -((n : ℂ) ^ 2) *
        fourierCoeff (fun θ ↦ (f (planarLogRadiusCirclePoint t θ) : ℂ)) n := by
  let r := Real.exp t
  have hr : r ≠ 0 := ht
  obtain ⟨hreadout, _, _, _, _⟩ := planarLogRadiusC2Jets hf
  have hslice : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      (f (planarLogRadiusCirclePoint t θ) : ℂ)) :=
    hreadout.comp (continuous_const.prodMk continuous_id)
  have hp : Continuous (planarLogRadiusCirclePoint t) := by
    change Continuous (fun θ ↦ (Real.exp t : ℂ) * fourier 1 θ)
    exact continuous_const.mul (fourier 1).continuous
  have hpointOn : ContinuousOn (planarLogRadiusCirclePoint t) Set.univ := hp.continuousOn
  have hnonzero (θ : AddCircle (1 : ℝ)) :
      planarLogRadiusCirclePoint t θ ∈ ({0}ᶜ : Set ℂ) :=
    planeCirclePoint_ne_zero hr θ
  have hfirstOn : ContinuousOn (planarLogAngleFirstScalar f ∘ planarLogRadiusCirclePoint t)
      Set.univ :=
    (planarLogAngleFirstScalar_continuousOn hf).comp hpointOn
      (by intro θ _; exact hnonzero θ)
  have hsecondOn : ContinuousOn (planarLogAngleSecondScalar f ∘ planarLogRadiusCirclePoint t)
      Set.univ :=
    (planarLogAngleSecondScalar_continuousOn hf).comp hpointOn
      (by intro θ _; exact hnonzero θ)
  have hfirstCont : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      (planarLogAngleFirstScalar f (planarLogRadiusCirclePoint t θ) : ℂ)) := by
    exact continuousOn_univ.mp
      (Complex.continuous_ofReal.continuousOn.comp hfirstOn
        (by intro θ _; exact Set.mem_univ _))
  have hsecondCont : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      (planarLogAngleSecondScalar f (planarLogRadiusCirclePoint t θ) : ℂ)) := by
    exact continuousOn_univ.mp
      (Complex.continuous_ofReal.continuousOn.comp hsecondOn
        (by intro θ _; exact Set.mem_univ _))
  have hfirstRealCont : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      planarLogAngleFirstScalar f (planarLogRadiusCirclePoint t θ)) :=
    continuousOn_univ.mp hfirstOn
  have hsecondRealCont : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      planarLogAngleSecondScalar f (planarLogRadiusCirclePoint t θ)) :=
    continuousOn_univ.mp hsecondOn
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨_, hslice⟩
  let G : C(AddCircle (1 : ℝ), ℂ) := ⟨
    fun θ ↦ (((2 * Real.pi : ℝ) *
      planarLogAngleFirstScalar f (planarLogRadiusCirclePoint t θ) : ℝ) : ℂ), by
      exact Complex.continuous_ofReal.comp (continuous_const.mul hfirstRealCont)
    ⟩
  let H : C(AddCircle (1 : ℝ), ℂ) := ⟨
    fun θ ↦ (2 * Real.pi : ℂ) ^ 2 *
      (planarLogAngleSecondScalar f (planarLogRadiusCirclePoint t θ) : ℂ), by
      exact continuous_const.mul hsecondCont
    ⟩
  have hFG (x : ℝ) : HasDerivAt (fun y : ℝ ↦ F (y : AddCircle (1 : ℝ)))
      (G (x : AddCircle (1 : ℝ))) x := by
    change HasDerivAt
      (fun y : ℝ ↦ (f (planarLogRadiusCirclePoint t (y : AddCircle (1 : ℝ))) : ℂ))
      (((2 * Real.pi : ℝ) *
        planarLogAngleFirstScalar f (planarLogRadiusCirclePoint t (x : AddCircle (1 : ℝ))) : ℝ) : ℂ) x
    simpa [planarLogRadiusCirclePoint, Complex.ofReal_mul, mul_comm] using
      hasDerivAt_planarCircleReadout_angle_of_C2On hf ht x
  have hGH (x : ℝ) : HasDerivAt (fun y : ℝ ↦ G (y : AddCircle (1 : ℝ)))
      (H (x : AddCircle (1 : ℝ))) x := by
    have hq := hasDerivAt_planarAngleFirstReadout_of_C2On hf ht x
    have hscaled := hq.const_mul (2 * Real.pi)
    have hcast := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hscaled
    have hderiv : Complex.ofRealCLM ((2 * Real.pi) * ((2 * Real.pi) *
        planarLogAngleSecondScalar f (planeCirclePoint (Real.exp t) (x : AddCircle (1 : ℝ))))) =
        (2 * Real.pi : ℂ) ^ 2 *
          (planarLogAngleSecondScalar f (planeCirclePoint (Real.exp t) (x : AddCircle (1 : ℝ))) : ℂ) := by
      simp [Complex.ofReal_mul]
      ring
    have hcast' := hcast.congr_deriv hderiv
    change HasDerivAt
      (Complex.ofRealCLM ∘ fun y : ℝ ↦ (2 * Real.pi) *
        planarLogAngleFirstScalar f (planeCirclePoint (Real.exp t) (y : AddCircle (1 : ℝ))))
      ((2 * Real.pi : ℂ) ^ 2 *
        (planarLogAngleSecondScalar f (planeCirclePoint (Real.exp t) (x : AddCircle (1 : ℝ))) : ℂ)) x
    exact hcast'
  have hfourier := circle_readout_second_derivative_coeff F G H hFG hGH n
  let c : ℂ := (2 * Real.pi : ℂ) ^ 2
  have hc : c ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)
  have hHcoeff : fourierCoeff H n = c *
      fourierCoeff (planarLogAngleSecondJet f t) n := by
    dsimp [H, c, planarLogAngleSecondJet]
    exact fourierCoeff.const_mul (planarLogAngleSecondJet f t) c n
  have hFcoeff : fourierCoeff F n =
      fourierCoeff (fun θ ↦ (f (planarLogRadiusCirclePoint t θ) : ℂ)) n := rfl
  have hpolynomial : -((2 * Real.pi * (n : ℂ)) ^ 2) * fourierCoeff F n =
      c * (-((n : ℂ) ^ 2) * fourierCoeff F n) := by
    dsimp [c]
    ring
  apply (mul_left_cancel₀ hc)
  calc
    c * fourierCoeff (planarLogAngleSecondJet f t) n = fourierCoeff H n := hHcoeff.symm
    _ = -((2 * Real.pi * (n : ℂ)) ^ 2) * fourierCoeff F n := hfourier
    _ = c * (-((n : ℂ) ^ 2) * fourierCoeff F n) := hpolynomial

/-- A harmonic planar field satisfies the exact radial Fourier mode equation
on every positive Costa circle. -/
theorem fourierCoeff_planarLogRadiusSecondJet_eq_of_harmonicAt
    {f : ℂ → ℝ} (hfC2 : ContDiffOn ℝ 2 f ({0}ᶜ : Set ℂ))
    (t : ℝ) (n : ℤ)
    (hHarmonic : ∀ θ, HarmonicAt f (planarLogRadiusCirclePoint t θ)) :
    fourierCoeff (planarLogRadiusSecondJet f t) n =
      (n : ℂ) ^ 2 *
        fourierCoeff (fun θ ↦ (f (planarLogRadiusCirclePoint t θ) : ℂ)) n := by
  have hangle := fourierCoeff_planarLogAngleSecondJet_eq
    hfC2 (t := t) (Real.exp_ne_zero t) n
  have hreadout : (fun θ : AddCircle (1 : ℝ) ↦ planarLogAngleSecondJet f t θ) =
      (fun θ ↦ -planarLogRadiusSecondJet f t θ) := by
    funext θ
    change (planarLogAngleSecondScalar f (planarLogRadiusCirclePoint t θ) : ℂ) =
      -(planarLogRadiusSecondScalar f (planarLogRadiusCirclePoint t θ) : ℂ)
    have hz : planarLogRadiusCirclePoint t θ ≠ 0 := by
      exact planeCirclePoint_ne_zero (Real.exp_ne_zero t) θ
    have hpolar := planarLogRadius_harmonic_polar_identity_of_harmonicAt
      hfC2 hz (hHarmonic θ)
    have hreal : planarLogAngleSecondScalar f (planarLogRadiusCirclePoint t θ) =
        -planarLogRadiusSecondScalar f (planarLogRadiusCirclePoint t θ) := by
      linarith
    simpa using congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
  have hangle' : fourierCoeff (planarLogAngleSecondJet f t) n =
      -fourierCoeff (planarLogRadiusSecondJet f t) n := by
    change fourierCoeff (fun θ ↦ planarLogAngleSecondJet f t θ) n =
      -fourierCoeff (planarLogRadiusSecondJet f t) n
    rw [hreadout]
    simpa using fourierCoeff.const_mul (planarLogRadiusSecondJet f t) (-1) n
  have hcoef : -fourierCoeff (planarLogRadiusSecondJet f t) n =
      -((n : ℂ) ^ 2) *
        fourierCoeff (fun θ ↦ (f (planarLogRadiusCirclePoint t θ) : ℂ)) n := by
    calc
      -fourierCoeff (planarLogRadiusSecondJet f t) n =
          fourierCoeff (planarLogAngleSecondJet f t) n := hangle'.symm
      _ = _ := hangle
  exact neg_injective (by simpa using hcoef)


/-- The article's real cosine coefficient therefore solves the genuine
`aₙ'' = n² aₙ` equation in logarithmic radius, with differentiability derived
from `C²` regularity on the punctured plane. -/
theorem hasDerivAt_deriv_planarCosineCoefficient_logRadius_eq_of_harmonicAt
    {f : ℂ → ℝ} (hfC2 : ContDiffOn ℝ 2 f ({0}ᶜ : Set ℂ))
    (t : ℝ) (n : ℕ)
    (hHarmonic : ∀ θ, HarmonicAt f (planarLogRadiusCirclePoint t θ)) :
    HasDerivAt
      (fun s ↦ deriv (fun x ↦ planarCosineCoefficient f (Real.exp x) n) s)
      ((n : ℝ) ^ 2 * planarCosineCoefficient f (Real.exp t) n) t := by
  have hradial := hasDerivAt_deriv_planarCosineCoefficient_logRadius_of_C2On
    hfC2 t n
  have hmode := fourierCoeff_planarLogRadiusSecondJet_eq_of_harmonicAt
    hfC2 t (n : ℤ) hHarmonic
  have hreal :
      (fourierCoeff (planarLogRadiusSecondJet f t) (n : ℤ)).re =
        (n : ℝ) ^ 2 *
          (fourierCoeff (fun θ ↦ (f (planarLogRadiusCirclePoint t θ) : ℂ)) (n : ℤ)).re := by
    have hn : (((n : ℤ) : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    have hnre : ((((n : ℤ) : ℂ) ^ 2).re) = (n : ℝ) ^ 2 := by
      rw [hn]
      exact Complex.ofReal_re _
    have hnim : ((((n : ℤ) : ℂ) ^ 2).im) = 0 := by
      rw [hn]
      exact Complex.ofReal_im _
    have hre := congrArg Complex.re hmode
    rw [Complex.mul_re] at hre
    rw [hnre, hnim, zero_mul, sub_zero] at hre
    simpa using hre
  have hvalue : 2 * (fourierCoeff (planarLogRadiusSecondJet f t) (n : ℤ)).re =
      (n : ℝ) ^ 2 * planarCosineCoefficient f (Real.exp t) n := by
    rw [hreal]
    simp only [planarCosineCoefficient, planarLogRadiusCirclePoint]
    ring
  exact hradial.congr_deriv hvalue

/-- A harmonic punctured-plane field gives the actual cosine-coefficient ODE
on each positive circle. -/
theorem hasDerivAt_deriv_planarCosineCoefficient_logRadius_eq_of_harmonic
    {f : ℂ → ℝ} (hf : HarmonicOnNhd f ({0}ᶜ : Set ℂ))
    (t : ℝ) (n : ℕ) :
    HasDerivAt
      (fun s ↦ deriv (fun x ↦ planarCosineCoefficient f (Real.exp x) n) s)
      ((n : ℝ) ^ 2 * planarCosineCoefficient f (Real.exp t) n) t := by
  apply hasDerivAt_deriv_planarCosineCoefficient_logRadius_eq_of_harmonicAt
    hf.contDiffOn t n
  intro θ
  exact hf _ (planeCirclePoint_ne_zero (Real.exp_ne_zero t) θ)

end SteklovLean.Costa
