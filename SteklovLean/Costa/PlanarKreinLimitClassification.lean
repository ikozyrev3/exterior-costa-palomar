module

public import SteklovLean.Costa.PlanarCosineCoefficientBounds
public import SteklovLean.Costa.PlanarLogPolarFourierODE
public import SteklovLean.Costa.PositiveCosineSeries
public import SteklovLean.Costa.RadialEulerModes

@[expose] public section

/-! # The two-sided planar Krein limit for actual Costa Fourier coefficients

This file connects the article's actual planar harmonic field, its normalized
Haar cosine coefficients, and the elementary logarithmic-radius mode
classification. The pointwise mode coefficients are not formal parameters.
-/
noncomputable section

namespace SteklovLean.Costa

open AddCircle Complex
open MeasureTheory InnerProductSpace
open scoped Topology ContDiff ComplexConjugate

lemma integrable_addCircleOne_continuous (g : C(AddCircle (1 : ℝ), ℂ)) :
    Integrable (g : AddCircle (1 : ℝ) → ℂ) haarAddCircle := by
  simpa only [IntegrableOn, Measure.restrict_univ] using
    g.continuous.continuousOn.integrableOn_compact (μ := haarAddCircle) isCompact_univ

/-- The actual Haar Fourier coefficient is a bounded linear functional on
continuous circle readouts. -/
def fourierCoeffAddCircleOneCLM (n : ℤ) :
    C(AddCircle (1 : ℝ), ℂ) →L[ℂ] ℂ := by
  let L : C(AddCircle (1 : ℝ), ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g ↦ fourierCoeff (g : AddCircle (1 : ℝ) → ℂ) n
      map_add' := by
        intro g h
        exact congrFun (fourierCoeff.add (integrable_addCircleOne_continuous g)
          (integrable_addCircleOne_continuous h)) n
      map_smul' := by
        intro c g
        exact fourierCoeff.const_smul (g : AddCircle (1 : ℝ) → ℂ) c n }
  exact L.mkContinuous 1 (by
    intro g
    change ‖fourierCoeff (g : AddCircle (1 : ℝ) → ℂ) n‖ ≤ 1 * ‖g‖
    simpa using norm_circle_fourierCoeff_le g n)

lemma continuous_fourierCoeff_of_joint_continuous
    {F : ℝ → AddCircle (1 : ℝ) → ℂ}
    (hF : Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦ F p.1 p.2)) (n : ℤ) :
    Continuous (fun t ↦ fourierCoeff (F t) n) := by
  let G : ℝ → C(AddCircle (1 : ℝ), ℂ) := fun t ↦
    ⟨F t, hF.comp (Continuous.prodMk_right t)⟩
  have hG : Continuous G := by
    have huncurry : Continuous (Function.uncurry fun t θ ↦ G t θ) := by
      change Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦ F p.1 p.2)
      exact hF
    exact ContinuousMap.continuous_of_continuous_uncurry G huncurry
  have hcoeff : Continuous (fun t ↦ fourierCoeffAddCircleOneCLM n (G t)) :=
    (fourierCoeffAddCircleOneCLM n).continuous.comp hG
  change Continuous (fun t ↦ fourierCoeff (G t) n)
  exact hcoeff

/-- C² regularity of the actual punctured-plane field gives C² regularity of
each actual logarithmic-radius cosine coefficient. Continuity of the
coefficient jets follows from the joint continuity of the planar jets and the
bounded Haar Fourier functional. -/
theorem contDiff_planarCosineCoefficient_logRadius_of_C2On
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 2 f ({0}ᶜ : Set ℂ)) (n : ℕ) :
    ContDiff ℝ 2 (fun t ↦ planarCosineCoefficient f (Real.exp t) n) := by
  obtain ⟨hreadout, hfirst, hsecond, hderiv, hsecondDeriv⟩ :=
    planarLogRadiusC2Jets hf
  let A : ℝ → ℝ := fun t ↦ planarCosineCoefficient f (Real.exp t) n
  let B : ℝ → ℝ := fun t ↦ 2 *
    (fourierCoeff (planarLogRadiusFirstJet f t) (n : ℤ)).re
  let C : ℝ → ℝ := fun t ↦ 2 *
    (fourierCoeff (planarLogRadiusSecondJet f t) (n : ℤ)).re
  have hA : ∀ t, HasDerivAt A (B t) t := by
    intro t
    exact hasDerivAt_planarCosineCoefficient_logRadius
      hreadout hfirst hderiv
  have hB : ∀ t, HasDerivAt B (C t) t := by
    intro t
    have hcoef := hasDerivAt_fourierCoeff_addCircleOne
      (n := (n : ℤ)) (t := t)
      (F := fun s θ ↦ planarLogRadiusFirstJet f s θ)
      (ft := fun s θ ↦ planarLogRadiusSecondJet f s θ)
      hfirst hsecond hsecondDeriv
    have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcoef
    have hreal' : HasDerivAt
        (fun s ↦ (fourierCoeff (planarLogRadiusFirstJet f s) (n : ℤ)).re)
        ((fourierCoeff (planarLogRadiusSecondJet f t) (n : ℤ)).re) t := by
      have hfun : (fun s : ℝ ↦
          (fourierCoeff (planarLogRadiusFirstJet f s) (n : ℤ)).re) =
          Complex.reCLM ∘ (fun s ↦
            fourierCoeff (planarLogRadiusFirstJet f s) (n : ℤ)) := by
        funext s
        rfl
      rw [hfun]
      exact hreal
    simpa [B, C] using hreal'.const_mul 2
  have hC : Continuous C := by
    have hc := continuous_fourierCoeff_of_joint_continuous
      hsecond (n : ℤ)
    simpa [C] using (Complex.continuous_re.comp hc).const_mul 2
  have hBdiff : Differentiable ℝ B := fun t ↦ (hB t).differentiableAt
  have hBderiv : deriv B = C := by
    funext t
    exact (hB t).deriv
  have hBcd : ContDiff ℝ 1 B := by
    rw [contDiff_one_iff_deriv]
    exact ⟨hBdiff, by rw [hBderiv]; exact hC⟩
  have hAdiff : Differentiable ℝ A := fun t ↦ (hA t).differentiableAt
  have hAderiv : deriv A = B := by
    funext t
    exact (hA t).deriv
  have hAcd : ContDiff ℝ 2 A := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨hAdiff, ?_, ?_⟩
    · simp
    · simpa only [hAderiv] using hBcd
  simpa [A] using hAcd

/-- Every actual planar cosine mode above frequency one vanishes under the
two-sided linear growth bound, once the field is harmonic on the punctured
plane. -/
theorem planarCosineCoefficient_eq_zero_of_harmonic_two_sided_linear_growth
    {f : ℂ → ℝ} (hf : HarmonicOnNhd f ({0}ᶜ : Set ℂ))
    {C : ℝ} (hbound : ∀ z, |f z| ≤ C * ‖z‖)
    (n : ℕ) (hn : 1 < (n : ℝ)) :
    ∀ r, 0 < r → planarCosineCoefficient f r n = 0 := by
  let A : ℝ → ℝ := fun t ↦ planarCosineCoefficient f (Real.exp t) n
  have hreg : ContDiff ℝ 2 A := by
    simpa [A] using contDiff_planarCosineCoefficient_logRadius_of_C2On hf.contDiffOn n
  have hODE : ∀ t, deriv (deriv A) t = (n : ℝ) ^ 2 * A t := by
    intro t
    have h := hasDerivAt_deriv_planarCosineCoefficient_logRadius_eq_of_harmonic hf t n
    exact h.deriv
  have hboundA : ∀ t, |A t| ≤ 2 * C * Real.exp t := by
    intro t
    obtain ⟨hreadout, _, _, _, _⟩ := planarLogRadiusC2Jets hf.contDiffOn
    have hcontComplex := hreadout.comp (Continuous.prodMk_right t)
    have hcontComplex' : Continuous
        (fun x : AddCircle (1 : ℝ) ↦
          (f (planeCirclePoint (Real.exp t) x) : ℂ)) := by
      convert hcontComplex using 1
      funext x
      rfl
    have hcont' : Continuous (fun x : AddCircle (1 : ℝ) ↦
        Complex.re (f (planeCirclePoint (Real.exp t) x) : ℂ)) :=
      Complex.continuous_re.comp hcontComplex'
    have hcont : Continuous
        (fun x : AddCircle (1 : ℝ) ↦ f (planeCirclePoint (Real.exp t) x)) := by
      convert hcont' using 1
    have hcoeff := abs_planarCosineCoefficient_le_of_linear_growth
      (n := n)
      (le_of_lt (Real.exp_pos t)) hcont hbound
    simpa [A] using hcoeff
  obtain ⟨A₀, B₀, hrepr⟩ := exists_exp_mode_decomposition
    (ne_of_gt (lt_trans one_pos hn)) hreg hODE
  have hzero := exp_mode_zero_of_two_sided_linear_growth hn hrepr hboundA
  intro r hr
  have h := hzero (Real.log r)
  simpa [A, Real.exp_log hr] using h


lemma planarCircleReadout_zero_of_harmonic_growth_symmetry
    {f : ℂ → ℝ} (hf : HarmonicOnNhd f ({0}ᶜ : Set ℂ))
    {C : ℝ} (hbound : ∀ z, |f z| ≤ C * ‖z‖)
    (hconj : ∀ z, f (conj z) = f z)
    (hdiag : ∀ z, f (I * conj z) = -f z)
    {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    f ((r : ℂ) * Complex.exp ((φ : ℂ) * I)) = 0 := by
  let v : C(AddCircle (1 : ℝ), ℝ) :=
    ⟨fun θ ↦ f (planeCirclePoint r θ), by
      obtain ⟨hreadout, _, _, _, _⟩ := planarLogRadiusC2Jets hf.contDiffOn
      have hθ := hreadout.comp (Continuous.prodMk_right (Real.log r))
      have hθ' : Continuous (fun θ : AddCircle (1 : ℝ) ↦
          (f (planeCirclePoint r θ) : ℂ)) := by
        convert hθ using 1
        funext θ
        simp [planarLogRadiusCirclePoint, Real.exp_log hr]
      exact (Complex.continuous_re.comp hθ').congr fun θ ↦ by simp⟩
  have hcurve : ContDiff ℝ 2
      (fun t : ℝ ↦ planeCirclePoint r (t : AddCircle (1 : ℝ))) := by
    change ContDiff ℝ 2
      (fun t : ℝ ↦ (r : ℂ) * fourier 1 (t : AddCircle (1 : ℝ)))
    have hcurveEq : (fun t : ℝ ↦ (r : ℂ) * fourier 1 (t : AddCircle (1 : ℝ))) =
        (fun t : ℝ ↦ (r : ℂ) * Complex.exp
          ((2 * (Real.pi : ℂ) * I) * (t : ℂ))) := by
      funext t
      simp only [fourier_coe_apply]
      norm_num
    rw [hcurveEq]
    have ht : ContDiff ℝ ⊤ (fun t : ℝ ↦ (t : ℂ)) := Complex.ofRealCLM.contDiff
    have he : ContDiff ℝ ⊤ (fun t : ℝ ↦
        Complex.exp ((2 * (Real.pi : ℂ) * I) * (t : ℂ))) :=
      (contDiff_const.mul ht).cexp
    exact (contDiff_const.mul he).of_le (by norm_num)
  have hnonzero (t : ℝ) :
      planeCirclePoint r (t : AddCircle (1 : ℝ)) ∈ ({0}ᶜ : Set ℂ) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hz
    have hnorm := congrArg norm hz
    simp [norm_planeCirclePoint, abs_of_pos hr, norm_zero] at hnorm
    exact (ne_of_gt hr) hnorm
  have hvC2 : ContDiff ℝ 2
      (fun t : ℝ ↦ v (t : AddCircle (1 : ℝ))) := by
    change ContDiff ℝ 2
      (fun t : ℝ ↦ f (planeCirclePoint r (t : AddCircle (1 : ℝ))))
    exact hf.contDiffOn.comp_contDiff hcurve hnonzero
  have hrot : ∀ z, f (I * z) = -f z := by
    intro z
    have h := hdiag (conj z)
    simpa [RCLike.conj_conj, hconj z] using h
  have heven (x : AddCircle (1 : ℝ)) : v (-x) = v x := by
    change f (planeCirclePoint r (-x)) = f (planeCirclePoint r x)
    rw [planeCirclePoint_neg]
    exact hconj _
  have hquarter (x : AddCircle (1 : ℝ)) :
      v (x + ((1 / 4 : ℝ) : AddCircle (1 : ℝ))) = -v x := by
    change f (planeCirclePoint r (x + ((1 / 4 : ℝ) : AddCircle (1 : ℝ)))) =
      -f (planeCirclePoint r x)
    rw [planeCirclePoint_quarter]
    exact hrot _
  have hseries := hasSum_positive_cosine_angle_C2 v hvC2 heven hquarter φ
  have hmodezero : ∀ k : {n : ℕ // n % 4 = 2},
      planarCosineCoefficient f r k.val = 0 := by
    intro k
    have hn : 1 < (k.val : ℝ) := by
      have hn' : 1 < k.val := by omega
      exact_mod_cast hn'
    exact planarCosineCoefficient_eq_zero_of_harmonic_two_sided_linear_growth
      hf hbound k.val hn r hr
  have hseries0 : HasSum (fun _ : {n : ℕ // n % 4 = 2} ↦ (0 : ℝ))
      (v ((φ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) := by
    apply HasSum.congr_fun hseries
    intro k
    have hz := hmodezero k
    change 2 * (fourierCoeff
      (fun x ↦ (f (planeCirclePoint r x) : ℂ)) (k.val : ℤ)).re = 0 at hz
    change 0 = 2 * (fourierCoeff
      (fun x ↦ (f (planeCirclePoint r x) : ℂ)) (k.val : ℤ)).re *
        Real.cos ((k.val : ℝ) * φ)
    rw [hz]
    simp
  have hvzero := hseries0.unique hasSum_zero
  have hpoint : f (planeCirclePoint r
      ((φ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) = 0 := by
    simpa [v] using hvzero
  simpa only [planeCirclePoint_angle] using hpoint

/-- The complete punctured-plane model in part (c) of `lem:limits`:
harmonicity, the article's two Costa symmetries, and two-sided linear growth
force the actual scalar field to vanish. -/
theorem planar_harmonic_zero_of_two_sided_linear_growth_and_global_symmetry
    {f : ℂ → ℝ} (hf : HarmonicOnNhd f ({0}ᶜ : Set ℂ))
    {C : ℝ} (hbound : ∀ z, |f z| ≤ C * ‖z‖)
    (hconj : ∀ z, f (conj z) = f z)
    (hdiag : ∀ z, f (I * conj z) = -f z) :
    ∀ z, f z = 0 := by
  intro z
  by_cases hz : z = 0
  · subst z
    have h := hbound 0
    simp at h
    exact h
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hcircle := planarCircleReadout_zero_of_harmonic_growth_symmetry
      hf hbound hconj hdiag hr (Complex.arg z)
    have hpolar : (‖z‖ : ℂ) * Complex.exp (Complex.arg z * I) = z :=
      norm_mul_exp_arg_mul_I z
    rw [hpolar] at hcircle
    exact hcircle

end SteklovLean.Costa
