module

public import SteklovLean.Costa.HessianComposition
public import SteklovLean.Costa.PlanarCosineRadialDifferentiation
public import SteklovLean.HarmonicPunctureGradient

@[expose] public section

/-! # Harmonicity in logarithmic polar coordinates

The logarithmic polar chart is the literal analytic exponential cover. The
radial and angular second jets below are computed from the planar Fréchet
derivatives; the polar Laplace relation follows from harmonicity, rather than
being assumed as coefficient data.
-/
noncomputable section

namespace SteklovLean.Costa

open Filter InnerProductSpace
open scoped Topology ContDiff Laplacian

/-- The radian-angle first derivative of a planar scalar field. -/
def planarLogAngleFirstScalar (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ f z (Complex.I * z)

/-- The radian-angle second derivative, including the acceleration of the
rotating planar coordinate. -/
def planarLogAngleSecondScalar (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (planarLogAngleFirstScalar f) z (Complex.I * z)

lemma harmonicAt_hessian_trace {g : ℂ → ℝ} {w : ℂ}
    (hg : HarmonicAt g w) :
    fderiv ℝ (fun y ↦ fderiv ℝ g y (1 : ℂ)) w (1 : ℂ) +
      fderiv ℝ (fun y ↦ fderiv ℝ g y Complex.I) w Complex.I = 0 := by
  have hLap : (Δ g) w = 0 := hg.2.self_of_nhds
  have hLap' := hLap
  rw [laplacian_eq_iteratedFDeriv_complexPlane] at hLap'
  rw [hessian_diagonal_eq_iteratedFDeriv_two hg.1 (1 : ℂ),
    hessian_diagonal_eq_iteratedFDeriv_two hg.1 Complex.I]
  exact hLap'

/-- A harmonic planar field has the exact polar identity
`u_tt + u_phiphi = 0` in logarithmic radius and radian angle. Both jets are
the actual derivatives of the same planar field on `ℂ \ {0}`. -/
theorem planarLogRadius_harmonic_polar_identity_of_harmonicAt {f : ℂ → ℝ}
    (hfC2 : ContDiffOn ℝ 2 f ({0}ᶜ : Set ℂ))
    {z : ℂ} (hz : z ≠ 0) (hHarmonic : HarmonicAt f z) :
    planarLogRadiusSecondScalar f z + planarLogAngleSecondScalar f z = 0 := by
  let U : Set ℂ := {0}ᶜ
  have hU : IsOpen U := by simp [U]
  have hDf : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    hfC2.fderiv_of_isOpen hU (by norm_num)
  have hRadial : ContDiffOn ℝ 1 (planarLogRadiusFirstScalar f) U := by
    unfold planarLogRadiusFirstScalar
    exact hDf.clm_apply contDiffOn_id
  have hAngleVector : ContDiffOn ℝ 1 (fun y : ℂ ↦ Complex.I * y) U := by
    fun_prop
  have hAngle : ContDiffOn ℝ 1 (planarLogAngleFirstScalar f) U := by
    unfold planarLogAngleFirstScalar
    exact hDf.clm_apply hAngleVector
  let w := Complex.log z
  have hw : Complex.exp w = z := Complex.exp_log hz
  have hH : HarmonicAt (fun y : ℂ ↦ f (Complex.exp y)) w :=
    HarmonicPunctureGradient.harmonicAt_comp_analytic
      (by simpa [hw] using hHarmonic) analyticAt_cexp
  have hExpDiff (y : ℂ) : DifferentiableAt ℝ Complex.exp y :=
    (Complex.hasDerivAt_exp y).differentiableAt.restrictScalars ℝ
  have hExpFDeriv (y v : ℂ) :
      fderiv ℝ Complex.exp y v = Complex.exp y * v := by
    have hd := (Complex.hasDerivAt_exp y).complexToReal_fderiv.fderiv
    rw [hd]
    simp [smul_eq_mul]
  have hfAt : ContDiffAt ℝ 2 f (Complex.exp w) :=
    hfC2.contDiffAt (hU.mem_nhds (by simp [U]))
  have hfDiff : DifferentiableAt ℝ f (Complex.exp w) :=
    hfAt.differentiableAt (by norm_num)
  have hcomp := fderiv_comp w hfDiff (hExpDiff w)
  have hfirstRadial (y : ℂ) :
      fderiv ℝ (fun x : ℂ ↦ f (Complex.exp x)) y (1 : ℂ) =
        planarLogRadiusFirstScalar f (Complex.exp y) := by
    have hfy : ContDiffAt ℝ 2 f (Complex.exp y) :=
      hfC2.contDiffAt (hU.mem_nhds (by simp [U]))
    have hc := fderiv_comp y (hfy.differentiableAt (by norm_num)) (hExpDiff y)
    change fderiv ℝ (f ∘ Complex.exp) y (1 : ℂ) = _
    rw [hc]
    simp only [ContinuousLinearMap.comp_apply]
    rw [hExpFDeriv y 1]
    simp [planarLogRadiusFirstScalar]
  have hfirstAngle (y : ℂ) :
      fderiv ℝ (fun x : ℂ ↦ f (Complex.exp x)) y Complex.I =
        planarLogAngleFirstScalar f (Complex.exp y) := by
    have hfy : ContDiffAt ℝ 2 f (Complex.exp y) :=
      hfC2.contDiffAt (hU.mem_nhds (by simp [U]))
    have hc := fderiv_comp y (hfy.differentiableAt (by norm_num)) (hExpDiff y)
    change fderiv ℝ (f ∘ Complex.exp) y Complex.I = _
    rw [hc]
    simp only [ContinuousLinearMap.comp_apply]
    rw [hExpFDeriv y Complex.I]
    simp [planarLogAngleFirstScalar, mul_comm]
  have hradialSecond :
      fderiv ℝ (fun y ↦ fderiv ℝ (fun x : ℂ ↦ f (Complex.exp x)) y (1 : ℂ))
        w (1 : ℂ) = planarLogRadiusSecondScalar f z := by
    have hfun : (fun y : ℂ ↦
        fderiv ℝ (fun x : ℂ ↦ f (Complex.exp x)) y (1 : ℂ)) =
        (fun y ↦ planarLogRadiusFirstScalar f (Complex.exp y)) := by
      funext y
      exact hfirstRadial y
    have hdiffQ : DifferentiableAt ℝ (planarLogRadiusFirstScalar f) (Complex.exp w) :=
      (hRadial.contDiffAt (hU.mem_nhds (by simp [U]))).differentiableAt
        (by norm_num)
    rw [hfun]
    change fderiv ℝ (planarLogRadiusFirstScalar f ∘ Complex.exp) w (1 : ℂ) = _
    have hchain := fderiv_comp w hdiffQ (hExpDiff w)
    rw [hchain]
    simp only [ContinuousLinearMap.comp_apply]
    rw [hExpFDeriv w 1, hw]
    simp [planarLogRadiusSecondScalar]
  have hangleSecond :
      fderiv ℝ (fun y ↦ fderiv ℝ (fun x : ℂ ↦ f (Complex.exp x)) y Complex.I)
        w Complex.I = planarLogAngleSecondScalar f z := by
    have hfun : (fun y : ℂ ↦
        fderiv ℝ (fun x : ℂ ↦ f (Complex.exp x)) y Complex.I) =
        (fun y ↦ planarLogAngleFirstScalar f (Complex.exp y)) := by
      funext y
      exact hfirstAngle y
    have hdiffQ : DifferentiableAt ℝ (planarLogAngleFirstScalar f) (Complex.exp w) :=
      (hAngle.contDiffAt (hU.mem_nhds (by simp [U]))).differentiableAt
        (by norm_num)
    rw [hfun]
    change fderiv ℝ (planarLogAngleFirstScalar f ∘ Complex.exp) w Complex.I = _
    have hchain := fderiv_comp w hdiffQ (hExpDiff w)
    rw [hchain]
    simp only [ContinuousLinearMap.comp_apply]
    rw [hExpFDeriv w Complex.I, hw]
    simp [planarLogAngleSecondScalar, mul_comm]
  have htrace := harmonicAt_hessian_trace hH
  rw [hradialSecond, hangleSecond] at htrace
  exact htrace


end SteklovLean.Costa

section AxiomCheck


end AxiomCheck
