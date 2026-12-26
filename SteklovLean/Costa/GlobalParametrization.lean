module

public import SteklovLean.Costa.HorizontalPeriodReduction
public import SteklovLean.Costa.VerticalPotentialDifferential
public import SteklovLean.Costa.WeierstrassLatticePeriods

@[expose] public section

/-! The actual normalized, lattice-periodic Costa coordinate map on the covering plane. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set

def costaFirstPrimitive (z : ℂ) : ℂ :=
  wpPrimitive z / 2 + (Real.pi : ℂ) / 2 * z + (Real.pi : ℂ) / 4 * costaHorizontalCorrection z

def costaSecondPrimitive (z : ℂ) : ℂ :=
  I * (wpPrimitive z / 2 - (Real.pi : ℂ) / 2 * z - (Real.pi : ℂ) / 4 * costaHorizontalCorrection z)

def costaGlobalParametrization (z : ℂ) : Fin 3 → ℝ :=
  ![(costaFirstPrimitive z - costaFirstPrimitive omega).re,
    (costaSecondPrimitive z - costaSecondPrimitive omega).re, costaVerticalLogPotential z]

lemma hasDerivAt_costaFirstPrimitive {z : ℂ} (hz : z ∈ costaRegularParameters) :
    HasDerivAt costaFirstPrimitive (saddleDifferential z 0) z := by
  have hp := hasDerivAt_wpPrimitive hz.1
  have hR := hasDerivAt_costaHorizontalCorrection hz
  have h := ((hp.div_const 2).add ((hasDerivAt_id z).const_mul ((Real.pi : ℂ) / 2))).add
    (hR.const_mul ((Real.pi : ℂ) / 4))
  convert! h using 1
  rw [costa_horizontal_first_reduction hz, hR.deriv]
  simp only [mul_one]

lemma hasDerivAt_costaSecondPrimitive {z : ℂ} (hz : z ∈ costaRegularParameters) :
    HasDerivAt costaSecondPrimitive (saddleDifferential z 1) z := by
  have hp := hasDerivAt_wpPrimitive hz.1
  have hR := hasDerivAt_costaHorizontalCorrection hz
  have h := (((hp.div_const 2).sub ((hasDerivAt_id z).const_mul ((Real.pi : ℂ) / 2))).sub
    (hR.const_mul ((Real.pi : ℂ) / 4))).const_mul I
  convert! h using 1
  rw [costa_horizontal_second_reduction hz, hR.deriv]
  simp only [mul_one]

lemma costaGlobalParametrization_omega : costaGlobalParametrization omega = 0 := by
  simp [costaGlobalParametrization, costaVerticalLogPotential_omega]

lemma costaFirstPrimitive_real_add_period {z : ℂ} (hz : z ∉ squareLattice) (l : squareLattice) :
    (costaFirstPrimitive (z + l)).re = (costaFirstPrimitive z).re := by
  simp only [costaFirstPrimitive, wpPrimitive_add_period hz l, wpQuasiPeriod_value,
    costaHorizontalCorrection_add_period]
  simp [Complex.mul_re]
  ring

lemma costaSecondPrimitive_real_add_period {z : ℂ} (hz : z ∉ squareLattice) (l : squareLattice) :
    (costaSecondPrimitive (z + l)).re = (costaSecondPrimitive z).re := by
  simp only [costaSecondPrimitive, wpPrimitive_add_period hz l, wpQuasiPeriod_value,
    costaHorizontalCorrection_add_period]
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma costaGlobalParametrization_add_period {z : ℂ} (hz : z ∉ squareLattice) (l : squareLattice) :
    costaGlobalParametrization (z + l) = costaGlobalParametrization z := by
  simp only [costaGlobalParametrization, Complex.sub_re,
    costaFirstPrimitive_real_add_period hz l, costaSecondPrimitive_real_add_period hz l,
    costaVerticalLogPotential_add_period]

lemma hasFDerivAt_costaGlobalParametrization {z : ℂ} (hz : z ∈ costaRegularParameters) :
    HasFDerivAt costaGlobalParametrization (saddleRealDifferential z) z := by
  apply hasFDerivAt_pi.mpr
  intro j
  fin_cases j
  · change HasFDerivAt (fun w ↦ (costaFirstPrimitive w - costaFirstPrimitive omega).re) _ z
    exact Complex.reCLM.hasFDerivAt.comp z
      ((hasDerivAt_costaFirstPrimitive hz).sub_const _).complexToReal_fderiv
  · change HasFDerivAt (fun w ↦ (costaSecondPrimitive w - costaSecondPrimitive omega).re) _ z
    exact Complex.reCLM.hasFDerivAt.comp z
      ((hasDerivAt_costaSecondPrimitive hz).sub_const _).complexToReal_fderiv
  · change HasFDerivAt costaVerticalLogPotential _ z
    exact hasFDerivAt_costaVerticalLogPotential hz


lemma costaGlobalParametrization_eq_saddle :
    costaGlobalParametrization =ᶠ[nhds omega] saddleParametrization := by
  have hn : ∀ᶠ z in nhds omega, z ∈ Metric.ball omega saddlePrimitiveRadius ∧
      z ∈ costaRegularParameters :=
    Filter.Eventually.and (Metric.ball_mem_nhds omega saddlePrimitiveRadius_pos)
      (isOpen_costaRegularParameters.mem_nhds omega_mem_costaRegularParameters)
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff_ball.mp hn
  have he : Set.EqOn costaGlobalParametrization saddleParametrization (Metric.ball omega r) :=
    Metric.isOpen_ball.eqOn_of_fderiv_eq (convex_ball omega r).isPreconnected
      (fun w hw ↦ (hasFDerivAt_costaGlobalParametrization (hs w hw).2).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hasFDerivAt_saddleParametrization (hs w hw).1).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hasFDerivAt_costaGlobalParametrization (hs w hw).2).fderiv.trans
        (hasFDerivAt_saddleParametrization (hs w hw).1).fderiv.symm)
      (Metric.mem_ball_self hr)
      (by rw [costaGlobalParametrization_omega, saddleParametrization_omega])
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds omega hr) (fun w hw ↦ he hw)

/-- The actual square-lattice quotient of the complex plane. -/
abbrev CostaParameterTorus := ℂ ⧸ squareLattice.toAddSubgroup

/-- Remove the three actual pole classes. -/
def costaRegularTorusDomain : Set CostaParameterTorus :=
  {q | q ≠ (0 : CostaParameterTorus) ∧ q ≠ ((1 / 2 : ℂ) : CostaParameterTorus) ∧
    q ≠ ((I / 2 : ℂ) : CostaParameterTorus)}

lemma mem_costaRegularTorusDomain (z : ℂ) :
    (z : CostaParameterTorus) ∈ costaRegularTorusDomain ↔ z ∈ costaRegularParameters := by
  have he (a b : ℂ) : (a : CostaParameterTorus) = b ↔ a - b ∈ squareLattice :=
    QuotientAddGroup.eq_iff_sub_mem
  change ((z : CostaParameterTorus) ≠ ((0 : ℂ) : CostaParameterTorus) ∧
    (z : CostaParameterTorus) ≠ ((1 / 2 : ℂ) : CostaParameterTorus) ∧
    (z : CostaParameterTorus) ≠ ((I / 2 : ℂ) : CostaParameterTorus)) ↔ _
  simp only [ne_eq, he, sub_zero]
  rfl

/-- A total auxiliary map, zero on the deleted parameter classes. -/
def costaGlobalZeroExtension (z : ℂ) : Fin 3 → ℝ := by
  classical
  exact if z ∈ costaRegularParameters then costaGlobalParametrization z else 0

lemma costaGlobalZeroExtension_add_period (l : squareLattice) (z : ℂ) :
    costaGlobalZeroExtension (z + l) = costaGlobalZeroExtension z := by
  classical
  unfold costaGlobalZeroExtension
  rw [costaRegularParameters_add_period]
  split_ifs with hz
  · exact costaGlobalParametrization_add_period hz.1 l
  · rfl

/-- The actual coordinate map on the lattice quotient; restrict to the regular domain. -/
def costaTorusParametrization : CostaParameterTorus → (Fin 3 → ℝ) :=
  Quotient.lift costaGlobalZeroExtension (by
    intro z w h
    have he : (z : CostaParameterTorus) = w := Quotient.sound h
    have hm : z - w ∈ squareLattice := QuotientAddGroup.eq_iff_sub_mem.mp he
    have hp := costaGlobalZeroExtension_add_period ⟨z - w, hm⟩ w
    simpa only [add_sub_cancel] using hp)

lemma costaTorusParametrization_coe {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaTorusParametrization (z : CostaParameterTorus) = costaGlobalParametrization z := by
  change costaGlobalZeroExtension z = _
  simp only [costaGlobalZeroExtension, ite_eq_left hz]


end SteklovLean.Costa
