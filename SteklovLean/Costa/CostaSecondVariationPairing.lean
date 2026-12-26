module

public import SteklovLean.Costa.CostaPotentialIntegrability

@[expose] public section

/-! # Polarization of the actual Costa second variation

This module equips the C¹ compactly supported core for the actual Costa
quadratic form with its genuine symmetric bilinear pairing. It uses the
intrinsic gradient and the induced area measure of the Costa immersion.
-/

noncomputable section

namespace SteklovLean.Costa

open Bundle Manifold MeasureTheory
open scoped ContDiff

local notation "J" => 𝓘(ℝ, ℂ)

local instance costaPairingRiemannianBundle :
    RiemannianBundle (fun q : costaRegularTorusOpen => TangentSpace J q) :=
  costaIntrinsicRiemannianBundle

local instance costaPairingContinuousRiemannianBundle :
    IsContinuousRiemannianBundle ℂ (fun q : costaRegularTorusOpen => TangentSpace J q) := by
  exact costaIntrinsicContinuousRiemannianBundle

/-- C¹ compactly supported scalar tests on the true regular Costa carrier. -/
def costaC1CompactTestSpace : Submodule ℝ (costaRegularTorusOpen → ℝ) where
  carrier := {u | ContMDiff J 𝓘(ℝ, ℝ) 1 u ∧ HasCompactSupport u}
  zero_mem' := ⟨contMDiff_zero, HasCompactSupport.zero⟩
  add_mem' := by
    rintro u v ⟨hu, huc⟩ ⟨hv, hvc⟩
    exact ⟨hu.add hv, huc.add hvc⟩
  smul_mem' := by
    rintro c u ⟨hu, huc⟩
    exact ⟨contMDiff_const.mul hu, huc.smul_left⟩

/-- The polarized density of the actual Costa Jacobi form. -/
def costaSecondVariationPairingDensity
    (u v : costaRegularTorusOpen → ℝ) : costaRegularTorusOpen → ℝ := fun q =>
  inner ℝ (SteklovLean.ContGrad.grad J u q) (SteklovLean.ContGrad.grad J v q) -
    costaSquaredSecondFundamentalForm q * u q * v q

theorem continuous_costaGradientSection (u : costaRegularTorusOpen → ℝ)
    (hu : ContMDiff J 𝓘(ℝ, ℝ) 1 u) :
    Continuous (fun q : costaRegularTorusOpen =>
      (TotalSpace.mk' ℂ q (SteklovLean.ContGrad.grad J u q) :
        TotalSpace ℂ (fun q : costaRegularTorusOpen => TangentSpace J q))) := by
  rcases SteklovLean.ContGrad.hasContGrad_of_contMDiff J hu with
    ⟨_, X, hX, hXrep⟩
  have hXgrad : ∀ q, X q = SteklovLean.ContGrad.grad J u q := by
    intro q
    apply ext_inner_right ℝ
    intro w
    calc
      inner ℝ (X q) w = _ := (hXrep q w).symm
      _ = inner ℝ (SteklovLean.ContGrad.grad J u q) w :=
        SteklovLean.ContGrad.mvfderiv_eq_inner_grad J u q w
  have heq : (fun q : costaRegularTorusOpen =>
      (TotalSpace.mk' ℂ q (SteklovLean.ContGrad.grad J u q) :
        TotalSpace ℂ (fun q : costaRegularTorusOpen => TangentSpace J q))) =
      fun q => (TotalSpace.mk' ℂ q (X q) :
        TotalSpace ℂ (fun q : costaRegularTorusOpen => TangentSpace J q)) := by
    funext q
    congr 1
    exact (hXgrad q).symm
  rw [heq]
  exact hX

/-- The actual Costa polarized density is integrable for C¹ compactly
supported tests with the canonical induced area measure. -/
theorem integrable_costaSecondVariationPairingDensity
    (u v : costaRegularTorusOpen → ℝ)
    (hu : ContMDiff J 𝓘(ℝ, ℝ) 1 u)
    (hv : ContMDiff J 𝓘(ℝ, ℝ) 1 v)
    (huc : HasCompactSupport u) :
    Integrable (costaSecondVariationPairingDensity u v)
      costaInducedAreaMeasure := by
  have hgradU := continuous_costaGradientSection u hu
  have hgradV := continuous_costaGradientSection v hv
  have hinner : Continuous (fun q : costaRegularTorusOpen =>
      inner ℝ (SteklovLean.ContGrad.grad J u q)
        (SteklovLean.ContGrad.grad J v q)) :=
    Continuous.inner_bundle hgradU hgradV
  have hpotential : Continuous (fun q : costaRegularTorusOpen =>
      costaSquaredSecondFundamentalForm q * u q * v q) :=
    (continuous_costaSquaredSecondFundamentalForm.mul hu.continuous).mul hv.continuous
  have hcontinuous : Continuous (costaSecondVariationPairingDensity u v) := by
    exact hinner.sub hpotential
  have hsupport : Function.support (costaSecondVariationPairingDensity u v) ⊆
      tsupport u := by
    intro q hq
    change q ∈ closure (Function.support u)
    by_contra hnot
    have hnot' : q ∉ tsupport u := by simpa only [tsupport] using hnot
    have huq : u q = 0 := image_eq_zero_of_notMem_tsupport hnot'
    have hgradq : SteklovLean.ContGrad.grad J u q = 0 :=
      SteklovLean.ContGrad.grad_eq_zero_of_notMem_tsupport J hnot'
    apply hq
    simp [costaSecondVariationPairingDensity, huq, hgradq]
  have hsupportClosure :
      closure (Function.support (costaSecondVariationPairingDensity u v)) ⊆ tsupport u :=
    closure_minimal hsupport (isClosed_tsupport u)
  have hcompact : HasCompactSupport (costaSecondVariationPairingDensity u v) :=
    huc.of_isClosed_subset isClosed_closure hsupportClosure
  exact integrable_costaInducedAreaMeasure_of_continuous_hasCompactSupport
    _ hcontinuous hcompact

/-- The actual Costa Jacobi pairing on its C¹ compactly supported test
space. -/
def costaSecondVariationPairing :
    LinearMap.BilinMap ℝ costaC1CompactTestSpace ℝ :=
  LinearMap.mk₂ ℝ (fun u v =>
      ∫ q, costaSecondVariationPairingDensity (u : costaRegularTorusOpen → ℝ)
        (v : costaRegularTorusOpen → ℝ) q ∂costaInducedAreaMeasure)
    (by
      intro u v w
      have hiu := integrable_costaSecondVariationPairingDensity
        (u : costaRegularTorusOpen → ℝ) (w : costaRegularTorusOpen → ℝ)
        u.property.1 w.property.1 u.property.2
      have hiv := integrable_costaSecondVariationPairingDensity
        (v : costaRegularTorusOpen → ℝ) (w : costaRegularTorusOpen → ℝ)
        v.property.1 w.property.1 v.property.2
      have hpoint : (fun q => costaSecondVariationPairingDensity
          ((u + v : costaC1CompactTestSpace) : costaRegularTorusOpen → ℝ)
          (w : costaRegularTorusOpen → ℝ) q) = fun q =>
          costaSecondVariationPairingDensity (u : costaRegularTorusOpen → ℝ)
            (w : costaRegularTorusOpen → ℝ) q +
          costaSecondVariationPairingDensity (v : costaRegularTorusOpen → ℝ)
            (w : costaRegularTorusOpen → ℝ) q := by
        funext q
        simp [costaSecondVariationPairingDensity,
          SteklovLean.ContGrad.grad_add, u.property.1.mdifferentiable,
          v.property.1.mdifferentiable, inner_add_left, add_mul, mul_add]
        ring
      change (∫ q, costaSecondVariationPairingDensity
          ((u + v : costaC1CompactTestSpace) : costaRegularTorusOpen → ℝ)
          (w : costaRegularTorusOpen → ℝ) q ∂costaInducedAreaMeasure) = _
      rw [hpoint, integral_add hiu hiv])
    (by
      intro a u v
      have hi := integrable_costaSecondVariationPairingDensity
        (u : costaRegularTorusOpen → ℝ) (v : costaRegularTorusOpen → ℝ)
        u.property.1 v.property.1 u.property.2
      change (∫ q, costaSecondVariationPairingDensity
          ((a • u : costaC1CompactTestSpace) : costaRegularTorusOpen → ℝ)
          (v : costaRegularTorusOpen → ℝ) q ∂costaInducedAreaMeasure) = _
      have hpoint : (fun q => costaSecondVariationPairingDensity
          ((a • u : costaC1CompactTestSpace) : costaRegularTorusOpen → ℝ)
          (v : costaRegularTorusOpen → ℝ) q) = fun q =>
          a * costaSecondVariationPairingDensity
            (u : costaRegularTorusOpen → ℝ) (v : costaRegularTorusOpen → ℝ) q := by
        funext q
        simp [costaSecondVariationPairingDensity, SteklovLean.ContGrad.grad_smul,
          u.property.1.mdifferentiable, Pi.smul_apply, smul_eq_mul,
          inner_smul_left, mul_assoc, mul_left_comm, mul_comm]
        ring
      rw [hpoint, integral_const_mul, smul_eq_mul])
    (by
      intro u v w
      have hiu := integrable_costaSecondVariationPairingDensity
        (u : costaRegularTorusOpen → ℝ) (v : costaRegularTorusOpen → ℝ)
        u.property.1 v.property.1 u.property.2
      have hiw := integrable_costaSecondVariationPairingDensity
        (u : costaRegularTorusOpen → ℝ) (w : costaRegularTorusOpen → ℝ)
        u.property.1 w.property.1 u.property.2
      have hpoint : (fun q => costaSecondVariationPairingDensity
          (u : costaRegularTorusOpen → ℝ)
          ((v + w : costaC1CompactTestSpace) : costaRegularTorusOpen → ℝ) q) = fun q =>
          costaSecondVariationPairingDensity (u : costaRegularTorusOpen → ℝ)
            (v : costaRegularTorusOpen → ℝ) q +
          costaSecondVariationPairingDensity (u : costaRegularTorusOpen → ℝ)
            (w : costaRegularTorusOpen → ℝ) q := by
        funext q
        simp [costaSecondVariationPairingDensity,
          SteklovLean.ContGrad.grad_add, v.property.1.mdifferentiable,
          w.property.1.mdifferentiable, inner_add_right, mul_add, add_mul]
        ring
      change (∫ q, costaSecondVariationPairingDensity
          (u : costaRegularTorusOpen → ℝ)
          ((v + w : costaC1CompactTestSpace) : costaRegularTorusOpen → ℝ) q
          ∂costaInducedAreaMeasure) = _
      rw [hpoint, integral_add hiu hiw])
    (by
      intro a u v
      have hi := integrable_costaSecondVariationPairingDensity
        (u : costaRegularTorusOpen → ℝ) (v : costaRegularTorusOpen → ℝ)
        u.property.1 v.property.1 u.property.2
      change (∫ q, costaSecondVariationPairingDensity
          (u : costaRegularTorusOpen → ℝ)
          ((a • v : costaC1CompactTestSpace) : costaRegularTorusOpen → ℝ) q
          ∂costaInducedAreaMeasure) = _
      have hpoint : (fun q => costaSecondVariationPairingDensity
          (u : costaRegularTorusOpen → ℝ)
          ((a • v : costaC1CompactTestSpace) : costaRegularTorusOpen → ℝ) q) = fun q =>
          a * costaSecondVariationPairingDensity
            (u : costaRegularTorusOpen → ℝ) (v : costaRegularTorusOpen → ℝ) q := by
        funext q
        simp [costaSecondVariationPairingDensity, SteklovLean.ContGrad.grad_smul,
          v.property.1.mdifferentiable, Pi.smul_apply, smul_eq_mul,
          inner_smul_right, mul_assoc, mul_left_comm, mul_comm]
        ring
      rw [hpoint, integral_const_mul, smul_eq_mul])

@[simp]
theorem costaSecondVariationPairing_apply (u v : costaC1CompactTestSpace) :
    costaSecondVariationPairing u v =
      ∫ q, costaSecondVariationPairingDensity
        (u : costaRegularTorusOpen → ℝ) (v : costaRegularTorusOpen → ℝ) q
        ∂costaInducedAreaMeasure := rfl

theorem costaSecondVariationPairingDensity_symm
    (u v : costaRegularTorusOpen → ℝ) (q : costaRegularTorusOpen) :
    costaSecondVariationPairingDensity u v q =
      costaSecondVariationPairingDensity v u q := by
  simp [costaSecondVariationPairingDensity, real_inner_comm]
  ring

/-- The Costa second-variation pairing is symmetric. -/
theorem costaSecondVariationPairing_symm
    (u v : costaC1CompactTestSpace) :
    costaSecondVariationPairing u v = costaSecondVariationPairing v u := by
  rw [costaSecondVariationPairing_apply, costaSecondVariationPairing_apply]
  apply integral_congr_ae
  filter_upwards with q
  exact costaSecondVariationPairingDensity_symm
    (u : costaRegularTorusOpen → ℝ) (v : costaRegularTorusOpen → ℝ) q

/-- The diagonal of the actual Costa bilinear pairing is exactly the
geometric second-variation form already used by the index argument. -/
theorem costaSecondVariationPairing_self
    (u : costaC1CompactTestSpace) :
    costaSecondVariationPairing u u =
      costaSecondVariationForm (u : costaRegularTorusOpen → ℝ) := by
  rw [costaSecondVariationPairing_apply]
  unfold costaSecondVariationForm
  apply integral_congr_ae
  filter_upwards with q
  rw [costaSecondVariationPairingDensity, costaSecondVariationDensity,
    real_inner_self_eq_norm_sq, SteklovLean.ContGrad.norm_grad]
  simp [pow_two]
  ring

/-- The actual Costa second-variation form, restricted to its C¹ compactly
supported core, as a Mathlib quadratic form. Its companion is twice the
geometric polarization pairing proved above. -/
def costaSecondVariationQuadraticForm :
    QuadraticForm ℝ costaC1CompactTestSpace where
  toFun u := costaSecondVariationForm (u : costaRegularTorusOpen → ℝ)
  toFun_smul := by
    intro a u
    change costaSecondVariationForm
        (a • (u : costaRegularTorusOpen → ℝ)) =
      (a * a) • costaSecondVariationForm (u : costaRegularTorusOpen → ℝ)
    rw [costaSecondVariationForm_smul _ u.property.1 a]
    simp [pow_two, smul_eq_mul]
  exists_companion' := by
    refine ⟨(2 : ℝ) • costaSecondVariationPairing, ?_⟩
    intro u v
    rw [← costaSecondVariationPairing_self (u + v),
      ← costaSecondVariationPairing_self u,
      ← costaSecondVariationPairing_self v]
    change costaSecondVariationPairing (u + v) (u + v) =
      costaSecondVariationPairing u u + costaSecondVariationPairing v v +
        2 * costaSecondVariationPairing u v
    simp only [map_add, LinearMap.add_apply]
    rw [costaSecondVariationPairing_symm v u]
    ring


end SteklovLean.Costa


