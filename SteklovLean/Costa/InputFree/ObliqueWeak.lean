module

public import SteklovLean.Costa.InputFree.DivergenceMean

@[expose] public section

/-!
# An oblique derivative solves a Dirichlet problem with a source in divergence form

For `v` of class `C²` and a constant vector `b` the function `w = ∂_b v` satisfies
`∫ ∇w·∇Φ = ∫ Δv ∂_bΦ` over the half-plane for every test function `Φ` which vanishes on the line.
After subtraction of its boundary values and odd reflection it solves `Δw̃ = div F̃` in the plane.
-/

noncomputable section
namespace SteklovLean.Costa.InputFree
open Set Metric MeasureTheory Filter Topology InnerProductSpace Laplacian
open scoped ContDiff ComplexConjugate

/-- The closed lower half-plane. -/
def lowerHalf : Set ℂ := {z | z.im ≤ 0}

theorem isClosed_lowerHalf : IsClosed lowerHalf := isClosed_le Complex.continuous_im continuous_const

theorem lower_integral {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    (∫ z in lowerHalf, f z = ∫ y in Iic (0:ℝ), ∫ x : ℝ, f ⟨x, y⟩) ∧
    (∫ z in lowerHalf, f z = ∫ x : ℝ, ∫ y in Iic (0:ℝ), f ⟨x, y⟩) := by
  have he : MeasurePreserving Complex.measurableEquivRealProd.symm (volume : Measure (ℝ × ℝ)) volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  have h1 := he.setIntegral_preimage_emb (Complex.measurableEquivRealProd.symm.measurableEmbedding)
    f lowerHalf
  have hs : Complex.measurableEquivRealProd.symm ⁻¹' lowerHalf = univ ×ˢ Iic (0:ℝ) := by
    ext p; simp [lowerHalf, Complex.measurableEquivRealProd]
  rw [hs, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h1
  have hi : Integrable (fun p : ℝ × ℝ => f (Complex.measurableEquivRealProd.symm p))
      (volume.prod (volume.restrict (Iic (0:ℝ)))) := by
    have h2 : Integrable (fun p : ℝ × ℝ => f (Complex.measurableEquivRealProd.symm p)) volume :=
      he.integrable_comp_of_integrable (hf.integrable_of_hasCompactSupport hc)
    have h3 := h2.restrict (s := univ ×ˢ Iic (0:ℝ))
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h3
  constructor
  · rw [← h1, integral_prod_symm _ hi]; rfl
  · rw [← h1, integral_prod _ hi]; rfl

theorem line_x (y x : ℝ) : HasDerivAt (fun x : ℝ => (⟨x, y⟩ : ℂ)) 1 x := by
  have h : HasDerivAt (fun x : ℝ => (x : ℂ) + y * Complex.I) 1 x :=
    (hasDerivAt_id x).ofReal_comp.add_const _
  refine h.congr_of_eventuallyEq (.of_forall fun s => ?_)
  apply Complex.ext <;> simp

theorem line_y (x y : ℝ) : HasDerivAt (fun y : ℝ => (⟨x, y⟩ : ℂ)) Complex.I y := by
  have h : HasDerivAt (fun y : ℝ => (x : ℂ) + y * Complex.I) (1 * Complex.I) y :=
    ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add _
  rw [one_mul] at h
  refine h.congr_of_eventuallyEq (.of_forall fun s => ?_)
  apply Complex.ext <;> simp

theorem line_compact_x {f : ℂ → ℝ} (hc : HasCompactSupport f) (y : ℝ) :
    HasCompactSupport fun x : ℝ => f ⟨x, y⟩ := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0:ℝ) R) fun x hx => ?_
  by_contra h
  have h1 := mem_closedBall_zero_iff.mp (hR (subset_tsupport f h))
  exact hx (mem_closedBall_zero_iff.mpr ((Complex.abs_re_le_norm ⟨x, y⟩).trans h1))

theorem line_compact_y {f : ℂ → ℝ} (hc : HasCompactSupport f) (x : ℝ) :
    HasCompactSupport fun y : ℝ => f ⟨x, y⟩ := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0:ℝ) R) fun y hy => ?_
  by_contra h
  have h1 := mem_closedBall_zero_iff.mp (hR (subset_tsupport f h))
  exact hy (mem_closedBall_zero_iff.mpr ((Complex.abs_im_le_norm ⟨x, y⟩).trans h1))

theorem line_contDiff_x (y : ℝ) : ContDiff ℝ 1 fun x : ℝ => (⟨x, y⟩ : ℂ) := by
  have h : ContDiff ℝ 1 fun x : ℝ => (x : ℂ) + y * Complex.I :=
    Complex.ofRealCLM.contDiff.add contDiff_const
  convert h using 2 with x
  apply Complex.ext <;> simp

theorem line_contDiff_y (x : ℝ) : ContDiff ℝ 1 fun y : ℝ => (⟨x, y⟩ : ℂ) := by
  have h : ContDiff ℝ 1 fun y : ℝ => (x : ℂ) + y * Complex.I :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  convert h using 2 with y
  apply Complex.ext <;> simp

/-- The integral of a tangential derivative over the half-plane. -/
theorem lower_dx {A : ℂ → ℝ} (hA : ContDiff ℝ 1 A) (hc : HasCompactSupport A) :
    ∫ z in lowerHalf, fderiv ℝ A z 1 = 0 := by
  rw [(lower_integral ((hA.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hc.fderiv_apply (𝕜 := ℝ) 1)).1]
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  have h1 (x : ℝ) : HasDerivAt (fun x : ℝ => A ⟨x, y⟩) (fderiv ℝ A ⟨x, y⟩ 1) x :=
    (hA.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x (line_x y x)
  have h2 := (hA.comp (line_contDiff_x y))
  have hf : (fun x : ℝ => fderiv ℝ A ⟨x, y⟩ 1) = deriv fun x : ℝ => A ⟨x, y⟩ :=
    funext fun x => (h1 x).deriv.symm
  have hcx := line_compact_x hc y
  change ∫ x : ℝ, fderiv ℝ A ⟨x, y⟩ 1 = 0
  refine integral_eq_zero_of_hasDerivAt_of_integrable h1 ?_ (h2.continuous.integrable_of_hasCompactSupport hcx)
  rw [hf]
  exact (h2.continuous_deriv (by simp)).integrable_of_hasCompactSupport hcx.deriv

/-- The integral of a normal derivative over the half-plane. -/
theorem lower_dy {A : ℂ → ℝ} (hA : ContDiff ℝ 1 A) (hc : HasCompactSupport A)
    (h0 : ∀ x : ℝ, A x = 0) : ∫ z in lowerHalf, fderiv ℝ A z Complex.I = 0 := by
  rw [(lower_integral ((hA.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hc.fderiv_apply (𝕜 := ℝ) Complex.I)).2]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  have h1 (y : ℝ) : HasDerivAt (fun y : ℝ => A ⟨x, y⟩) (fderiv ℝ A ⟨x, y⟩ Complex.I) y :=
    (hA.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y (line_y x y)
  have h2 := (hA.comp (line_contDiff_y x))
  have hf : (fun y : ℝ => fderiv ℝ A ⟨x, y⟩ Complex.I) = deriv fun y : ℝ => A ⟨x, y⟩ :=
    funext fun x => (h1 x).deriv.symm
  change ∫ y in Iic (0:ℝ), fderiv ℝ A ⟨x, y⟩ Complex.I = 0
  have h3 := HasCompactSupport.integral_Iic_deriv_eq h2 (line_compact_y hc x) 0
  rw [hf]
  exact h3.trans (h0 x)

theorem tangential_zero {Φ : ℂ → ℝ} (hΦ : Differentiable ℝ Φ) (h0 : ∀ x : ℝ, Φ x = 0) (x : ℝ) :
    fderiv ℝ Φ x 1 = 0 := by
  have h1 : HasDerivAt (fun x : ℝ => Φ x) (fderiv ℝ Φ x 1) x :=
    (hΦ x).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x).ofReal_comp
  have h2 : (fun x : ℝ => Φ x) = fun _ => 0 := funext h0
  rw [h2] at h1
  exact h1.unique (hasDerivAt_const x 0)

/-- The Jacobian of two functions, one of which vanishes on the line. -/
theorem lower_jacobian {p Φ : ℂ → ℝ} (hp : ContDiff ℝ 1 p) (hΦ : ContDiff ℝ 2 Φ)
    (hc : HasCompactSupport Φ) (h0 : ∀ x : ℝ, Φ x = 0) :
    ∫ z in lowerHalf, (fderiv ℝ p z 1 * fderiv ℝ Φ z Complex.I -
      fderiv ℝ p z Complex.I * fderiv ℝ Φ z 1) = 0 := by
  have hd (v : ℂ) : ContDiff ℝ 1 fun z => fderiv ℝ Φ z v :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hA := hp.mul (hd Complex.I)
  have hB := hp.mul (hd 1)
  have hAc : HasCompactSupport fun z => p z * fderiv ℝ Φ z Complex.I := (hc.fderiv_apply (𝕜 := ℝ) _).mul_left
  have hBc : HasCompactSupport fun z => p z * fderiv ℝ Φ z 1 := (hc.fderiv_apply (𝕜 := ℝ) _).mul_left
  have h1 := lower_dx hA hAc
  have h2 := lower_dy hB hBc fun x => by
    simp only [tangential_zero (hΦ.differentiable (by simp)) h0 x, mul_zero]
  have i1 : Integrable fun z => fderiv ℝ (fun z => p z * fderiv ℝ Φ z Complex.I) z 1 :=
    ((hA.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hAc.fderiv_apply (𝕜 := ℝ) 1)
  have i2 : Integrable fun z => fderiv ℝ (fun z => p z * fderiv ℝ Φ z 1) z Complex.I :=
    ((hB.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hBc.fderiv_apply (𝕜 := ℝ) Complex.I)
  have h3 := integral_sub i1.integrableOn i2.integrableOn (μ := volume.restrict lowerHalf)
  rw [h1, h2, sub_zero] at h3
  rw [← h3]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ Φ) z :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z
  have e (v ξ : ℂ) : fderiv ℝ (fun z => p z * fderiv ℝ Φ z v) z ξ =
      p z * fderiv ℝ (fderiv ℝ Φ) z ξ v + fderiv ℝ Φ z v * fderiv ℝ p z ξ := by
    have a1 : HasFDerivAt (fun z => fderiv ℝ Φ z v) ((fderiv ℝ (fderiv ℝ Φ) z).flip v) z :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hd2.hasFDerivAt
    have a2 : HasFDerivAt (fun z => p z * fderiv ℝ Φ z v)
        (p z • (fderiv ℝ (fderiv ℝ Φ) z).flip v + fderiv ℝ Φ z v • fderiv ℝ p z) z :=
      (hp.differentiable (by simp) z).hasFDerivAt.mul a1
    rw [a2.fderiv]; rfl
  have hs : fderiv ℝ (fderiv ℝ Φ) z 1 Complex.I = fderiv ℝ (fderiv ℝ Φ) z Complex.I 1 :=
    (hΦ.contDiffAt.isSymmSndFDerivAt (by simp)) _ _
  simp only [e, hs]
  ring

/-- The derivative in a constant direction. -/
def dirDeriv (v : ℂ → ℝ) (b z : ℂ) : ℝ := fderiv ℝ v z b

theorem dirDeriv_contDiff {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v) (b : ℂ) : ContDiff ℝ 1 (dirDeriv v b) :=
  (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem dirDeriv_fderiv {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v) (b z ξ : ℂ) :
    fderiv ℝ (dirDeriv v b) z ξ = fderiv ℝ (fderiv ℝ v) z ξ b := by
  have hd : DifferentiableAt ℝ (fderiv ℝ v) z :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z
  have a1 : HasFDerivAt (dirDeriv v b) ((fderiv ℝ (fderiv ℝ v) z).flip b) z :=
    (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp z hd.hasFDerivAt
  rw [a1.fderiv]; rfl

/-- **The equation of the oblique derivative**, tested with functions zero on the line. -/
theorem lower_oblique {v Φ : ℂ → ℝ} (hv : ContDiff ℝ 2 v) (hΦ : ContDiff ℝ 2 Φ)
    (hc : HasCompactSupport Φ) (h0 : ∀ x : ℝ, Φ x = 0) (b : ℂ) :
    ∫ z in lowerHalf, (fderiv ℝ (dirDeriv v b) z 1 * fderiv ℝ Φ z 1 +
      fderiv ℝ (dirDeriv v b) z Complex.I * fderiv ℝ Φ z Complex.I) =
    ∫ z in lowerHalf, Δ v z * (b.re * fderiv ℝ Φ z 1 + b.im * fderiv ℝ Φ z Complex.I) := by
  have j1 := lower_jacobian (dirDeriv_contDiff hv 1) hΦ hc h0
  have j2 := lower_jacobian (dirDeriv_contDiff hv Complex.I) hΦ hc h0
  have hcΦ (ξ : ℂ) : Continuous fun z => fderiv ℝ Φ z ξ :=
    (hΦ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcp (c ξ : ℂ) : Continuous fun z => fderiv ℝ (dirDeriv v c) z ξ :=
    ((dirDeriv_contDiff hv c).continuous_fderiv (by simp)).clm_apply continuous_const
  have hi (c ξ η : ℂ) : Integrable (fun z => fderiv ℝ (dirDeriv v c) z ξ * fderiv ℝ Φ z η)
      (volume.restrict lowerHalf) :=
    (((hcp c ξ).mul (hcΦ η)).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) η).mul_left).integrableOn
  have hL : Continuous (Δ v) := by
    have : Δ v = fun z => fderiv ℝ (dirDeriv v 1) z 1 + fderiv ℝ (dirDeriv v Complex.I) z Complex.I := by
      funext z; rw [laplacian_eq_fderiv_two, dirDeriv_fderiv hv, dirDeriv_fderiv hv]
    rw [this]; exact (hcp _ _).add (hcp _ _)
  have i1 : Integrable (fun z => fderiv ℝ (dirDeriv v b) z 1 * fderiv ℝ Φ z 1 +
      fderiv ℝ (dirDeriv v b) z Complex.I * fderiv ℝ Φ z Complex.I) (volume.restrict lowerHalf) :=
    (hi _ _ _).add (hi _ _ _)
  have i2 : Integrable (fun z => Δ v z * (b.re * fderiv ℝ Φ z 1 + b.im * fderiv ℝ Φ z Complex.I))
      (volume.restrict lowerHalf) := by
    refine ((hL.mul ((continuous_const.mul (hcΦ 1)).add
      (continuous_const.mul (hcΦ Complex.I)))).integrable_of_hasCompactSupport ?_).integrableOn
    exact (((hc.fderiv_apply (𝕜 := ℝ) _).mul_left).add ((hc.fderiv_apply (𝕜 := ℝ) _).mul_left)).mul_left
  rw [← sub_eq_zero, ← integral_sub i1 i2]
  have h1 := integral_sub (((hi Complex.I 1 Complex.I).sub (hi Complex.I Complex.I 1)).const_mul b.re)
    (((hi 1 1 Complex.I).sub (hi 1 Complex.I 1)).const_mul b.im)
  simp only [Pi.sub_apply, integral_const_mul] at h1
  rw [j1, j2, mul_zero, mul_zero, sub_zero] at h1
  rw [← h1]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hs : fderiv ℝ (fderiv ℝ v) z 1 Complex.I = fderiv ℝ (fderiv ℝ v) z Complex.I 1 :=
    (hv.contDiffAt.isSymmSndFDerivAt (by simp)) _ _
  simp only [dirDeriv_fderiv hv, laplacian_eq_fderiv_two]
  rw [clm_plane (fderiv ℝ (fderiv ℝ v) z 1) b, clm_plane (fderiv ℝ (fderiv ℝ v) z Complex.I) b, hs]
  ring

/-! ### Odd reflection -/

/-- The odd reflection of a function in the line. -/
def oddRefl (ψ : ℂ → ℝ) (z : ℂ) : ℝ := if z.im ≤ 0 then ψ z else -ψ (conj z)

/-- The odd reflection of a form. -/
def oddForm (L : ℂ → ℂ →L[ℝ] ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  if z.im ≤ 0 then L z else -((L (conj z)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ))

theorem oddRefl_hasFDerivAt {ψ : ℂ → ℝ} (hψ : Differentiable ℝ ψ) (h0 : ∀ x : ℝ, ψ x = 0) (z : ℂ) :
    HasFDerivAt (oddRefl ψ) (oddForm (fderiv ℝ ψ) z) z := by
  have hup (z : ℂ) : HasFDerivAt (fun z => -ψ (conj z))
      (-((fderiv ℝ ψ (conj z)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ))) z :=
    ((hψ (conj z)).hasFDerivAt.comp z Complex.conjCLE.hasFDerivAt).neg
  have hreal {z : ℂ} (hz : z.im = 0) : conj z = z ∧ ψ z = 0 := by
    refine ⟨Complex.conj_eq_iff_im.mpr hz, ?_⟩
    have := h0 z.re
    rwa [show ((z.re : ℝ) : ℂ) = z from Complex.ext rfl (by simp [hz])] at this
  have hon : EqOn (oddRefl ψ) (fun z => -ψ (conj z)) {z | 0 ≤ z.im} := fun w hw => by
    by_cases h : w.im ≤ 0
    · obtain ⟨a, b⟩ := hreal (le_antisymm h hw)
      simp only [oddRefl, ite_eq_left h, a, b, neg_zero]
    · simp only [oddRefl, ite_eq_right h]
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [oddForm, ite_eq_left h.le]
    refine (hψ z).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h] with w hw
    exact ite_eq_left (le_of_lt hw)
  · rw [oddForm, ite_eq_left h.le]
    have h1 : HasFDerivWithinAt (oddRefl ψ) (fderiv ℝ ψ z) {z | z.im ≤ 0} z :=
      (hψ z).hasFDerivAt.hasFDerivWithinAt.congr (fun w hw => ite_eq_left hw) (ite_eq_left h.le)
    have h2 : HasFDerivWithinAt (oddRefl ψ) (fderiv ℝ ψ z) {z | 0 ≤ z.im} z := by
      have h3 := (hup z).hasFDerivWithinAt.congr (s := {z | 0 ≤ z.im}) hon (hon h.ge)
      refine h3.congr_fderiv ?_
      have h4 := tangential_zero hψ h0 z.re
      rw [show ((z.re : ℝ) : ℂ) = z from Complex.ext rfl (by simp [h])] at h4
      ext ξ
      rw [(hreal h).1, clm_plane (fderiv ℝ ψ z) ξ]
      change -(fderiv ℝ ψ z (conj ξ)) = _
      rw [clm_plane (fderiv ℝ ψ z) (conj ξ), h4]
      simp
    have h3 := h1.union h2
    rwa [show {z : ℂ | z.im ≤ 0} ∪ {z | 0 ≤ z.im} = univ from
      eq_univ_of_forall fun w => le_total w.im 0, hasFDerivWithinAt_univ] at h3
  · rw [oddForm, ite_eq_right (not_le.mpr h)]
    refine (hup z).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h] with w hw
    exact ite_eq_right (not_le.mpr hw)

theorem oddRefl_fderiv {ψ : ℂ → ℝ} (hψ : Differentiable ℝ ψ) (h0 : ∀ x : ℝ, ψ x = 0) :
    fderiv ℝ (oddRefl ψ) = oddForm (fderiv ℝ ψ) :=
  funext fun z => (oddRefl_hasFDerivAt hψ h0 z).fderiv

theorem oddRefl_contDiff {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ) (h0 : ∀ x : ℝ, ψ x = 0) :
    ContDiff ℝ 1 (oddRefl ψ) := by
  have hd := hψ.differentiable (by simp)
  refine contDiff_one_iff_fderiv.mpr ⟨fun z => (oddRefl_hasFDerivAt hd h0 z).differentiableAt, ?_⟩
  rw [oddRefl_fderiv hd h0]
  have hc := hψ.continuous_fderiv (by simp)
  refine Continuous.if_le hc ?_ Complex.continuous_im continuous_const fun z hz => ?_
  · exact ((hc.comp Complex.continuous_conj).clm_comp continuous_const).neg
  · have h4 := tangential_zero hd h0 z.re
    rw [show ((z.re : ℝ) : ℂ) = z from Complex.ext rfl (by simp [hz])] at h4
    ext ξ
    rw [Complex.conj_eq_iff_im.mpr hz, clm_plane (fderiv ℝ ψ z) ξ]
    change _ = -(fderiv ℝ ψ z (conj ξ))
    rw [clm_plane (fderiv ℝ ψ z) (conj ξ), h4]
    simp

theorem conj_fderiv {φ : ℂ → ℝ} (hφ : Differentiable ℝ φ) (z ξ : ℂ) :
    fderiv ℝ (fun z => φ (conj z)) z ξ = fderiv ℝ φ (conj z) (conj ξ) := by
  have h : HasFDerivAt (fun z => φ (conj z)) ((fderiv ℝ φ (conj z)).comp
    (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z := (hφ (conj z)).hasFDerivAt.comp z Complex.conjCLE.hasFDerivAt
  rw [h.fderiv]; rfl

theorem line_null : volume {z : ℂ | z.im = 0} = 0 := by
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv
    (univ ×ˢ ({0} : Set ℝ))
  rw [Measure.volume_eq_prod, Measure.prod_prod] at h
  simp only [Real.volume_singleton, mul_zero] at h
  rw [← h]; congr 1
  ext z; simp [Complex.measurableEquivRealProd]

/-- An integral over the plane as an integral over the half-plane. -/
theorem plane_integral {f k l : ℂ → ℝ} (hk : Integrable k) (hl : Integrable l)
    (h1 : ∀ z : ℂ, z.im ≤ 0 → f z = k z) (h2 : ∀ z : ℂ, 0 < z.im → f z = l (conj z)) :
    ∫ z, f z = ∫ z in lowerHalf, (k z + l z) := by
  have hm : MeasurableSet lowerHalf := isClosed_lowerHalf.measurableSet
  have hcp : MeasurePreserving (fun z : ℂ => conj z) volume volume :=
    Complex.conjLIE.measurePreserving
  have hl' : Integrable fun z => l (conj z) := hcp.integrable_comp_of_integrable hl
  have hf : f = lowerHalf.indicator k + lowerHalfᶜ.indicator fun z => l (conj z) := by
    funext z
    by_cases h : z ∈ lowerHalf
    · simp [h, h1 z h]
    · simp [h, h2 z (not_le.mp h)]
  have h3 : ∫ z in lowerHalfᶜ, l (conj z) = ∫ z in lowerHalf, l z := by
    have h4 := hcp.setIntegral_preimage_emb Complex.conjCLE.toHomeomorph.measurableEmbedding l
      {z : ℂ | z.im < 0}
    have h5 : (fun z : ℂ => conj z) ⁻¹' {z : ℂ | z.im < 0} = lowerHalfᶜ := by
      ext z; simp [lowerHalf]
    rw [h5] at h4
    rw [h4]
    refine setIntegral_congr_set ?_
    rw [ae_eq_set]
    constructor
    · have : {z : ℂ | z.im < 0} ⊆ lowerHalf := fun z hz => le_of_lt (show z.im < 0 from hz)
      rw [diff_eq_empty.mpr this, measure_empty]
    · refine measure_mono_null (fun z hz => ?_) line_null
      exact le_antisymm hz.1 (not_lt.mp hz.2)
  rw [hf]
  rw [integral_add' (hk.indicator hm) (hl'.indicator hm.compl), integral_indicator hm,
    integral_indicator hm.compl, h3, integral_add hk.integrableOn hl.integrableOn]

/-- Testing an odd form. -/
theorem odd_test {L : ℂ → ℂ →L[ℝ] ℝ} (hL : Continuous L) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    ∫ z, (oddForm L z 1 * fderiv ℝ φ z 1 + oddForm L z Complex.I * fderiv ℝ φ z Complex.I) =
      ∫ z in lowerHalf, (L z 1 * fderiv ℝ (fun z => φ z - φ (conj z)) z 1 +
        L z Complex.I * fderiv ℝ (fun z => φ z - φ (conj z)) z Complex.I) := by
  have hφd := hφ.differentiable (by simp)
  have hφ' : ContDiff ℝ 2 fun z => φ (conj z) := hφ.comp Complex.conjCLE.contDiff
  have hc' : HasCompactSupport fun z => φ (conj z) :=
    hc.comp_homeomorph Complex.conjCLE.toHomeomorph
  have hI {g : ℂ → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
      Integrable fun z => L z 1 * fderiv ℝ g z 1 + L z Complex.I * fderiv ℝ g z Complex.I := by
    have hcg (ξ : ℂ) : Continuous fun z => fderiv ℝ g z ξ :=
      (hg.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (((hL.clm_apply continuous_const).mul (hcg 1)).add
      ((hL.clm_apply continuous_const).mul (hcg Complex.I))).integrable_of_hasCompactSupport
      (((hgc.fderiv_apply (𝕜 := ℝ) _).mul_left).add ((hgc.fderiv_apply (𝕜 := ℝ) _).mul_left))
  rw [plane_integral (hI hφ hc) (hI hφ' hc').neg (fun z hz => ?_) fun z hz => ?_]
  · refine integral_congr_ae (.of_forall fun z => ?_)
    have e (ξ : ℂ) : fderiv ℝ (fun z => φ z - φ (conj z)) z ξ =
        fderiv ℝ φ z ξ - fderiv ℝ (fun z => φ (conj z)) z ξ := by
      rw [fderiv_fun_sub (hφd z) (hφ'.differentiable (by simp) z)]; rfl
    simp only [e, Pi.neg_apply]
    ring
  · simp only [oddForm, ite_eq_left hz]
  · simp only [oddForm, ite_eq_right (not_le.mpr hz), Pi.neg_apply, conj_fderiv hφd, Complex.conj_conj]
    change -(L (conj z) (conj 1)) * _ + -(L (conj z) (conj Complex.I)) * _ = _
    simp
    ring

end SteklovLean.Costa.InputFree
