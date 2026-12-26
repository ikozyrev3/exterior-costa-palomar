module

public import SteklovLean.Costa.PlanarCoordinates

@[expose] public section

/-! A genuine local chart obtained by inverting the actual horizontal planar end. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Filter
open scoped Topology ComplexConjugate ContDiff

lemma contDiffAt_costaPlanarPositionRemainder :
    ContDiffAt ℝ ∞ costaPlanarPositionRemainder 0 := by
  have hp : ContDiffAt ℝ ∞ wpPlanarPrimitive 0 :=
    analyticAt_wpPlanarPrimitive.contDiffAt.restrict_scalars ℝ
  have hc : ContDiffAt ℝ ∞ costaPlanarHorizontalCorrection 0 :=
    analyticAt_costaPlanarHorizontalCorrection.contDiffAt.restrict_scalars ℝ
  have hconj : ContDiffAt ℝ ∞ (fun z => conj (wpPlanarPrimitive z)) 0 :=
    Complex.conjCLE.contDiff.contDiffAt.comp 0 hp
  unfold costaPlanarPositionRemainder
  fun_prop

/-- Removable extension of the inversion `-1/(2 conjugate(U(z)))` of the actual
horizontal position. Its derivative at the puncture is the identity. -/
def costaPlanarInversion (z : ℂ) : ℂ :=
  z / (1 - 2 * z * conj (costaPlanarPositionRemainder z))

lemma costaPlanarInversion_zero : costaPlanarInversion 0 = 0 := by
  simp [costaPlanarInversion]

lemma contDiffAt_costaPlanarInversion : ContDiffAt ℝ ∞ costaPlanarInversion 0 := by
  have hc : ContDiffAt ℝ ∞ (fun z => conj (costaPlanarPositionRemainder z)) 0 :=
    Complex.conjCLE.contDiff.contDiffAt.comp 0 contDiffAt_costaPlanarPositionRemainder
  unfold costaPlanarInversion
  simp only [div_eq_mul_inv]
  fun_prop (disch := simp)

lemma hasFDerivAt_costaPlanarInversion :
    HasFDerivAt costaPlanarInversion (ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hR : DifferentiableAt ℝ (fun z => conj (costaPlanarPositionRemainder z)) 0 := by
    exact (Complex.conjCLE.contDiff.contDiffAt.comp 0
      contDiffAt_costaPlanarPositionRemainder).differentiableAt (by simp)
  have hden := (hasFDerivAt_const (1 : ℂ) (0 : ℂ)).sub
    (((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).const_mul 2).mul hR.hasFDerivAt)
  have hi := (hasFDerivAt_inv' (𝕜 := ℝ) (x := 1 - 2 * (0 : ℂ) * conj (costaPlanarPositionRemainder 0)) (by norm_num)).comp 0 hden
  have h := (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).mul hi
  convert! h using 1
  simp [costaPlanarPositionRemainder_zero]

lemma hasStrictFDerivAt_costaPlanarInversion :
    HasStrictFDerivAt costaPlanarInversion
      (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) 0 :=
  (contDiffAt_costaPlanarInversion.of_le (by simp) : ContDiffAt ℝ 1 _ _).hasStrictFDerivAt'
    hasFDerivAt_costaPlanarInversion one_ne_zero

def costaPlanarInversionChart : OpenPartialHomeomorph ℂ ℂ :=
  hasStrictFDerivAt_costaPlanarInversion.toOpenPartialHomeomorph costaPlanarInversion

lemma zero_mem_costaPlanarInversionChart_source : (0 : ℂ) ∈ costaPlanarInversionChart.source :=
  hasStrictFDerivAt_costaPlanarInversion.mem_toOpenPartialHomeomorph_source

lemma costaPlanarInversionChart_coe : (costaPlanarInversionChart : ℂ → ℂ) = costaPlanarInversion :=
  hasStrictFDerivAt_costaPlanarInversion.toOpenPartialHomeomorph_coe

lemma zero_mem_costaPlanarInversionChart_target : (0 : ℂ) ∈ costaPlanarInversionChart.target := by
  simpa only [costaPlanarInversionChart_coe, costaPlanarInversion_zero] using
    costaPlanarInversionChart.map_source zero_mem_costaPlanarInversionChart_source

lemma costaPlanarInversionChart_symm_zero : costaPlanarInversionChart.symm 0 = 0 := by
  have h := costaPlanarInversionChart.left_inv zero_mem_costaPlanarInversionChart_source
  simpa only [costaPlanarInversionChart_coe, costaPlanarInversion_zero] using h

lemma costaPlanarInversion_eq {z : ℂ} (hz : z ≠ 0) :
    costaPlanarInversion z = -1 / (2 * conj (costaHorizontalPosition z)) := by
  rw [costaHorizontalPosition_planar_expansion hz]
  simp only [map_add, map_div₀, map_neg, map_one, map_mul, map_ofNat, conj_conj]
  unfold costaPlanarInversion
  by_cases hd : 1 - 2 * z * conj (costaPlanarPositionRemainder z) = 0
  · have he : 2 * (-1 / (2 * z) + conj (costaPlanarPositionRemainder z)) = 0 := by
      field_simp [hz] at *
      linear_combination -hd
    rw [hd, he]
    simp
  · have he : 2 * (-1 / (2 * z) + conj (costaPlanarPositionRemainder z)) ≠ 0 := by
      intro he
      apply hd
      field_simp [hz] at he ⊢
      linear_combination -he
    field_simp [hz, hd, he]
    simp only [one_div]
    rw [← inv_neg]
    congr 1
    ring

lemma contDiffAt_costaPlanarInversionChart_symm :
    ContDiffAt ℝ ∞ (costaPlanarInversionChart.symm : ℂ → ℂ) 0 := by
  apply costaPlanarInversionChart.contDiffAt_symm
    (f₀' := ContinuousLinearEquiv.refl ℝ ℂ) zero_mem_costaPlanarInversionChart_target
  · simp only [costaPlanarInversionChart_coe, costaPlanarInversionChart_symm_zero]
    convert! hasFDerivAt_costaPlanarInversion using 1
  · simpa only [costaPlanarInversionChart_coe, costaPlanarInversionChart_symm_zero] using
      contDiffAt_costaPlanarInversion


lemma costaRegularParameters_eventually_planar :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ costaRegularParameters := by
  have hlat : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ((squarePeriods.lattice : Set ℂ) \ {0})ᶜ :=
    squarePeriods.compl_lattice_sdiff_singleton_mem_nhds 0
  have hhalf : (0 : ℂ) - 1 / 2 ∉ squareLattice := by
    simpa only [zero_sub, neg_mem_iff] using half_not_mem_squareLattice
  have hIhalf : (0 : ℂ) - I / 2 ∉ squareLattice := by
    simpa only [zero_sub, neg_mem_iff] using I_half_not_mem_squareLattice
  have hopen := squarePeriods.isClosed_lattice.isOpen_compl
  have h₁ := ((continuousAt_id (x := (0 : ℂ))).sub_const (1 / 2 : ℂ)).eventually
    (hopen.mem_nhds hhalf)
  have h₂ := ((continuousAt_id (x := (0 : ℂ))).sub_const (I / 2 : ℂ)).eventually
    (hopen.mem_nhds hIhalf)
  filter_upwards [hlat.filter_mono nhdsWithin_le_nhds, h₁.filter_mono nhdsWithin_le_nhds,
    h₂.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz h₁ h₂ hz0
  exact ⟨fun hzlat => hz ⟨hzlat, hz0⟩, h₁, h₂⟩


end SteklovLean.Costa
