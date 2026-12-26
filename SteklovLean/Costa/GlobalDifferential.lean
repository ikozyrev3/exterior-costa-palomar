module

public import SteklovLean.Costa.DifferentialAlgebra
public import SteklovLean.Costa.LocalConformality
public import SteklovLean.Costa.WeierstrassZeroClassification

@[expose] public section

/-! # The actual regular Costa differential on the punctured covering plane

The domain removes the lattice and the two catenoidal half-period cosets.
It retains the saddle coset through the explicit analytic extension.
Period closure of an integrated map is a separate obligation.
-/
noncomputable section
namespace SteklovLean.Costa
open Complex

def costaRegularParameters : Set ℂ :=
  {z | z ∉ squareLattice ∧ z - 1 / 2 ∉ squareLattice ∧ z - I / 2 ∉ squareLattice}

lemma isOpen_costaRegularParameters : IsOpen costaRegularParameters := by
  have ho : IsOpen ((squareLattice : Set ℂ)ᶜ) := squarePeriods.isClosed_lattice.isOpen_compl
  exact ho.inter ((ho.preimage (continuous_id.sub continuous_const)).inter
    (ho.preimage (continuous_id.sub continuous_const)))

lemma add_period_mem_squareLattice_iff (l : squareLattice) (z : ℂ) :
    z + l ∈ squareLattice ↔ z ∈ squareLattice := by
  constructor
  · intro hz
    have h := squareLattice.sub_mem hz l.property
    simpa only [add_sub_cancel_right] using h
  · intro hz
    exact squareLattice.add_mem hz l.property

lemma costaRegularParameters_add_period (l : squareLattice) (z : ℂ) :
    z + l ∈ costaRegularParameters ↔ z ∈ costaRegularParameters := by
  have h₁ : z + l - 1 / 2 = (z - 1 / 2) + l := by ring
  have h₂ : z + l - I / 2 = (z - I / 2) + l := by ring
  simp only [costaRegularParameters, Set.mem_ofPred_eq, h₁, h₂, add_period_mem_squareLattice_iff]

lemma saddleDifferential_add_period (l : squareLattice) (z : ℂ) :
    saddleDifferential (z + l) = saddleDifferential z := by
  ext j
  fin_cases j <;> simp [saddleDifferential, saddleHorizontalRatio, saddleVerticalRatio,
    saddleDenominator, wp_periodic, wpPrime_periodic]

lemma saddleDifferential_eq_raw {z : ℂ} (hz : z ∉ squareLattice) (hq : wpPrime z ≠ 0) :
    saddleDifferential z = differentialCoefficients z := by
  obtain ⟨hr, hv⟩ := saddleRatio_eq z hz hq
  ext j
  fin_cases j <;> simp [differentialCoefficients, saddleDifferential, mul_div_assoc, hr, hv]

lemma saddleDifferential_eq_omega_of_period {z : ℂ} (hz : z - omega ∈ squareLattice) :
    saddleDifferential z = saddleDifferential omega := by
  have h := saddleDifferential_add_period ⟨z - omega, hz⟩ omega
  have he : omega + (z - omega) = z := by ring
  simpa only [he] using h

lemma analyticOnNhd_costaDifferential (j : Fin 3) :
    AnalyticOnNhd ℂ (fun z ↦ saddleDifferential z j) costaRegularParameters := by
  intro z hz
  exact analyticAt_saddleDifferential_of_regular hz.1 hz.2.1 hz.2.2 j

lemma costaDifferential_null {z : ℂ} (hz : z ∈ costaRegularParameters) :
    ∑ j : Fin 3, saddleDifferential z j ^ 2 = 0 := by
  by_cases hq : wpPrime z = 0
  · have hp := (wpPrime_zero_iff_half_periods hz.1).mp hq
    have hs : z - omega ∈ squareLattice := hp.resolve_right (not_or.mpr ⟨hz.2.1, hz.2.2⟩)
    rw [saddleDifferential_eq_omega_of_period hs]
    exact saddleDifferential_null_omega
  · rw [saddleDifferential_eq_raw hz.1 hq]
    exact differentialCoefficients_null z

lemma costaDifferential_ne_zero {z : ℂ} (hz : z ∈ costaRegularParameters) :
    saddleDifferential z ≠ 0 := by
  by_cases hp : wp z = 0
  · have hs := (wp_zero_iff_saddle_period hz.1).mp hp
    rw [saddleDifferential_eq_omega_of_period hs]
    exact saddleDifferential_omega_ne_zero
  · have hq : wpPrime z ≠ 0 := by
      intro hq
      have hh := (wpPrime_zero_iff_half_periods hz.1).mp hq
      have hs : z - omega ∈ squareLattice := hh.resolve_right (not_or.mpr ⟨hz.2.1, hz.2.2⟩)
      exact hp ((wp_zero_iff_saddle_period hz.1).mpr hs)
    rw [saddleDifferential_eq_raw hz.1 hq]
    exact differentialCoefficients_ne_zero z hp

lemma omega_mem_costaRegularParameters : omega ∈ costaRegularParameters := by
  refine ⟨omega_not_mem_squareLattice, ?_, ?_⟩
  · have he : omega - (1 / 2 : ℂ) = I / 2 := by unfold omega; ring
    rw [he]
    exact I_half_not_mem_squareLattice
  · have he : omega - I / 2 = (1 / 2 : ℂ) := by unfold omega; ring
    rw [he]
    exact half_not_mem_squareLattice


end SteklovLean.Costa
