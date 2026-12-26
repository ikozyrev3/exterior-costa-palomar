module

public import Mathlib.Data.Prod.Lex
public import SteklovLean.Costa.CompactIndexForm
public import SteklovLean.Costa.CostaTotalCurvature

@[expose] public section

/-!
# The Costa index in the metric induced by the Gauss map

In the metric induced by the Gauss map the index of the Costa surface is the
number of eigenvalues less than two of the Laplacian on the torus. The metric is
`V/2` times the flat metric; it degenerates at the finitely many branch points.
Five independent eigenfunctions with eigenvalues less than two give the index
input for compactly supported functions. The argument works for every weight
which is continuous, nonnegative and zero at finitely many points only.
-/

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Filter Topology Manifold InnerProductSpace Laplacian
open scoped ContDiff Manifold
local notation "T" => CostaParameterTorus
local notation "π₀" => costaTorusProjection
local notation "ν" => costaTorusHaarProbability
set_option maxHeartbeats 1000000

/-- A continuous function which vanishes in the weighted `L²` sense is zero. -/
theorem costaWeighted_pos {ρ w : T → ℝ} (hρ : Continuous ρ) (h0 : ∀ q, 0 ≤ ρ q)
    (hz : {q | ρ q = 0}.Finite) (hw : Continuous w) (hne : w ≠ 0) :
    0 < ∫ q, ρ q * w q^2 ∂ν := by
  have hnn : ∀ q, 0 ≤ ρ q * w q^2 := fun q => mul_nonneg (h0 q) (sq_nonneg _)
  refine (integral_nonneg hnn).lt_of_ne fun h => hne ?_
  have h1 := (integral_eq_zero_iff_of_nonneg hnn
    (integrable_costaCompactContinuous (hρ.mul (hw.pow 2)))).mp h.symm
  have h2 : ∀ᵐ q ∂ν, ρ q ≠ 0 := by
    have : ν {q | ρ q = 0} = 0 := by
      rw [← biUnion_of_singleton {q | ρ q = 0}]
      exact (measure_biUnion_null_iff hz.countable).mpr fun q _ => costaHaar_singleton q
    exact measure_eq_zero_iff_ae_notMem.mp this
  have h3 : w =ᵐ[ν] 0 := by
    filter_upwards [h1, h2] with q a b
    exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp a).resolve_left b)
  exact (hw.ae_eq_iff_eq ν continuous_const).mp h3


/-! ### The metric of the Gauss map -/

theorem costaCompactifiedPotential_nonneg (q : T) : 0 ≤ costaCompactifiedPotential q := by
  have h1 : ∀ᵐ p ∂ν, 0 ≤ costaCompactifiedPotential p := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp costaRegularTorus_compl_null] with p hp
    let p' : costaRegularTorusOpen := ⟨p, not_not.mp hp⟩
    have h2 := costa_chart_center_regular p'
    rw [costaCompactifiedPotential_eq_out,
      costaCompactifiedPotentialCover_of_nonlattice (show Quotient.out p ∉ squareLattice from h2.1)]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h3 : (fun p => max (costaCompactifiedPotential p) 0) = costaCompactifiedPotential :=
    ((continuous_costaCompactifiedPotential.max continuous_const).ae_eq_iff_eq ν
      continuous_costaCompactifiedPotential).mp (h1.mono fun p hp => max_eq_left hp)
  rw [← h3]
  exact le_max_right _ _

/-- The potential vanishes at finitely many points of the torus. -/
theorem costaCompactifiedPotential_zeros_finite :
    {q : T | costaCompactifiedPotential q = 0}.Finite := by
  have hQ : ((costaRegularTorusOpen : Set T)ᶜ).Finite := by
    refine (toFinite ({π₀ 0, π₀ (1/2), π₀ (Complex.I/2)} : Set T)).subset fun q hq => ?_
    by_contra hn
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
    exact hq ⟨hn.1, hn.2.1, hn.2.2⟩
  refine (hQ.union (costaGoodPoints_finite.image Subtype.val)).subset fun q hq => ?_
  by_cases h : q ∈ (costaRegularTorusOpen : Set T)
  · refine Or.inr ⟨⟨q, h⟩, fun hg => ?_, rfl⟩
    have h1 := (costa_chart_center_regular ⟨q, h⟩).1
    have h2 : costaCompactifiedPotential q = 0 := hq
    rw [costaCompactifiedPotential_eq_out,
      costaCompactifiedPotentialCover_of_nonlattice (show Quotient.out q ∉ squareLattice from h1),
      costaGauss_energy h1] at h2
    have hc : 0 < chmPeriodConstant 1 := chm_periodConstant_pos 1 one_pos
    have h3 : 0 < chmSphereDensity (chmPeriodConstant 1) (costaW (Quotient.out q)) := by
      unfold chmSphereDensity; positivity
    have h4 : deriv costaW (Quotient.out q) ≠ 0 := by
      rw [costaW_deriv h1]
      exact div_ne_zero hg costaW_scale_ne
    have h5 : 0 < ‖deriv costaW (Quotient.out q)‖^2 := pow_pos (norm_pos_iff.mpr h4) 2
    exact (mul_pos two_pos (mul_pos h5 h3)).ne' h2
  · exact Or.inl h


end SteklovLean.Costa
