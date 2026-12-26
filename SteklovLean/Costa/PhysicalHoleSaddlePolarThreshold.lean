module

public import SteklovLean.Costa.PhysicalHoleRadialThreshold
public import SteklovLean.Costa.PhysicalHoleSaddlePolar

@[expose] public section

/-! Adapter from the physical-hole radial graph on the centered cell to the
article's exact polar-coordinate domain. -/
noncomputable section
namespace SteklovLean.Costa

open Set

def costaPolarUnitDirection (θ : ℝ) : ℂ :=
  (Real.cos θ : ℂ) + Real.sin θ * Complex.I

lemma costaPolarCoord_symm_eq_smul (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = r • costaPolarUnitDirection θ := by
  rw [Complex.polarCoord_symm_apply, costaPolarUnitDirection, Complex.real_smul]

lemma costaPolarUnitDirection_norm (θ : ℝ) : ‖costaPolarUnitDirection θ‖ = 1 := by
  have h := congrArg norm (costaPolarCoord_symm_eq_smul 1 θ)
  rw [Complex.norm_polarCoord_symm] at h
  simpa using h.symm

/-- In the exact saddle-centered polar chart, physical-hole membership is
equivalent to lying beyond the actual Costa boundary radius on that ray. The
half-open cell hypothesis is retained so the statement respects the Haar
fundamental domain at its seams. -/
theorem costaPhysicalHoleSaddlePolar_mem_iff_radialThreshold
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧
      R ≤ costaEuclideanPositionSqRadialRadius ∧ R ≤ 1 / 4 ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∀ θ : ℝ, θ ∈ Ioo (-Real.pi) Real.pi →
          ∃ rε : ℝ, rε ∈ Ioo 0 R ∧
            costaInvariantTorusSaddleScale
              (costaTorusProjection
                (Complex.polarCoord.symm (rε, θ) + omega)) = ε ∧
            (∀ r : ℝ, r ∈ Ioo 0 R →
              costaInvariantTorusSaddleScale
                (costaTorusProjection
                  (Complex.polarCoord.symm (r, θ) + omega)) =
                ‖costaEuclideanCover
                  (Complex.polarCoord.symm (r, θ) + omega)‖) ∧
            ∀ r : ℝ, 0 < r →
              (r, θ) ∈ costaPolarPreimage
                (costaPlaneFundamentalCell (-(1 / 2 : ℝ))) →
              ((r, θ) ∈ costaPolarPreimage
                  (costaSaddleCenteredTorusRegion (costaPhysicalHoleDomain ε)) ↔
                rε ≤ r) := by
  obtain ⟨R, ε₀, hR, hε₀, hRrad, hRquarter, hglobal⟩ :=
    costaPhysicalHole_radialThreshold_on_saddleCell hHM
  refine ⟨R, ε₀, hR, hε₀, hRrad, hRquarter, ?_⟩
  intro ε hε hε₀' θ hθ
  let y := costaPolarUnitDirection θ
  have hy : ‖y‖ = 1 := costaPolarUnitDirection_norm θ
  obtain ⟨rε, hrε, hscaleRoot, hscalePosition, hglobalDomain⟩ :=
    hglobal ε hε hε₀' y hy
  have hrootPoint : Complex.polarCoord.symm (rε, θ) = rε • y :=
    costaPolarCoord_symm_eq_smul rε θ
  have hscaleRoot' : costaInvariantTorusSaddleScale
      (costaTorusProjection (Complex.polarCoord.symm (rε, θ) + omega)) = ε := by
    rw [hrootPoint, add_comm]
    exact hscaleRoot
  refine ⟨rε, hrε, hscaleRoot', ?_, ?_⟩
  · intro r hr
    rw [costaPolarCoord_symm_eq_smul, add_comm]
    exact hscalePosition r hr
  · intro r hr hpolarCell
    have hcellBounds := (costaSquarePolarFundamentalCell_mem_iff r θ hr hθ).mp hpolarCell
    have hpoint : Complex.polarCoord.symm (r, θ) = r • y :=
      costaPolarCoord_symm_eq_smul r θ
    have hcell : r • y ∈ costaPlaneFundamentalCell (-(1 / 2 : ℝ)) := by
      rw [← hpoint]
      exact hpolarCell.2
    have hglobalMembership := hglobalDomain r hr hcell
    have hprojEq : costaTorusProjection (omega + r • y) =
        costaTorusProjection (Complex.polarCoord.symm (r, θ) + omega) := by
      rw [hpoint, add_comm]
    have hphysical :
        costaTorusProjection (Complex.polarCoord.symm (r, θ) + omega) ∈
          costaPhysicalHoleDomain ε ↔ rε ≤ r := by
      simpa only [hprojEq] using hglobalMembership
    have hpolarPhysical :
        (r, θ) ∈ costaPolarPreimage
            (costaSaddleCenteredTorusRegion (costaPhysicalHoleDomain ε)) ↔
          costaTorusProjection (Complex.polarCoord.symm (r, θ) + omega) ∈
            costaPhysicalHoleDomain ε := by
      rw [costaPhysicalHoleSaddlePolar_mem_iff ε r θ hr hθ]
      constructor
      · intro h
        exact h.2.2.2
      · intro h
        exact ⟨hcellBounds.1, hcellBounds.2.1, hcellBounds.2.2, h⟩
    rw [hpolarPhysical]
    exact hphysical

end SteklovLean.Costa
