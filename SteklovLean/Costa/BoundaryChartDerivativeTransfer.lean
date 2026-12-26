module

public import SteklovLean.Costa.LiftedPhysicalBoundaryCollar

@[expose] public section

/-! Combine the actual one-sided Costa boundary collar with the quantitative
inverse-chart differential bounds on one common coordinate box. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
namespace SteklovLean.Costa

open Set Manifold
open scoped NNReal ContDiff Manifold

/-- On one actual Costa normal collar, the weighted-source pullback regularity
and the local two-sided differential bound hold on the same closed half-box.
The chart is the actual quotient normal chart, and the constants may depend
on its boundary center. -/
theorem costa_exists_weighted_source_closed_boundary_coordinates_with_local_derivative_bounds
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ costaPhysicalHoleFrontierRadius hHM ∧
      ∀ (ε : ℝ) (hε : 0 < ε), ε < ρ → ∀ q ∈ frontier (costaPhysicalHoleDomain ε),
        ∃ d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ),
        ∃ r : ℝ, ∃ V W : Set (ℝ × ℝ), ∃ ψ : (ℝ × ℝ) → ℂ,
        ∃ c C : ℝ,
          0 < r ∧ q ∈ d.source ∧ d q = (ε, 0) ∧
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ d.symm d.target ∧
          (∀ p ∈ d.source,
            p ∈ frontier (costaPhysicalHoleDomain ε) ↔ (d p).1 = ε) ∧
          (∀ p ∈ d.source,
            p ∈ costaPhysicalHoleDomain ε ↔ ε ≤ (d p).1) ∧
          IsOpen V ∧ d q ∈ V ∧ V ⊆ d.target ∧
          closure (costaBoundaryCoordinateBox ε r) ⊆ W ∧
          IsOpen W ∧ d q ∈ W ∧ W ⊆ V ∧
          ContDiffOn ℝ ∞ ψ V ∧
          (∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y) ∧
          MapsTo ψ (closure (costaBoundaryCoordinateBox ε r))
            (costaPhysicalHoleClosedLift ε) ∧
          MapsTo ψ (costaBoundaryCoordinateBox ε r)
            (costaPhysicalHoleInteriorLift ε) ∧
          0 < c ∧ 0 < C ∧
          (∀ y ∈ closure (costaBoundaryCoordinateBox ε r), ∀ v : ℝ × ℝ,
            c * ‖v‖ ≤ ‖fderiv ℝ ψ y v‖ ∧
            ‖fderiv ℝ ψ y v‖ ≤ C * ‖v‖) ∧
          ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
            ContDiffOn ℝ 2
              (openLiftReading (costaPhysicalHoleClosedLift ε)
                (costaPhysicalHoleClosedReading ε)
                (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1) ∘ ψ)
              (closure (costaBoundaryCoordinateBox ε r)) := by
  obtain ⟨ρ, hρ, hρle, hcollars⟩ := costa_exists_physical_boundary_convex_collar_radius hHM
  refine ⟨ρ, hρ, hρle, ?_⟩
  intro ε hε hερ q hq
  obtain ⟨d, R, hR, hqs, hcenter, hside, hdomainSide, hd, hdi, _, hclosed, hopen, _⟩ :=
    hcollars ε hε hερ q hq
  obtain ⟨V, hV, hVcenter, hVtarget, ψ, hψ, hproj, W, hW, hWcenter, hWV,
      c, C, hc, hC, hbounds⟩ :=
    costaBoundaryChart_exists_local_uniform_derivative_bounds d hd hdi q hqs
  have hWcoord : (ε, 0) ∈ W := by simpa [hcenter] using hWcenter
  obtain ⟨r₁, hr₁, hrW⟩ := costaBoundaryCoordinateBox_exists_in_open ε W hW hWcoord
  let r := min R r₁
  have hr : 0 < r := lt_min hR hr₁
  have hrR : r ≤ R := min_le_left R r₁
  have hr₁' : r ≤ r₁ := min_le_right R r₁
  have hSclosedW : closure (costaBoundaryCoordinateBox ε r) ⊆ W :=
    (costaBoundaryCoordinateBox_closure_mono ε hr hr₁ hr₁').trans hrW
  have hSclosedV : closure (costaBoundaryCoordinateBox ε r) ⊆ V := hSclosedW.trans hWV
  have hSclosedR : closure (costaBoundaryCoordinateBox ε r) ⊆
      closure (costaBoundaryCoordinateBox ε R) :=
    costaBoundaryCoordinateBox_closure_mono ε hr hR hrR
  have hT : MapsTo ψ (closure (costaBoundaryCoordinateBox ε r))
      (costaPhysicalHoleClosedLift ε) := by
    intro y hy
    change costaTorusProjection (ψ y) ∈ costaPhysicalHoleDomain ε
    rw [hproj y (hSclosedV hy)]
    exact hclosed (hSclosedR hy)
  have hU : MapsTo ψ (costaBoundaryCoordinateBox ε r)
      (costaPhysicalHoleInteriorLift ε) := by
    intro y hy
    change costaTorusProjection (ψ y) ∈ interior (costaPhysicalHoleDomain ε)
    rw [hproj y (hSclosedV (subset_closure hy))]
    apply hopen
    exact ⟨⟨hy.1.1, by linarith [hy.1.2, hrR]⟩,
      ⟨by linarith [hy.2.1, hrR], hy.2.2.trans_le hrR⟩⟩
  refine ⟨d, r, V, W, ψ, c, C, hr, hqs, hcenter, hd, hdi, hside, hdomainSide,
    hV, hVcenter, hVtarget, hSclosedW, hW, hWcenter, hWV, hψ, hproj, hT, hU,
    hc, hC, ?_, ?_⟩
  · intro y hy v
    exact hbounds y (hSclosedW hy) v
  · intro α u
    exact costaPhysicalHoleWeightedSource_contDiffOn_coordinate_closure
      hHM ε hε α u _ V (costaBoundaryCoordinateBox_isOpen ε r)
      (costaBoundaryCoordinateBox_convex ε r)
      (costaBoundaryCoordinateBox_nonempty ε r hr) hV hSclosedV ψ
      (hψ.of_le (by simp)) hT hU

end SteklovLean.Costa
