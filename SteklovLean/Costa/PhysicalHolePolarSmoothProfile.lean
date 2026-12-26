module

public import SteklovLean.Costa.PhysicalHoleRadialFrontierGraph

@[expose] public section

/-! The smooth actual frontier graph and the exact half-open-cell radial
threshold are identified on the same physical hole. This exposes a smooth
lower radial boundary for the exact polar preimage used by the canonical
carrier area measure. -/

noncomputable section
namespace SteklovLean.Costa

open Set
open scoped ContDiff

/-- The exact radial threshold of the physical-hole polar preimage is the
smooth radius of the actual Costa frontier. The cell condition remains
explicit, so the equivalence respects the chosen half-open Haar fundamental
domain and its seams. -/
theorem costaPhysicalHoleSaddlePolar_radialThreshold_eq_smoothProfile
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ Rprofile Rcell ε₀ : ℝ,
      0 < Rprofile ∧ 0 < Rcell ∧ 0 < ε₀ ∧
      Rprofile ≤ costaEuclideanPositionSqRadialRadius ∧
      Rcell ≤ costaEuclideanPositionSqRadialRadius ∧
      Rprofile ≤ 1 / 4 ∧ Rcell ≤ 1 / 4 ∧
      ∀ (ε : ℝ), 0 < ε → ε < ε₀ →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ θ, radius (θ + 2 * Real.pi) = radius θ) ∧
          (∀ θ, radius θ ∈ Set.Ioo 0 Rprofile ∧
            costaInvariantTorusSaddleScale
              (costaTorusProjection
                (omega + radius θ • costaPolarUnitDirection θ)) = ε ∧
            ‖costaEuclideanCover
              (omega + radius θ • costaPolarUnitDirection θ)‖ = ε) ∧
          ∀ (θ r : ℝ), θ ∈ Set.Ioo (-Real.pi) Real.pi → 0 < r →
            (r, θ) ∈ costaPolarPreimage
              (costaPlaneFundamentalCell (-(1 / 2 : ℝ))) →
            ((r, θ) ∈ costaPolarPreimage
                (costaSaddleCenteredTorusRegion
                  (costaPhysicalHoleDomain ε)) ↔
              radius θ ≤ r) := by
  obtain ⟨Rprofile, εprofile, hRprofile, hεprofile, hRprofileRadius,
      hRprofileQuarter, hεprofileFrontier, hprofile⟩ :=
    costaPhysicalHoleBoundary_exists_global_smooth_polar_radius hHM
  obtain ⟨Rcell, εcell, hRcell, hεcell, hRcellRadius, hRcellQuarter,
      hcell⟩ := costaPhysicalHoleSaddlePolar_mem_iff_radialThreshold hHM
  let ε₀ := min εprofile εcell
  have hε₀ : 0 < ε₀ := lt_min hεprofile hεcell
  refine ⟨Rprofile, Rcell, ε₀, hRprofile, hRcell, hε₀,
    hRprofileRadius, hRcellRadius, hRprofileQuarter, hRcellQuarter, ?_⟩
  intro ε hε hεsmall
  have hεprofile' : ε < εprofile :=
    lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεcell' : ε < εcell :=
    lt_of_lt_of_le hεsmall (min_le_right _ _)
  obtain ⟨radius, hradius, hradiusPeriod, hprofile⟩ :=
    hprofile ε hε hεprofile'
  refine ⟨radius, hradius, hradiusPeriod, ?_, ?_⟩
  · intro θ
    exact ⟨(hprofile θ).1.1, (hprofile θ).1.2.1, (hprofile θ).1.2.2.1⟩
  · intro θ r hθ hr hcellPolar
    obtain ⟨rε, hrε, hscaleRoot, hscalePosition, hcellDomain⟩ :=
      hcell ε hε hεcell' θ hθ
    have hprofileInterval : radius θ ∈ Set.Ioo 0
        costaEuclideanPositionSqRadialRadius :=
      ⟨(hprofile θ).1.1.1,
        (hprofile θ).1.1.2.trans_le hRprofileRadius⟩
    have hthresholdInterval : rε ∈ Set.Ioo 0
        costaEuclideanPositionSqRadialRadius :=
      ⟨hrε.1, hrε.2.trans_le hRcellRadius⟩
    have hrootNorm : ‖costaEuclideanCover
        (omega + rε • costaPolarUnitDirection θ)‖ = ε := by
      have hpos := hscalePosition rε hrε
      rw [costaPolarCoord_symm_eq_smul, add_comm] at hpos
      have hscaleRoot' : costaInvariantTorusSaddleScale
          (costaTorusProjection
            (omega + rε • costaPolarUnitDirection θ)) = ε := by
        rw [costaPolarCoord_symm_eq_smul, add_comm] at hscaleRoot
        exact hscaleRoot
      exact hpos.symm.trans hscaleRoot'
    have hprofileNorm : ‖costaEuclideanCover
        (omega + radius θ • costaPolarUnitDirection θ)‖ = ε :=
      (hprofile θ).1.2.2.1
    have hy : ‖costaPolarUnitDirection θ‖ = 1 :=
      costaPolarUnitDirection_norm θ
    have hrootEq : rε = radius θ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmono := costaEuclideanPosition_radial_strictMonoOn
          (costaPolarUnitDirection θ) hy hthresholdInterval hprofileInterval hlt
        change ‖costaEuclideanCover
          (omega + rε • costaPolarUnitDirection θ)‖ <
            ‖costaEuclideanCover
              (omega + radius θ • costaPolarUnitDirection θ)‖ at hmono
        rw [hrootNorm, hprofileNorm] at hmono
        exact (lt_irrefl ε) hmono
      · have hmono := costaEuclideanPosition_radial_strictMonoOn
          (costaPolarUnitDirection θ) hy hprofileInterval hthresholdInterval hgt
        change ‖costaEuclideanCover
          (omega + radius θ • costaPolarUnitDirection θ)‖ <
            ‖costaEuclideanCover
              (omega + rε • costaPolarUnitDirection θ)‖ at hmono
        rw [hprofileNorm, hrootNorm] at hmono
        exact (lt_irrefl ε) hmono
    have hphysical := hcellDomain r hr hcellPolar
    simpa only [hrootEq] using hphysical

end SteklovLean.Costa
