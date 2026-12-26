module

public import SteklovLean.Costa.RescaledBoundaryRayCoverage
public import SteklovLean.Costa.TorusHaarFundamentalCell

@[expose] public section

/-! Exact radial threshold for the actual physical Costa hole in one common
small saddle neighborhood. The threshold comes from the genuine immersion
and the physical frontier, not from the auxiliary graph sphere. -/
noncomputable section
namespace SteklovLean.Costa

open Set Metric
open scoped Topology

lemma costaEuclideanPosition_radial_strictMonoOn (y : ℂ) (hy : ‖y‖ = 1) :
    StrictMonoOn (fun t : ℝ => ‖costaEuclideanCover (omega + t • y)‖)
      (Ioo 0 costaEuclideanPositionSqRadialRadius) := by
  intro s hs t ht hst
  have hsq := costaEuclideanPositionSq_radial_strictMonoOn y hy hs ht hst
  have hsn : 0 ≤ ‖costaEuclideanCover (omega + s • y)‖ := norm_nonneg _
  have htn : 0 ≤ ‖costaEuclideanCover (omega + t • y)‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖costaEuclideanCover (omega + s • y)‖ -
    ‖costaEuclideanCover (omega + t • y)‖)]

/-- Along every unit saddle ray, the actual physical hole cuts the ray exactly
once in a common local interval. Before the crossing the projected point is
outside the physical domain; at and after it the point belongs to the domain.
The identity uses the invariant saddle scale, its genuine position germ, and
the actual physical boundary-ray crossing theorem. -/
theorem costaPhysicalHole_radialThreshold
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧
      R ≤ costaEuclideanPositionSqRadialRadius ∧
      R ≤ 1 / 4 ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
        ∃ tε : ℝ, tε ∈ Ioo 0 R ∧
          costaInvariantTorusSaddleScale (costaTorusProjection (omega + tε • y)) = ε ∧
          ‖costaEuclideanCover (omega + tε • y)‖ = ε ∧
          (∀ t : ℝ, t ∈ Ioo 0 R →
            (costaTorusProjection (omega + t • y) ∈ costaPhysicalHoleDomain ε ↔
              tε ≤ t)) ∧
          (∀ t : ℝ, t ∈ Ioo 0 R →
            costaInvariantTorusSaddleScale (costaTorusProjection (omega + t • y)) =
              ‖costaEuclideanCover (omega + t • y)‖) := by
  obtain ⟨Rscale, hRscale, hscale⟩ := Metric.eventually_nhds_iff.mp
    costaInvariantTorusSaddleScale_lift_eq_position_germ
  let R := min (min costaEuclideanPositionSqRadialRadius Rscale) (1 / 4)
  have hR : 0 < R := lt_min
    (lt_min costaEuclideanPositionSqRadialRadius_pos hRscale) (by norm_num)
  have hRrad : R ≤ costaEuclideanPositionSqRadialRadius := by
    dsimp [R]
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hRsmall : R ≤ Rscale := by
    dsimp [R]
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hRquarter : R ≤ 1 / 4 := by
    dsimp [R]
    exact min_le_right _ _
  obtain ⟨εray, _, hεray, _, hray⟩ :=
    costaPhysicalHoleBoundary_meets_every_saddle_ray hHM (1 / 2)
      (by norm_num) (by norm_num)
  let ε₀ := min εray (Real.pi * R / 2)
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεray (by positivity)
  refine ⟨R, ε₀, hR, hε₀, hRrad, hRquarter, ?_⟩
  intro ε hε hε₀' y hy
  have hεray' : ε < εray := lt_of_lt_of_le hε₀' (min_le_left _ _)
  have hεR : ε < Real.pi * R / 2 := lt_of_lt_of_le hε₀' (min_le_right _ _)
  obtain ⟨tε, htεpos, hratioLo, hratioHi, p, hpfront, hpEq⟩ :=
    hray ε hε hεray' y hy
  have htεle : tε ≤ 2 * ε / Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).2
    have hmul := (div_le_iff₀ hε).mp hratioHi
    nlinarith
  have htεR : tε < R := by
    apply lt_of_le_of_lt htεle
    apply (div_lt_iff₀ Real.pi_pos).2
    nlinarith [hεR]
  have htε : tε ∈ Ioo 0 R := ⟨htεpos, htεR⟩
  have hradial (t : ℝ) (ht : 0 ≤ t) :
      ‖(omega + t • y) - omega‖ = t := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hy]
    simp
  have hzεballR : omega + tε • y ∈ ball omega R := by
    rw [Metric.mem_ball, dist_eq_norm, hradial tε htε.1.le]
    exact htε.2
  have hzεball : omega + tε • y ∈ ball omega Rscale :=
    Metric.ball_subset_ball hRsmall hzεballR
  have hzεradial : omega + tε • y ∈ ball omega costaEuclideanPositionSqRadialRadius :=
    Metric.ball_subset_ball hRrad hzεballR
  have hregular := (costaEuclideanPositionSq_exists_radial_regular_radius).choose_spec.2
    (omega + tε • y) hzεradial
  have hscaleRoot : costaInvariantTorusSaddleScale
      (costaTorusProjection (omega + tε • y)) = ε := by
    have h := frontier_le_subset_eq continuous_const
      costaInvariantTorusSaddleScale_continuous hpfront
    rw [hpEq] at h
    exact h.symm
  have hnormRoot : ‖costaEuclideanCover (omega + tε • y)‖ = ε := by
    calc
      ‖costaEuclideanCover (omega + tε • y)‖ =
          costaInvariantTorusSaddleScale (costaTorusProjection (omega + tε • y)) :=
        (hscale hzεball).symm
      _ = ε := hscaleRoot
  refine ⟨tε, htε, hscaleRoot, hnormRoot, ?_, ?_⟩
  intro t ht
  have hradial_t : ‖(omega + t • y) - omega‖ = t := hradial t ht.1.le
  have hzballR : omega + t • y ∈ ball omega R := by
    rw [Metric.mem_ball, dist_eq_norm, hradial_t]
    exact ht.2
  have hzball : omega + t • y ∈ ball omega Rscale :=
    Metric.ball_subset_ball hRsmall hzballR
  have hzradial : omega + t • y ∈ ball omega costaEuclideanPositionSqRadialRadius :=
    Metric.ball_subset_ball hRrad hzballR
  have hscale_t := hscale hzball
  change costaInvariantTorusSaddleScale (costaTorusProjection (omega + t • y)) =
    ‖costaEuclideanCover (omega + t • y)‖ at hscale_t
  change ε ≤ costaInvariantTorusSaddleScale (costaTorusProjection (omega + t • y)) ↔
    tε ≤ t
  rw [hscale_t, ← hnormRoot]
  have htε' : tε ∈ Ioo 0 costaEuclideanPositionSqRadialRadius :=
    ⟨htε.1, lt_of_lt_of_le htε.2 hRrad⟩
  have ht' : t ∈ Ioo 0 costaEuclideanPositionSqRadialRadius :=
    ⟨ht.1, lt_of_lt_of_le ht.2 hRrad⟩
  constructor
  · intro hεt
    by_contra hnot
    have httε : t < tε := lt_of_not_ge hnot
    have hnormlt := costaEuclideanPosition_radial_strictMonoOn y hy ht' htε' httε
    change ‖costaEuclideanCover (omega + t • y)‖ <
      ‖costaEuclideanCover (omega + tε • y)‖ at hnormlt
    rw [hnormRoot] at hnormlt
    linarith
  · intro htεt
    by_cases heq : tε = t
    · rw [← heq]
    · have hlt : tε < t := lt_of_le_of_ne htεt heq
      have hnormlt := costaEuclideanPosition_radial_strictMonoOn y hy htε' ht' hlt
      change ‖costaEuclideanCover (omega + tε • y)‖ <
        ‖costaEuclideanCover (omega + t • y)‖ at hnormlt
      rw [hnormRoot] at hnormlt
      have hnormlt' : ‖costaEuclideanCover (omega + tε • y)‖ <
          ‖costaEuclideanCover (omega + t • y)‖ := by
        calc
          ‖costaEuclideanCover (omega + tε • y)‖ = ε := hnormRoot
          _ < ‖costaEuclideanCover (omega + t • y)‖ := hnormlt
      exact le_of_lt hnormlt'
  · intro t ht
    have hzball : omega + t • y ∈ ball omega Rscale := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdist : ‖(omega + t • y) - omega‖ = t := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hy]
        simp
      rw [hdist]
      exact lt_of_lt_of_le ht.2 hRsmall
    have hscale_t := hscale hzball
    change costaInvariantTorusSaddleScale
      (costaTorusProjection (omega + t • y)) =
        ‖costaEuclideanCover (omega + t • y)‖ at hscale_t
    exact hscale_t

/-- A centered half-open fundamental cell contains no second lift of the
saddle inside a quarter-radius neighborhood. This combines its exact cell
membership with the square-lattice separation bound. -/
lemma costa_saddleCenteredCell_projection_avoids_image_ball
    (ρ : ℝ) (_hρ : 0 < ρ) (hρhalf : ρ < 1 / 2) (z : ℂ)
    (hz : z ∈ costaPlaneFundamentalCell (-(1 / 2 : ℝ)))
    (hzρ : ρ ≤ ‖z‖) :
    costaTorusProjection (z + omega) ∉
      costaTorusProjection '' ball omega ρ := by
  rintro ⟨w, hw, hproj⟩
  have hnear : ‖w - omega‖ < ρ := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hw
  have hlattice : w - (z + omega) ∈ squareLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp hproj
  by_cases hzero : w - (z + omega) = 0
  · have hwEq : w = z + omega := sub_eq_zero.mp hzero
    have hzsmall : ‖z‖ < ρ := by simpa [hwEq] using hnear
    exact (not_lt_of_ge hzρ) hzsmall
  · let l : squareLattice := ⟨w - (z + omega), hlattice⟩
    have hl : l ≠ 0 := by
      intro he
      apply hzero
      exact congrArg Subtype.val he
    have hlarge := costaSquareLattice_translate_norm_ge_half z hz l hl
    have htranslate : w - omega = z + (l : ℂ) := by
      change w - omega = z + (w - (z + omega))
      ring
    have hsmall : ‖z + (l : ℂ)‖ < ρ := by
      rw [← htranslate]
      exact hnear
    linarith

/-- The physical-hole radial graph description holds on the entire
saddle-centered half-open square cell. The compact sublevel localization
excludes all additional small-scale components outside the local chart, while
the cell's lattice geometry excludes any other lift of the saddle. -/
theorem costaPhysicalHole_radialThreshold_on_saddleCell
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧
      R ≤ costaEuclideanPositionSqRadialRadius ∧ R ≤ 1 / 4 ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
        ∃ tε : ℝ, tε ∈ Ioo 0 R ∧
          costaInvariantTorusSaddleScale (costaTorusProjection (omega + tε • y)) = ε ∧
          (∀ t : ℝ, t ∈ Ioo 0 R →
            costaInvariantTorusSaddleScale (costaTorusProjection (omega + t • y)) =
              ‖costaEuclideanCover (omega + t • y)‖) ∧
          ∀ t : ℝ, 0 < t → t • y ∈ costaPlaneFundamentalCell (-(1 / 2 : ℝ)) →
            (costaTorusProjection (omega + t • y) ∈ costaPhysicalHoleDomain ε ↔
              tε ≤ t) := by
  obtain ⟨R, εlocal, hR, hεlocal, hRrad, hRquarter, hlocal⟩ :=
    costaPhysicalHole_radialThreshold hHM
  let N : Set CostaParameterTorus :=
    costaTorusProjection '' ball omega R
  have hN : N ∈ 𝓝 (costaTorusProjection omega) := by
    have hopen : IsOpen N :=
      isCoveringMap_costaTorusProjection.isOpenMap _ isOpen_ball
    apply hopen.mem_nhds
    exact ⟨omega, Metric.mem_ball_self hR, rfl⟩
  obtain ⟨δ, hδ, _, hscaleSmall⟩ :=
    costa_saddle_two_sided_sublevel_identification hHM hN
  let ε₀ := min εlocal δ
  have hε₀ : 0 < ε₀ := lt_min hεlocal hδ
  have hRhalf : R < 1 / 2 := by linarith [hRquarter]
  refine ⟨R, ε₀, hR, hε₀, hRrad, hRquarter, ?_⟩
  intro ε hε hε₀' y hy
  have hεlocal' : ε < εlocal := lt_of_lt_of_le hε₀' (min_le_left _ _)
  have hεδ : ε < δ := lt_of_lt_of_le hε₀' (min_le_right _ _)
  obtain ⟨tε, htε, hscaleRoot, _hnormRoot, hlocalDomain, hscalePosition⟩ :=
    hlocal ε hε hεlocal' y hy
  refine ⟨tε, htε, hscaleRoot, hscalePosition, ?_⟩
  intro t htpos htcell
  by_cases htR : t < R
  · exact hlocalDomain t ⟨htpos, htR⟩
  · have hRleT : R ≤ t := le_of_not_gt htR
    have hnormLower : R ≤ ‖t • y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos, hy]
      simpa only [mul_one] using hRleT
    have hnotN : costaTorusProjection (omega + t • y) ∉ N := by
      simpa [N, add_comm] using
        (costa_saddleCenteredCell_projection_avoids_image_ball R hR hRhalf
          (t • y) htcell hnormLower)
    have hscaleGt : δ < costaInvariantTorusSaddleScale
        (costaTorusProjection (omega + t • y)) := by
      by_contra h
      have hsmall : costaInvariantTorusSaddleScale
          (costaTorusProjection (omega + t • y)) ≤ δ := le_of_not_gt h
      exact hnotN (hscaleSmall _ hsmall).1
    have hdomain : costaTorusProjection (omega + t • y) ∈
        costaPhysicalHoleDomain ε := by
      change ε ≤ costaInvariantTorusSaddleScale (costaTorusProjection (omega + t • y))
      exact le_of_lt (lt_trans hεδ hscaleGt)
    have hthreshold : tε ≤ t := (le_of_lt htε.2).trans hRleT
    constructor
    · intro _
      exact hthreshold
    · intro _
      exact hdomain

end SteklovLean.Costa
