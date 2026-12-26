module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import SteklovLean.Costa.PhysicalHoleSaddlePolarThreshold

@[expose] public section

/-! Geometry of the actual square-cell cap beyond the inscribed circle.
The half-open fundamental cell is handled by changing representatives on its
excluded sides without changing either the torus point or the Euclidean
radius. -/

noncomputable section
namespace SteklovLean.Costa

open Set Metric
open scoped ContDiff Topology

/-- Every point of the closed centered square has a representative in the
actual half-open fundamental cell with the same norm. On a left or lower edge
the representative is shifted by the corresponding lattice period. -/
theorem costaClosedSquare_has_fundamentalCell_representative (z : ℂ)
    (hre : z.re ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    (him : z.im ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    ∃ z' : ℂ, z' ∈ costaPlaneFundamentalCell (-(1 / 2 : ℝ)) ∧
      costaTorusProjection (z' + omega) = costaTorusProjection (z + omega) ∧
      ‖z'‖ = ‖z‖ := by
  let m : ℤ := if z.re = -(1 / 2 : ℝ) then 1 else 0
  let n : ℤ := if z.im = -(1 / 2 : ℝ) then 1 else 0
  let z' : ℂ := z + (m : ℂ) + (n : ℂ) * Complex.I
  have hm : (m : ℝ) = if z.re = -(1 / 2 : ℝ) then 1 else 0 := by
    simp [m]
  have hn : (n : ℝ) = if z.im = -(1 / 2 : ℝ) then 1 else 0 := by
    simp [n]
  have hz're : z'.re = if z.re = -(1 / 2 : ℝ) then 1 / 2 else z.re := by
    simp [z', Complex.add_re, Complex.mul_re, hm]
    split
    · norm_num at *
      linarith
    · norm_num
  have hz'im : z'.im = if z.im = -(1 / 2 : ℝ) then 1 / 2 else z.im := by
    simp [z', Complex.add_im, Complex.mul_im, hn]
    split
    · norm_num at *
      linarith
    · norm_num
  have hcell : z' ∈ costaPlaneFundamentalCell (-(1 / 2 : ℝ)) := by
    rw [costaPlaneFundamentalCell_mem]
    constructor
    · rw [hz're]
      split_ifs with h
      · constructor <;> norm_num
      · constructor
        · exact lt_of_le_of_ne hre.1 (by
            intro heq
            exact h heq.symm)
        · norm_num at *
          exact hre.2
    · rw [hz'im]
      split_ifs with h
      · constructor <;> norm_num
      · constructor
        · exact lt_of_le_of_ne him.1 (by
            intro heq
            exact h heq.symm)
        · norm_num at *
          exact him.2
  have hperiod : (m : ℂ) + (n : ℂ) * Complex.I ∈ squareLattice := by
    apply PeriodPair.mem_lattice.mpr
    refine ⟨m, n, ?_⟩
    simp [squarePeriods]
  have hprojection : costaTorusProjection (z' + omega) =
      costaTorusProjection (z + omega) := by
    have hshift := costaTorusProjection_add_period (z + omega)
      ⟨(m : ℂ) + (n : ℂ) * Complex.I, hperiod⟩
    have heq : z' + omega =
        (z + omega) + ((m : ℂ) + (n : ℂ) * Complex.I) := by
      dsimp [z']
      abel
    rw [heq]
    exact hshift
  have hnormSq : Complex.normSq z' = Complex.normSq z := by
    rw [Complex.normSq_apply, Complex.normSq_apply, hz're, hz'im]
    by_cases hre' : z.re = -(1 / 2 : ℝ)
    · by_cases him' : z.im = -(1 / 2 : ℝ)
      · norm_num [hre', him']
      · norm_num [hre', him']
    · by_cases him' : z.im = -(1 / 2 : ℝ)
      · norm_num [hre', him']
      · norm_num [hre', him']
  have hnorm : ‖z'‖ = ‖z‖ := by
    have hsq : ‖z'‖ ^ 2 = ‖z‖ ^ 2 := by
      simpa only [Complex.normSq_eq_norm_sq] using hnormSq
    nlinarith [norm_nonneg z', norm_nonneg z]
  exact ⟨z', hcell, hprojection, hnorm⟩

/-- The entire part of the actual square fundamental cell between radius
`1/3` and its exact polar cap lies in the open physical-hole domain, uniformly
for sufficiently small holes. This includes the square's corner rays and its
identified half-open seams. -/
theorem costaPhysicalHole_squareCap_annulus_interior
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ R δ ε₀ : ℝ, 0 < R ∧ R ≤ 1 / 4 ∧ 0 < δ ∧ 0 < ε₀ ∧ ε₀ ≤ δ ∧
      ∀ (ε : ℝ) (_hε : 0 < ε), ε < ε₀ →
        ∀ (θ r : ℝ), r ∈ Set.Icc (1 / 3 : ℝ) (costaSquarePolarRadius θ) →
          costaTorusProjection
              (omega + r • costaPolarUnitDirection θ) ∈
            interior (costaPhysicalHoleDomain ε) := by
  obtain ⟨R, εcell, hR, hεcell, hRradial, hRquarter, _hcell⟩ :=
    costaPhysicalHole_radialThreshold_on_saddleCell hHM
  let N : Set CostaParameterTorus :=
    costaTorusProjection '' Metric.ball omega R
  have hN : N ∈ 𝓝 (costaTorusProjection omega) := by
    have hopen : IsOpen N :=
      isCoveringMap_costaTorusProjection.isOpenMap _ isOpen_ball
    apply hopen.mem_nhds
    exact ⟨omega, Metric.mem_ball_self hR, rfl⟩
  obtain ⟨δ, hδ, _hsmallRegular, hsmallScale⟩ :=
    costa_saddle_two_sided_sublevel_identification hHM hN
  let ε₀ := min εcell δ
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεcell hδ
  refine ⟨R, δ, ε₀, hR, hRquarter, hδ, hε₀, ?_, ?_⟩
  · exact min_le_right _ _
  · intro ε _hε hεsmall θ r hr
    have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
    have hclosedCoords :
        |r * Real.cos θ| ≤ 1 / 2 ∧ |r * Real.sin θ| ≤ 1 / 2 :=
      (costaSquarePolar_coordinate_bound_iff r θ hrpos.le).2 hr.2
    let z : ℂ := r • costaPolarUnitDirection θ
    have hsinRe : ((Real.sin θ : ℂ) * Complex.I).re = 0 := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hsinIm : ((Real.sin θ : ℂ) * Complex.I).im = Real.sin θ := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hdirre : (costaPolarUnitDirection θ).re = Real.cos θ := by
      rw [costaPolarUnitDirection, Complex.add_re, Complex.ofReal_re, hsinRe,
        add_zero]
    have hdirim : (costaPolarUnitDirection θ).im = Real.sin θ := by
      rw [costaPolarUnitDirection, Complex.add_im, Complex.ofReal_im, hsinIm,
        zero_add]
    have hzre : z.re = r * Real.cos θ := by
      calc
        z.re = ((r : ℂ) * costaPolarUnitDirection θ).re := by
          simp [z, Complex.real_smul]
        _ = r * (costaPolarUnitDirection θ).re := by
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
        _ = r * Real.cos θ := by rw [hdirre]
    have hzim : z.im = r * Real.sin θ := by
      calc
        z.im = ((r : ℂ) * costaPolarUnitDirection θ).im := by
          simp [z, Complex.real_smul]
        _ = r * (costaPolarUnitDirection θ).im := by
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]
        _ = r * Real.sin θ := by rw [hdirim]
    have hzclosed : z.re ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
        z.im ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      rw [hzre, hzim]
      exact ⟨abs_le.mp hclosedCoords.1, abs_le.mp hclosedCoords.2⟩
    obtain ⟨z', hz'cell, hz'projection, hz'norm⟩ :=
      costaClosedSquare_has_fundamentalCell_representative z
        hzclosed.1 hzclosed.2
    have hzNorm : ‖z‖ = r := by
      have hrnorm : ‖(r : ℂ)‖ = r := by
        simp [Real.norm_eq_abs, abs_of_nonneg hrpos.le]
      calc
        ‖z‖ = ‖(r : ℂ) * costaPolarUnitDirection θ‖ := by
          simp [z, Complex.real_smul]
        _ = ‖(r : ℂ)‖ * ‖costaPolarUnitDirection θ‖ := norm_mul _ _
        _ = r := by rw [hrnorm, costaPolarUnitDirection_norm, mul_one]
    have hz'lower : R ≤ ‖z'‖ := by
      rw [hz'norm, hzNorm]
      have hRsmall : R ≤ 1 / 4 := hRquarter
      linarith [hr.1]
    let q := costaTorusProjection (omega + z)
    have hqAvoid : q ∉ costaTorusProjection '' Metric.ball omega R := by
      have havoid := costa_saddleCenteredCell_projection_avoids_image_ball
        R hR (by linarith [hRquarter]) z' hz'cell hz'lower
      have hqeq : q = costaTorusProjection (z' + omega) := by
        dsimp [q]
        calc
          costaTorusProjection (omega + z) = costaTorusProjection (z + omega) := by
            rw [add_comm]
          _ = costaTorusProjection (z' + omega) := hz'projection.symm
      rw [hqeq]
      exact havoid
    have hεδ : ε < δ := lt_of_lt_of_le hεsmall (min_le_right _ _)
    have hscaleδ :
        δ < costaInvariantTorusSaddleScale q := by
      by_contra hnot
      have hsmall := hsmallScale q (le_of_not_gt hnot)
      exact hqAvoid hsmall.1
    have hscale : ε < costaInvariantTorusSaddleScale q := hεδ.trans hscaleδ
    have hUopen : IsOpen {p : CostaParameterTorus |
        ε < costaInvariantTorusSaddleScale p} :=
      isOpen_lt continuous_const costaInvariantTorusSaddleScale_continuous
    have hUsubset : {p : CostaParameterTorus |
        ε < costaInvariantTorusSaddleScale p} ⊆ costaPhysicalHoleDomain ε := by
      intro p hp
      change ε ≤ costaInvariantTorusSaddleScale p
      exact hp.le
    have hUinterior : {p : CostaParameterTorus |
        ε < costaInvariantTorusSaddleScale p} ⊆
          interior (costaPhysicalHoleDomain ε) :=
      hUopen.subset_interior_iff.mpr hUsubset
    change q ∈ interior (costaPhysicalHoleDomain ε)
    exact hUinterior hscale

end SteklovLean.Costa
