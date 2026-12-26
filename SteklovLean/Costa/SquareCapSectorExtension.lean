module

public import SteklovLean.Costa.SquareCapSectorGeometry

@[expose] public section

/-! A globally smooth radial graph which agrees with one square side on its
closed tangent sector and collapses to the inscribed circle outside a small
angular collar. This allows global FTC APIs to be applied without evaluating
Costa source fields outside their actual open physical-hole domain. -/

noncomputable section
namespace SteklovLean.Costa

open Set Metric
open scoped ContDiff

theorem costaSquareCapSectorAngle_contDiff (j : Fin 4) :
    ContDiff ℝ ∞ (costaSquareCapSectorAngle j) := by
  unfold costaSquareCapSectorAngle
  exact Real.contDiff_arctan.add contDiff_const

theorem costaSquareCapSectorAngle_deriv_contDiff (j : Fin 4) :
    ContDiff ℝ ∞ (deriv (costaSquareCapSectorAngle j)) :=
  (contDiff_infty_iff_deriv.mp (costaSquareCapSectorAngle_contDiff j)).2

theorem costaSquareCapSectorAngle_deriv_eq (j : Fin 4) (t : ℝ) :
    deriv (costaSquareCapSectorAngle j) t = 1 / (1 + t ^ 2) :=
  (costaSquareCapSectorAngle_hasDerivAt j t).deriv

def costaSquareCapSectorCutoff (δ t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((t ^ 2 - 1) / ((1 + δ) ^ 2 - 1))

def costaSquareCapSectorExtendedRadius (δ t : ℝ) : ℝ :=
  1 / 3 + costaSquareCapSectorCutoff δ t *
    (costaSquareCapSectorRadius t - 1 / 3)

theorem costaSquareCapSectorRadius_contDiff :
    ContDiff ℝ ∞ costaSquareCapSectorRadius := by
  have hinner : ContDiff ℝ ∞ (fun t : ℝ => 1 + t ^ 2) := by fun_prop
  have hsqrt := hinner.sqrt (by intro t; positivity)
  change ContDiff ℝ ∞ (fun t => Real.sqrt (1 + t ^ 2) / 2)
  exact hsqrt.div_const (2 : ℝ)

theorem costaSquareCapSectorCutoff_contDiff (δ : ℝ) :
    ContDiff ℝ ∞ (costaSquareCapSectorCutoff δ) := by
  unfold costaSquareCapSectorCutoff
  fun_prop

theorem costaSquareCapSectorExtendedRadius_contDiff (δ : ℝ) :
    ContDiff ℝ ∞ (costaSquareCapSectorExtendedRadius δ) := by
  unfold costaSquareCapSectorExtendedRadius
  exact contDiff_const.add ((costaSquareCapSectorCutoff_contDiff δ).mul
    (costaSquareCapSectorRadius_contDiff.sub contDiff_const))

theorem costaSquareCapSectorExtendedRadius_hasDerivAt (δ t : ℝ) :
    HasDerivAt (costaSquareCapSectorExtendedRadius δ)
      (deriv (costaSquareCapSectorExtendedRadius δ) t) t :=
  ((costaSquareCapSectorExtendedRadius_contDiff δ).differentiable (by norm_num) t).hasDerivAt

theorem costaSquareCapSectorExtendedRadius_deriv_continuous (δ : ℝ) :
    Continuous (fun t => deriv (costaSquareCapSectorExtendedRadius δ) t) :=
  (costaSquareCapSectorExtendedRadius_contDiff δ).continuous_deriv (by norm_num)

theorem costaSquareCapSectorCutoff_mem_Icc (δ t : ℝ) :
    costaSquareCapSectorCutoff δ t ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [costaSquareCapSectorCutoff]
  have h0 := Real.smoothTransition.nonneg
    ((t ^ 2 - 1) / ((1 + δ) ^ 2 - 1))
  have h1 := Real.smoothTransition.le_one
    ((t ^ 2 - 1) / ((1 + δ) ^ 2 - 1))
  constructor <;> linarith

theorem costaSquareCapSectorRadius_lower (t : ℝ) :
    (1 / 2 : ℝ) ≤ costaSquareCapSectorRadius t := by
  unfold costaSquareCapSectorRadius
  have hsqrt : 1 ≤ Real.sqrt (1 + t ^ 2) := by
    calc
      1 = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
  linarith

theorem costaSquareCapSectorExtendedRadius_lower (δ t : ℝ) :
    (1 / 3 : ℝ) ≤ costaSquareCapSectorExtendedRadius δ t := by
  have hc := (costaSquareCapSectorCutoff_mem_Icc δ t).1
  have hr := costaSquareCapSectorRadius_lower t
  dsimp [costaSquareCapSectorExtendedRadius]
  nlinarith [mul_nonneg hc (show 0 ≤ costaSquareCapSectorRadius t - 1 / 3 by linarith)]


theorem costaSquareCapSectorExtendedRadius_eq_sectorRadius
    (δ t : ℝ) (hδ : 0 < δ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    costaSquareCapSectorExtendedRadius δ t = costaSquareCapSectorRadius t := by
  have hden : 0 < (1 + δ) ^ 2 - 1 := by nlinarith
  have ht2 : t ^ 2 ≤ 1 := by
    rcases ht with ⟨hlo, hhi⟩
    nlinarith
  have harg : (t ^ 2 - 1) / ((1 + δ) ^ 2 - 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  rw [costaSquareCapSectorExtendedRadius, costaSquareCapSectorCutoff,
    Real.smoothTransition.zero_of_nonpos harg]
  ring

theorem costaSquareCapSectorExtendedRadius_eq_third
    (δ t : ℝ) (hδ : 0 < δ)
    (ht : (1 + δ) ^ 2 ≤ t ^ 2) :
    costaSquareCapSectorExtendedRadius δ t = 1 / 3 := by
  have hden : 0 < (1 + δ) ^ 2 - 1 := by nlinarith
  have harg : 1 ≤ (t ^ 2 - 1) / ((1 + δ) ^ 2 - 1) := by
    rw [one_le_div₀ hden]
    linarith
  rw [costaSquareCapSectorExtendedRadius, costaSquareCapSectorCutoff,
    Real.smoothTransition.one_of_one_le harg]
  ring

theorem costaSquareCapSectorExtendedRadius_corner_eq (δ : ℝ) :
    costaSquareCapSectorExtendedRadius δ 1 =
      costaSquareCapSectorExtendedRadius δ (-1) := by
  simp [costaSquareCapSectorExtendedRadius, costaSquareCapSectorCutoff,
    costaSquareCapSectorRadius]

/-- Openness of the actual lifted physical-hole domain supplies a uniform
angular collar beyond the two endpoints of a closed tangent sector. The
continued side-radius chart is used only inside this collar. -/
theorem costaPhysicalHole_squareCapSector_sideChart_collar
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (ε : ℝ) (_hε : 0 < ε), ε < ε₀ → ∀ (j : Fin 4),
        ∃ η : ℝ, 0 < η ∧
          ∀ (t : ℝ), |t| < 1 + η → ∀ s : unitInterval,
            omega +
                (1 / 3 + s.1 *
                  (costaSquareCapSectorRadius t - 1 / 3)) •
                  costaPolarUnitDirection (costaSquareCapSectorAngle j t) ∈
              costaPhysicalHoleInteriorLift ε := by
  obtain ⟨ε₀, hε₀, hsector⟩ :=
    costaPhysicalHole_squareCapSector_annulus_liftInterior hHM
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε _hε hεlt j
  let F : ℝ × unitInterval → ℂ := fun p =>
    omega + (1 / 3 + p.2.1 *
      (costaSquareCapSectorRadius p.1 - 1 / 3)) •
      costaPolarUnitDirection (costaSquareCapSectorAngle j p.1)
  have hangle : Continuous (costaSquareCapSectorAngle j) := by
    unfold costaSquareCapSectorAngle
    exact Real.continuous_arctan.add continuous_const
  have hradius : Continuous costaSquareCapSectorRadius :=
    costaSquareCapSectorRadius_contDiff.continuous
  have hdir : Continuous costaPolarUnitDirection := by
    fun_prop [costaPolarUnitDirection]
  have hF : Continuous F := by
    dsimp [F]
    have hscale : Continuous (fun p : ℝ × unitInterval =>
        1 / 3 + p.2.1 * (costaSquareCapSectorRadius p.1 - 1 / 3)) := by
      exact continuous_const.add
        ((continuous_subtype_val.comp continuous_snd).mul
          ((hradius.sub continuous_const).comp continuous_fst))
    exact continuous_const.add
      (hscale.smul (hdir.comp (hangle.comp continuous_fst)))
  let K : Set (ℝ × unitInterval) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.univ
  let U : Set (ℝ × unitInterval) := F ⁻¹' costaPhysicalHoleInteriorLift ε
  have hUopen : IsOpen U :=
    (costaPhysicalHoleInteriorLift_isOpen ε).preimage hF
  have hKU : K ⊆ U := by
    intro p hp
    rcases hp with ⟨ht, hs⟩
    change F p ∈ costaPhysicalHoleInteriorLift ε
    exact hsector ε _hε hεlt j p.1 ht p.2
  have hKcompact : IsCompact K := isCompact_Icc.prod isCompact_univ
  obtain ⟨δ, hδ, hthick⟩ := hKcompact.exists_thickening_subset_open hUopen hKU
  let η := δ / 2
  refine ⟨η, by dsimp [η]; positivity, ?_⟩
  intro t ht s
  let t₀ := min 1 (max (-1) t)
  have ht₀ : t₀ ∈ Set.Icc (-1 : ℝ) 1 := by
    dsimp [t₀]
    constructor
    · exact le_min (by norm_num) (le_max_left _ _)
    · exact min_le_left _ _
  have hdist : dist t t₀ < δ := by
    have ⟨hlo, hhi⟩ := abs_lt.mp ht
    by_cases hupper : 1 < t
    · have ht₀eq : t₀ = 1 := by simp [t₀, le_of_lt hupper]
      rw [ht₀eq, Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ t - 1)]
      dsimp [η] at hhi
      linarith
    · by_cases hlower : t < -1
      · have ht₀eq : t₀ = -1 := by simp [t₀, le_of_lt hlower]
        rw [ht₀eq, Real.dist_eq, abs_of_nonpos (by linarith : t - (-1) ≤ 0)]
        dsimp [η] at hlo
        linarith
      · have ht₀eq : t₀ = t := by simp [t₀, not_lt.mp hupper, not_lt.mp hlower]
        rw [ht₀eq]
        simpa using hδ
  have hnear : (t, s) ∈ Metric.thickening δ K := by
    rw [Metric.mem_thickening_iff_exists_edist_lt]
    refine ⟨(t₀, s), ⟨ht₀, Set.mem_univ _⟩, ?_⟩
    rw [edist_dist, dist_prod_same_right, ENNReal.ofReal_lt_ofReal_iff hδ]
    exact hdist
  change F (t, s) ∈ costaPhysicalHoleInteriorLift ε
  exact hthick hnear

/-- A smooth global cap extension agrees with the exact square side on its
closed sector and keeps the entire interpolating annulus inside the actual
physical-hole lift. Away from a collar of the two corners it collapses to the
inscribed radius, where the all-angle square-annulus localization applies. -/
theorem costaPhysicalHole_squareCapSector_extendedRadius_liftInterior
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (ε : ℝ) (_hε : 0 < ε), ε < ε₀ →
        ∃ δ : ℝ, 0 < δ ∧
          (∀ (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
            costaSquareCapSectorExtendedRadius δ t = costaSquareCapSectorRadius t) ∧
          (∀ (t : ℝ), (1 / 3 : ℝ) ≤ costaSquareCapSectorExtendedRadius δ t) ∧
          (∀ (j : Fin 4) (t : ℝ) (s : unitInterval),
            omega +
                (1 / 3 + s.1 *
                  (costaSquareCapSectorExtendedRadius δ t - 1 / 3)) •
                  costaPolarUnitDirection (costaSquareCapSectorAngle j t) ∈
              costaPhysicalHoleInteriorLift ε) := by
  obtain ⟨_Rcap, _δcap, εcap, _hRcap, _hRcapQuarter, _hδcap,
      hεcap, _hεcapδ, hcap⟩ :=
    costaPhysicalHole_squareCap_annulus_interior hHM
  obtain ⟨εcollar, hεcollar, hcollar⟩ :=
    costaPhysicalHole_squareCapSector_sideChart_collar hHM
  let ε₀ := min εcap εcollar
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; exact lt_min hεcap hεcollar
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall
  have hεcapsmall : ε < εcap := (lt_min_iff.mp hεsmall).1
  have hεcollarsmall : ε < εcollar := (lt_min_iff.mp hεsmall).2
  obtain ⟨η0, hη0, hside0⟩ := hcollar ε hε hεcollarsmall (0 : Fin 4)
  obtain ⟨η1, hη1, hside1⟩ := hcollar ε hε hεcollarsmall (1 : Fin 4)
  obtain ⟨η2, hη2, hside2⟩ := hcollar ε hε hεcollarsmall (2 : Fin 4)
  obtain ⟨η3, hη3, hside3⟩ := hcollar ε hε hεcollarsmall (3 : Fin 4)
  let η := min η0 (min η1 (min η2 η3))
  have hη : 0 < η := lt_min hη0 (lt_min hη1 (lt_min hη2 hη3))
  let δ := η / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδη : δ ≤ η := by dsimp [δ]; linarith
  have hη0le : η ≤ η0 := by dsimp [η]; exact min_le_left _ _
  have hη1le : η ≤ η1 := by dsimp [η]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hη2le : η ≤ η2 := by
    dsimp [η]
    exact le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))
  have hη3le : η ≤ η3 := by
    dsimp [η]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδ0 : δ ≤ η0 := le_trans hδη hη0le
  have hδ1 : δ ≤ η1 := le_trans hδη hη1le
  have hδ2 : δ ≤ η2 := le_trans hδη hη2le
  have hδ3 : δ ≤ η3 := le_trans hδη hη3le
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · intro t ht
    exact costaSquareCapSectorExtendedRadius_eq_sectorRadius δ t hδ ht
  · intro t
    exact costaSquareCapSectorExtendedRadius_lower δ t
  · have hdomain (j : Fin 4) (ηj : ℝ) (hδη : δ ≤ ηj)
        (hside : ∀ (t : ℝ), |t| < 1 + ηj → ∀ s : unitInterval,
          omega +
              (1 / 3 + s.1 *
                (costaSquareCapSectorRadius t - 1 / 3)) •
                costaPolarUnitDirection (costaSquareCapSectorAngle j t) ∈
            costaPhysicalHoleInteriorLift ε) :
        ∀ (t : ℝ) (s : unitInterval),
          omega +
              (1 / 3 + s.1 *
                (costaSquareCapSectorExtendedRadius δ t - 1 / 3)) •
                costaPolarUnitDirection (costaSquareCapSectorAngle j t) ∈
            costaPhysicalHoleInteriorLift ε := by
      intro t s
      let arg := (t ^ 2 - 1) / ((1 + δ) ^ 2 - 1)
      have hden : 0 < (1 + δ) ^ 2 - 1 := by nlinarith
      by_cases harg : 1 ≤ arg
      · change 1 ≤ (t ^ 2 - 1) / ((1 + δ) ^ 2 - 1) at harg
        have htsq : (1 + δ) ^ 2 ≤ t ^ 2 := by
          rw [one_le_div₀ hden] at harg
          nlinarith
        have hcollapse := costaSquareCapSectorExtendedRadius_eq_third δ t hδ htsq
        have hradius : 1 / 3 + s.1 *
            (costaSquareCapSectorExtendedRadius δ t - 1 / 3) = 1 / 3 := by
          rw [hcollapse]
          ring
        have hcapLower : (1 / 3 : ℝ) ≤ costaSquarePolarRadius
            (costaSquareCapSectorAngle j t) := by
          linarith [costaSquarePolarRadius_lower
            (costaSquareCapSectorAngle j t)]
        have hactual := hcap ε hε hεcapsmall
          (costaSquareCapSectorAngle j t) (1 / 3) ⟨le_rfl, hcapLower⟩
        change omega +
            (1 / 3 + s.1 *
              (costaSquareCapSectorExtendedRadius δ t - 1 / 3)) •
              costaPolarUnitDirection (costaSquareCapSectorAngle j t) ∈
            costaPhysicalHoleInteriorLift ε
        rw [hradius]
        change costaTorusProjection
          (omega + (1 / 3 : ℝ) •
            costaPolarUnitDirection (costaSquareCapSectorAngle j t)) ∈
          interior (costaPhysicalHoleDomain ε)
        exact hactual
      · have hfrac : arg < 1 := lt_of_not_ge harg
        have htsq : t ^ 2 < (1 + δ) ^ 2 := by
          dsimp [arg] at hfrac
          rw [div_lt_one hden] at hfrac
          nlinarith
        have htabs : |t| < 1 + δ := by
          rw [abs_lt]
          constructor <;> nlinarith [sq_nonneg (t - (1 + δ)),
            sq_nonneg (t + (1 + δ))]
        have hcollarrange : |t| < 1 + ηj := by linarith
        have hc := costaSquareCapSectorCutoff_mem_Icc δ t
        let s' : unitInterval := ⟨s.1 * costaSquareCapSectorCutoff δ t, by
          constructor
          · exact mul_nonneg s.2.1 hc.1
          · calc
              s.1 * costaSquareCapSectorCutoff δ t ≤
                  1 * costaSquareCapSectorCutoff δ t :=
                mul_le_mul_of_nonneg_right s.2.2 hc.1
              _ ≤ 1 := by nlinarith [hc.2]
          ⟩
        have hradius : 1 / 3 + s.1 *
            (costaSquareCapSectorExtendedRadius δ t - 1 / 3) =
              1 / 3 + s'.1 *
                (costaSquareCapSectorRadius t - 1 / 3) := by
          dsimp [s', costaSquareCapSectorExtendedRadius,
            costaSquareCapSectorCutoff]
          ring
        have hactual := hside t hcollarrange s'
        change omega +
            (1 / 3 + s.1 *
              (costaSquareCapSectorExtendedRadius δ t - 1 / 3)) •
              costaPolarUnitDirection (costaSquareCapSectorAngle j t) ∈
            costaPhysicalHoleInteriorLift ε
        rw [hradius]
        exact hactual
    intro j
    fin_cases j
    · exact hdomain 0 η0 hδ0 hside0
    · exact hdomain 1 η1 hδ1 hside1
    · exact hdomain 2 η2 hδ2 hside2
    · exact hdomain 3 η3 hδ3 hside3

end SteklovLean.Costa
