module

public import SteklovLean.Costa.PhysicalHoleSquareCap

@[expose] public section

/-! Smooth angular charts for the four sides of the square-cell radial cap.
The tangent coordinate keeps the side radius nonsingular on its full closed
sector. -/

noncomputable section
namespace SteklovLean.Costa

open Set

/-- The angular chart centered at the `j`th coordinate axis, with tangent
coordinate `t`. -/
def costaSquareCapSectorAngle (j : Fin 4) (t : ℝ) : ℝ :=
  Real.arctan t + (j.val : ℝ) * (Real.pi / 2)

/-- The smooth side radius in tangent coordinates. -/
def costaSquareCapSectorRadius (t : ℝ) : ℝ :=
  Real.sqrt (1 + t ^ 2) / 2

theorem costaSquareCapSectorAngle_hasDerivAt (j : Fin 4) (t : ℝ) :
    HasDerivAt (costaSquareCapSectorAngle j)
      (1 / (1 + t ^ 2)) t := by
  change HasDerivAt (fun x : ℝ => Real.arctan x + (j.val : ℝ) * (Real.pi / 2))
    (1 / (1 + t ^ 2)) t
  simpa only [add_zero] using
    (Real.hasDerivAt_arctan t).add_const ((j.val : ℝ) * (Real.pi / 2))

theorem costaSquareCapSectorRadius_hasDerivAt (t : ℝ) :
    HasDerivAt costaSquareCapSectorRadius
      (t / (2 * Real.sqrt (1 + t ^ 2))) t := by
  have hinner : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have hroot := hinner.sqrt (by positivity : 1 + t ^ 2 ≠ 0)
  have hroot' : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2))
      (t / Real.sqrt (1 + t ^ 2)) t := by
    convert hroot using 1
    field_simp
  change HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2) / 2)
    (t / (2 * Real.sqrt (1 + t ^ 2))) t
  have hdiv := hroot'.div_const (2 : ℝ)
  simpa [div_div, mul_comm] using hdiv


/-- Adjacent side charts meet at exactly the same polar angle. -/
theorem costaSquareCapSector_adjacentAngle (j : Fin 3) :
    costaSquareCapSectorAngle j.castSucc 1 =
      costaSquareCapSectorAngle j.succ (-1) := by
  simp [costaSquareCapSectorAngle, Real.arctan_one]
  ring

/-- The last side chart meets the first one across the polar period. -/
theorem costaSquareCapSector_wrapAngle :
    costaSquareCapSectorAngle (3 : Fin 4) 1 =
      costaSquareCapSectorAngle (0 : Fin 4) (-1) + 2 * Real.pi := by
  norm_num [costaSquareCapSectorAngle, Real.arctan_one]
  ring

/-- On each of the four closed square-side sectors, the exact square-cell
polar radius is the smooth tangent-coordinate graph `sqrt(1+t^2)/2`. -/
theorem costaSquarePolarRadius_sectorAngle (j : Fin 4) (t : ℝ)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    costaSquarePolarRadius (costaSquareCapSectorAngle j t) =
      Real.sqrt (1 + t ^ 2) / 2 := by
  have hdenpos : 0 < Real.sqrt (1 + t ^ 2) := by positivity
  have hcos : Real.cos (Real.arctan t) = 1 / Real.sqrt (1 + t ^ 2) :=
    Real.cos_arctan t
  have hsin : Real.sin (Real.arctan t) = t / Real.sqrt (1 + t ^ 2) :=
    Real.sin_arctan t
  have hcosPos : 0 < 1 / Real.sqrt (1 + t ^ 2) :=
    div_pos one_pos hdenpos
  have htAbs : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
  have hsinLe : |t / Real.sqrt (1 + t ^ 2)| ≤
      1 / Real.sqrt (1 + t ^ 2) := by
    rw [abs_div, abs_of_pos hdenpos]
    exact div_le_div_of_nonneg_right htAbs hdenpos.le
  have hmax : costaSquarePolarMax (costaSquareCapSectorAngle j t) =
      1 / Real.sqrt (1 + t ^ 2) := by
    fin_cases j
    · simp only [costaSquarePolarMax, costaSquareCapSectorAngle,
        Nat.cast_zero, zero_mul, add_zero, hcos, hsin, abs_of_pos hcosPos]
      exact max_eq_left hsinLe
    · have hcosShift : Real.cos (Real.arctan t + Real.pi / 2) =
          -Real.sin (Real.arctan t) := by
        rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
        ring
      have hsinShift : Real.sin (Real.arctan t + Real.pi / 2) =
          Real.cos (Real.arctan t) := by
        rw [Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
        ring
      simp only [costaSquarePolarMax, costaSquareCapSectorAngle,
        Nat.cast_one, one_mul, hcosShift, hsinShift, hcos, hsin,
        abs_neg, abs_of_pos hcosPos]
      exact max_eq_right hsinLe
    · have hcosShift : Real.cos (Real.arctan t + Real.pi) =
          -Real.cos (Real.arctan t) := by
        rw [Real.cos_add, Real.cos_pi, Real.sin_pi]
        ring
      have hsinShift : Real.sin (Real.arctan t + Real.pi) =
          -Real.sin (Real.arctan t) := by
        rw [Real.sin_add, Real.cos_pi, Real.sin_pi]
        ring
      simp only [costaSquarePolarMax, costaSquareCapSectorAngle, Nat.cast_ofNat]
      rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring,
        hcosShift, hsinShift, hcos, hsin]
      simp only [abs_neg, abs_of_pos hcosPos]
      exact max_eq_left hsinLe
    · have hangle : Real.arctan t + (3 : ℝ) * (Real.pi / 2) =
          (Real.arctan t + Real.pi) + Real.pi / 2 := by ring
      have hcosShift : Real.cos ((Real.arctan t + Real.pi) + Real.pi / 2) =
          Real.sin (Real.arctan t) := by
        rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
          Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi]
        ring
      have hsinShift : Real.sin ((Real.arctan t + Real.pi) + Real.pi / 2) =
          -Real.cos (Real.arctan t) := by
        rw [Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
          Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi]
        ring
      simp only [costaSquarePolarMax, costaSquareCapSectorAngle, Nat.cast_ofNat]
      rw [hangle, hcosShift, hsinShift, hcos, hsin]
      simp only [abs_neg, abs_of_pos hcosPos]
      exact max_eq_right hsinLe
  rw [costaSquarePolarRadius, hmax]
  field_simp

/-- The complete tangent-coordinate sector from the inscribed radius to the
actual square cap lifts into the open physical-hole domain. The outer radius
is the exact corner-compatible cell cap, and the parameter remains restricted
to its closed angular sector. -/
theorem costaPhysicalHole_squareCapSector_annulus_interior
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (ε : ℝ) (_hε : 0 < ε), ε < ε₀ →
        ∀ (j : Fin 4) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
          ∀ s : unitInterval,
            costaTorusProjection
                (omega +
                  (1 / 3 + s.1 *
                    (costaSquareCapSectorRadius t - 1 / 3)) •
                    costaPolarUnitDirection
                      (costaSquareCapSectorAngle j t)) ∈
              interior (costaPhysicalHoleDomain ε) := by
  obtain ⟨R, δ, ε₀, hR, hRquarter, hδ, hε₀, hε₀δ, hcap⟩ :=
    costaPhysicalHole_squareCap_annulus_interior hHM
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall j t ht s
  have hcapSector := costaSquarePolarRadius_sectorAngle j t ht
  have hcapLower : (1 / 2 : ℝ) ≤ costaSquareCapSectorRadius t := by
    change (1 / 2 : ℝ) ≤ Real.sqrt (1 + t ^ 2) / 2
    rw [← hcapSector]
    exact costaSquarePolarRadius_lower _
  have hdiff : 0 ≤ costaSquareCapSectorRadius t - 1 / 3 := by
    linarith
  let r := 1 / 3 + s.1 *
    (costaSquareCapSectorRadius t - 1 / 3)
  have hrlo : 1 / 3 ≤ r := by
    dsimp [r]
    nlinarith [mul_nonneg (show 0 ≤ s.1 by exact s.2.1) hdiff]
  have hrhi : r ≤ costaSquareCapSectorRadius t := by
    dsimp [r]
    have hrem : 0 ≤ 1 - s.1 := by linarith [s.2.2]
    nlinarith [mul_nonneg hrem hdiff]
  have hpolar : r ∈ Set.Icc (1 / 3 : ℝ)
      (costaSquarePolarRadius (costaSquareCapSectorAngle j t)) := by
    rw [hcapSector]
    exact ⟨hrlo, hrhi⟩
  exact hcap ε hε hεsmall (costaSquareCapSectorAngle j t) r hpolar

/-- The same sector annulus membership stated in the universal-cover lift used
by the actual Costa source fields. -/
theorem costaPhysicalHole_squareCapSector_annulus_liftInterior
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (ε : ℝ) (_hε : 0 < ε), ε < ε₀ →
        ∀ (j : Fin 4) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
          ∀ s : unitInterval,
            omega +
                (1 / 3 + s.1 *
                  (costaSquareCapSectorRadius t - 1 / 3)) •
                  costaPolarUnitDirection (costaSquareCapSectorAngle j t) ∈
              costaPhysicalHoleInteriorLift ε := by
  simpa only [costaPhysicalHoleInteriorLift, Set.mem_preimage] using
    costaPhysicalHole_squareCapSector_annulus_interior hHM

end SteklovLean.Costa
