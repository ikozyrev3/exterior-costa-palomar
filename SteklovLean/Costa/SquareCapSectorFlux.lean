module

public import SteklovLean.Costa.PhysicalHolePolarSourceDerivative
public import SteklovLean.Costa.PolarBoundaryMeasure
public import SteklovLean.Costa.SquareCapSectorExtension

@[expose] public section

/-! Actual Costa polar Green fields pulled back to a smooth tangent chart of
one square-cap sector. The angular derivative is included in the radial field,
so the generic annular divergence theorem integrates the correctly weighted
coordinate expression in the tangent parameter. -/

noncomputable section
namespace SteklovLean.Costa

open Set
open scoped ContDiff NNReal

/-- Radial Green component pulled back by the tangent-sector angular chart,
including the angular Jacobian. -/
def costaPhysicalHoleSquareSectorRadialFluxField
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (j : Fin 4) (p : ℝ × ℝ) : ℝ :=
  deriv (costaSquareCapSectorAngle j) p.1 *
    costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
      (costaSquareCapSectorAngle j p.1, p.2)

/-- Angular Green component pulled back by the tangent-sector angular chart. -/
def costaPhysicalHoleSquareSectorAngularFluxField
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (j : Fin 4) (p : ℝ × ℝ) : ℝ :=
  costaPhysicalHolePolarAngularFluxField hHM ε hε α u v
    (costaSquareCapSectorAngle j p.1, p.2)

theorem costaPhysicalHolePolarAngularFluxField_period
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (θ r : ℝ) :
    costaPhysicalHolePolarAngularFluxField hHM ε hε α u v (θ + 2 * Real.pi, r) =
      costaPhysicalHolePolarAngularFluxField hHM ε hε α u v (θ, r) := by
  simp [costaPhysicalHolePolarAngularFluxField, costaPolarUnitDirection_period]

theorem costaPhysicalHoleSquareSectorAngularFluxField_adjacent_trace
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (j : Fin 3) (r : ℝ) :
    costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v j.castSucc
        (1, r) =
      costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v j.succ
        (-1, r) := by
  simp [costaPhysicalHoleSquareSectorAngularFluxField,
    costaSquareCapSector_adjacentAngle]

theorem costaPhysicalHoleSquareSectorAngularFluxField_wrap_trace
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (r : ℝ) :
    costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v (3 : Fin 4)
        (1, r) =
      costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v (0 : Fin 4)
        (-1, r) := by
  rw [costaPhysicalHoleSquareSectorAngularFluxField,
    costaSquareCapSector_wrapAngle]
  exact costaPhysicalHolePolarAngularFluxField_period hHM ε hε α u v
    (costaSquareCapSectorAngle (0 : Fin 4) (-1)) r

/-- The angular flux carried by the upper cut of one sector agrees in its
line integral with the lower cut of the next sector. The endpoint radii match
at the square corner and the actual source field has the same trace there. -/
theorem costaPhysicalHoleSquareSector_adjacentSeam_integral
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (δ : ℝ) (j : Fin 3) :
    (∫ r in (1 / 3 : ℝ)..costaSquareCapSectorExtendedRadius δ 1,
      costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v
        j.castSucc (1, r)) =
      ∫ r in (1 / 3 : ℝ)..costaSquareCapSectorExtendedRadius δ (-1),
        costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v
          j.succ (-1, r) := by
  have hcorner := costaSquareCapSectorExtendedRadius_corner_eq δ
  rw [hcorner]
  apply intervalIntegral.integral_congr
  intro r _
  exact costaPhysicalHoleSquareSectorAngularFluxField_adjacent_trace
    hHM ε hε α u v j r

/-- The final and first sector have matching angular cut flux integrals across
the polar period. This includes the square corner radius and the actual
periodicity of the Costa source gradient. -/
theorem costaPhysicalHoleSquareSector_wrapSeam_integral
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (δ : ℝ) :
    (∫ r in (1 / 3 : ℝ)..costaSquareCapSectorExtendedRadius δ 1,
      costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v
        (3 : Fin 4) (1, r)) =
      ∫ r in (1 / 3 : ℝ)..costaSquareCapSectorExtendedRadius δ (-1),
        costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v
          (0 : Fin 4) (-1, r) := by
  have hcorner := costaSquareCapSectorExtendedRadius_corner_eq δ
  rw [hcorner]
  apply intervalIntegral.integral_congr
  intro r _
  exact costaPhysicalHoleSquareSectorAngularFluxField_wrap_trace
    hHM ε hε α u v r

/-- Net angular flux through the two tangent cuts of one sector. -/
def costaPhysicalHoleSquareSectorCutFlux
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (δ : ℝ) (j : Fin 4) : ℝ :=
  (∫ r in (1 / 3 : ℝ)..costaSquareCapSectorExtendedRadius δ 1,
    costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v j (1, r)) -
  (∫ r in (1 / 3 : ℝ)..costaSquareCapSectorExtendedRadius δ (-1),
    costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v j (-1, r))

/-- Bulk integral of the actual polar divergence in one tangent-coordinate
sector. The radial component includes the angular-chart Jacobian. -/
def costaPhysicalHoleSquareSectorBulk
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (δ : ℝ) (j : Fin 4) : ℝ :=
  ∫ t in (-1 : ℝ)..1,
    ∫ r in (1 / 3 : ℝ)..costaSquareCapSectorExtendedRadius δ t,
      costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v j (t, r) +
        r * (fderiv ℝ
          (costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v j)
          (t, r)) (0, 1) +
        (fderiv ℝ
          (costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v j)
          (t, r)) (1, 0)

/-- The genuine square-edge and inner-circle boundary fluxes of one sector. -/
def costaPhysicalHoleSquareSectorOuterFlux
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (δ : ℝ) (j : Fin 4) : ℝ :=
  ∫ t in (-1 : ℝ)..1,
    (costaSquareCapSectorExtendedRadius δ t *
        costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v j
          (t, costaSquareCapSectorExtendedRadius δ t) -
      deriv (costaSquareCapSectorExtendedRadius δ) t *
        costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v j
          (t, costaSquareCapSectorExtendedRadius δ t)) -
      ((1 / 3 : ℝ) *
          costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v j
            (t, 1 / 3) - 0 *
          costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v j
            (t, 1 / 3))

/-- The four actual square-cap sectors have zero total artificial-cut flux:
every tangent cut is shared by two adjacent sectors, including the polar wrap. -/
theorem costaPhysicalHoleSquareSector_fourCutFluxes_cancel
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (δ : ℝ) :
    costaPhysicalHoleSquareSectorCutFlux hHM ε hε α u v δ (0 : Fin 4) +
      costaPhysicalHoleSquareSectorCutFlux hHM ε hε α u v δ (1 : Fin 4) +
      costaPhysicalHoleSquareSectorCutFlux hHM ε hε α u v δ (2 : Fin 4) +
      costaPhysicalHoleSquareSectorCutFlux hHM ε hε α u v δ (3 : Fin 4) = 0 := by
  have h01 := costaPhysicalHoleSquareSector_adjacentSeam_integral
    hHM ε hε α u v δ (0 : Fin 3)
  have h12 := costaPhysicalHoleSquareSector_adjacentSeam_integral
    hHM ε hε α u v δ (1 : Fin 3)
  have h23 := costaPhysicalHoleSquareSector_adjacentSeam_integral
    hHM ε hε α u v δ (2 : Fin 3)
  have h30 := costaPhysicalHoleSquareSector_wrapSeam_integral
    hHM ε hε α u v δ
  have h01' :
      (∫ r in (1 / 3 : ℝ)..costaSquareCapSectorExtendedRadius δ 1,
        costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v
          (0 : Fin 4) (1, r)) =
      ∫ r in (1 / 3 : ℝ)..costaSquareCapSectorExtendedRadius δ (-1),
        costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v
          (1 : Fin 4) (-1, r) := by simpa using h01
  have h12' :
      (∫ r in (1 / 3 : ℝ)..costaSquareCapSectorExtendedRadius δ 1,
        costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v
          (1 : Fin 4) (1, r)) =
      ∫ r in (1 / 3 : ℝ)..costaSquareCapSectorExtendedRadius δ (-1),
        costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v
          (2 : Fin 4) (-1, r) := by simpa using h12
  have h23' :
      (∫ r in (1 / 3 : ℝ)..costaSquareCapSectorExtendedRadius δ 1,
        costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v
          (2 : Fin 4) (1, r)) =
      ∫ r in (1 / 3 : ℝ)..costaSquareCapSectorExtendedRadius δ (-1),
        costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v
          (3 : Fin 4) (-1, r) := by simpa using h23
  have h30' :
      (∫ r in (1 / 3 : ℝ)..costaSquareCapSectorExtendedRadius δ 1,
        costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v
          (3 : Fin 4) (1, r)) =
      ∫ r in (1 / 3 : ℝ)..costaSquareCapSectorExtendedRadius δ (-1),
        costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v
          (0 : Fin 4) (-1, r) := h30
  simp only [costaPhysicalHoleSquareSectorCutFlux]
  linarith [h01', h12', h23', h30']

/-- Direct divergence balance for an actual Costa source on one smooth global
extension of a square-cap sector. The outer graph agrees with the exact square
cap throughout `[-1,1]`; regularity outside this sector is obtained from the
actual lift-domain collar, while the integrated geometry remains exact. -/
theorem costaPhysicalHole_squareCapSector_directDivergence
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (j : Fin 4) (δ : ℝ)
    (hDomain : ∀ t (s : unitInterval),
      omega +
          (1 / 3 + s.1 *
            (costaSquareCapSectorExtendedRadius δ t - 1 / 3)) •
            costaPolarUnitDirection (costaSquareCapSectorAngle j t) ∈
        costaPhysicalHoleInteriorLift ε) :
    (∫ t in (-1 : ℝ)..1,
      ∫ r in (1 / 3 : ℝ)..costaSquareCapSectorExtendedRadius δ t,
        costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v j (t, r) +
          r * (fderiv ℝ
            (costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v j)
            (t, r)) (0, 1) +
          (fderiv ℝ
            (costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v j)
            (t, r)) (1, 0)) =
      (∫ t in (-1 : ℝ)..1,
        (costaSquareCapSectorExtendedRadius δ t *
            costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v j
              (t, costaSquareCapSectorExtendedRadius δ t) -
          deriv (costaSquareCapSectorExtendedRadius δ) t *
            costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v j
              (t, costaSquareCapSectorExtendedRadius δ t)) -
          ((1 / 3 : ℝ) *
              costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v j
                (t, 1 / 3) - 0 *
              costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v j
                (t, 1 / 3))) +
        ((∫ r in (1 / 3 : ℝ)..
            costaSquareCapSectorExtendedRadius δ 1,
            costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v j (1, r)) -
          ∫ r in (1 / 3 : ℝ)..
            costaSquareCapSectorExtendedRadius δ (-1),
            costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v j (-1, r)) := by
  let ρ : ℝ → ℝ := fun _ => 1 / 3
  let R : ℝ → ℝ := fun _ => 0
  let σ : ℝ → ℝ := costaSquareCapSectorExtendedRadius δ
  let S : ℝ → ℝ := fun t => deriv (costaSquareCapSectorExtendedRadius δ) t
  let P : ℝ × ℝ → ℝ := costaPhysicalHoleSquareSectorRadialFluxField
    hHM ε hε α u v j
  let DP : ℝ × ℝ → ℝ := fun p => (fderiv ℝ P p) (0, 1)
  let B : ℝ × ℝ → ℝ := costaPhysicalHoleSquareSectorAngularFluxField
    hHM ε hε α u v j
  let DB : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fderiv ℝ B
  let radius : ℝ × unitInterval → ℝ := fun p =>
    ρ p.1 + p.2.1 * (σ p.1 - ρ p.1)
  let curve : ℝ × unitInterval → ℝ × ℝ := fun p => (p.1, radius p)
  let angularChart : ℝ × ℝ → ℝ × ℝ := fun p =>
    (costaSquareCapSectorAngle j p.1, p.2)
  have hangle : ContDiff ℝ ∞ (costaSquareCapSectorAngle j) :=
    costaSquareCapSectorAngle_contDiff j
  have hangleRate : ContDiff ℝ ∞ (deriv (costaSquareCapSectorAngle j)) :=
    costaSquareCapSectorAngle_deriv_contDiff j
  have hAngularChart : ContDiff ℝ ∞ angularChart := by
    dsimp [angularChart]
    exact (hangle.comp contDiff_fst).prodMk contDiff_snd
  have hRateAt (t : ℝ) : ContDiffAt ℝ 1
      (deriv (costaSquareCapSectorAngle j)) t :=
    (hangleRate.contDiffAt (x := t)).of_le (by norm_num)
  have hσcont : Continuous σ := by
    exact (costaSquareCapSectorExtendedRadius_contDiff δ).continuous
  have hScont : Continuous S := by
    exact costaSquareCapSectorExtendedRadius_deriv_continuous δ
  have hRcont : Continuous R := continuous_const
  have hρcont : Continuous ρ := continuous_const
  have hradius : Continuous radius := by
    dsimp [radius, ρ, σ]
    exact continuous_const.add
      ((continuous_subtype_val.comp continuous_snd).mul
        ((hσcont.sub continuous_const).comp continuous_fst))
  have hcurve : Continuous curve := continuous_fst.prodMk hradius
  have hPAt (p : ℝ × unitInterval) :
      ContDiffAt ℝ 1 P (curve p) := by
    let θ := costaSquareCapSectorAngle j p.1
    let r := radius p
    have hz := hDomain p.1 p.2
    have hP0 := costaPhysicalHolePolarRadialFluxField_contDiffAt
      hHM ε hε α u v θ r (by simpa [θ, r, radius, ρ, σ] using hz)
    have hchartAt : ContDiffAt ℝ 1 angularChart (curve p) := by
      exact (hAngularChart.contDiffAt (x := curve p)).of_le (by norm_num)
    have hPcomp : ContDiffAt ℝ 1
        (fun q => costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
          (costaSquareCapSectorAngle j q.1, q.2)) (curve p) := by
      change ContDiffAt ℝ 1
        (costaPhysicalHolePolarRadialFluxField hHM ε hε α u v ∘ angularChart)
        (curve p)
      exact (hP0.of_le (by norm_num)).comp (curve p) hchartAt
    have hrateAt : ContDiffAt ℝ 1
        (fun q : ℝ × ℝ => deriv (costaSquareCapSectorAngle j) q.1)
        (curve p) := by
      have hc := (hRateAt (curve p).1).comp (curve p) contDiffAt_fst
      simpa [Function.comp_def] using hc
    change ContDiffAt ℝ 1
      (fun q => deriv (costaSquareCapSectorAngle j) q.1 *
        costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
          (costaSquareCapSectorAngle j q.1, q.2)) (curve p)
    exact hrateAt.mul hPcomp
  have hBAt (p : ℝ × unitInterval) :
      ContDiffAt ℝ 1 B (curve p) := by
    let θ := costaSquareCapSectorAngle j p.1
    let r := radius p
    have hz := hDomain p.1 p.2
    have hB0 := costaPhysicalHolePolarAngularFluxField_contDiffAt
      hHM ε hε α u v θ r (by simpa [θ, r, radius, ρ, σ] using hz)
    have hchartAt : ContDiffAt ℝ 1 angularChart (curve p) := by
      exact (hAngularChart.contDiffAt (x := curve p)).of_le (by norm_num)
    change ContDiffAt ℝ 1
      (costaPhysicalHolePolarAngularFluxField hHM ε hε α u v ∘ angularChart)
      (curve p)
    exact (hB0.of_le (by norm_num)).comp (curve p) hchartAt
  have hPcont : Continuous (fun p : ℝ × unitInterval => P (curve p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (hPAt p).continuousAt.comp hcurve.continuousAt
  have hDPcont : Continuous (fun p : ℝ × unitInterval => DP (curve p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hf := (hPAt p).continuousAt_fderiv (by norm_num)
    have hc := hf.comp hcurve.continuousAt
    change ContinuousAt (fun q : ℝ × unitInterval =>
      (fderiv ℝ P (curve q)) (0, 1)) p
    exact hc.clm_apply continuousAt_const
  have hBcont : Continuous (fun p : ℝ × unitInterval => B (curve p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (hBAt p).continuousAt.comp hcurve.continuousAt
  have hDBcont : Continuous (fun p : ℝ × unitInterval => DB (curve p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hf := (hBAt p).continuousAt_fderiv (by norm_num)
    exact hf.comp hcurve.continuousAt
  have hP : ∀ t (s : unitInterval),
      HasDerivAt (fun r => P (t, r))
        (DP (t, radius (t, s))) (radius (t, s)) := by
    intro t s
    let p : ℝ × unitInterval := (t, s)
    have hAt := hPAt p
    have hline : HasDerivAt (fun r : ℝ => (t, r)) (0, 1) (radius p) := by
      simpa using (hasDerivAt_const (radius p) t).prodMk
        (hasDerivAt_id (radius p))
    have hcomp := (hAt.differentiableAt (by norm_num)).hasFDerivAt
      |>.comp_hasDerivAt (radius p) hline
    have hcomp' : HasDerivAt (fun r : ℝ => P (t, r))
        ((fderiv ℝ P (t, radius p)) (0, 1)) (radius p) := by
      simpa only [Function.comp_def] using hcomp
    simpa [DP, p] using hcomp'
  have hB : ∀ t (s : unitInterval),
      HasFDerivAt B (DB (curve (t, s))) (curve (t, s)) := by
    intro t s
    exact (hBAt (t, s)).differentiableAt (by norm_num) |>.hasFDerivAt
  have hbase := costaArticle_radialGraph_annulusDivergenceBoundaryFlux_direct
    (-1) 1 ρ R σ S P DP B DB
    (by intro t; norm_num [ρ])
    (by intro t; dsimp [ρ, σ]; exact costaSquareCapSectorExtendedRadius_lower δ t)
    (by intro t; dsimp [ρ, R]; exact hasDerivAt_const t (1 / 3 : ℝ))
    (by intro t; dsimp [σ, S]; exact costaSquareCapSectorExtendedRadius_hasDerivAt δ t)
    hRcont hScont hP hPcont hDPcont hB hBcont hDBcont
  simpa [ρ, R, σ, S, P, DP, B, DB, radius, curve] using hbase

/-- For every sufficiently small actual hole, each of the four sectorwise
balances applies to the actual weighted Costa source fields. The domain
collar chooses the smooth extension; the integral itself uses the exact cap
on the whole closed sector. -/
theorem costaPhysicalHole_squareCapSector_actualDivergence
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₀ →
        ∀ (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α),
          ∃ δ : ℝ, 0 < δ ∧
            (∀ (j : Fin 4) (t : ℝ) (s : unitInterval),
              omega +
                  (1 / 3 + s.1 *
                    (costaSquareCapSectorExtendedRadius δ t - 1 / 3)) •
                    costaPolarUnitDirection (costaSquareCapSectorAngle j t) ∈
                costaPhysicalHoleInteriorLift ε) ∧
            ∀ (j : Fin 4),
            costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δ j =
              costaPhysicalHoleSquareSectorOuterFlux hHM ε hε α u v δ j +
                costaPhysicalHoleSquareSectorCutFlux hHM ε hε α u v δ j := by
  obtain ⟨ε₀, hε₀, hExtension⟩ :=
    costaPhysicalHole_squareCapSector_extendedRadius_liftInterior hHM
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall α u v
  obtain ⟨δ, hδ, _hsector, _hlower, hDomain⟩ :=
    hExtension ε hε hεsmall
  refine ⟨δ, hδ, hDomain, ?_⟩
  intro j
  simpa [costaPhysicalHoleSquareSectorBulk,
    costaPhysicalHoleSquareSectorOuterFlux,
    costaPhysicalHoleSquareSectorCutFlux] using
      costaPhysicalHole_squareCapSector_directDivergence hHM ε hε α u v j δ
        (hDomain j)


end SteklovLean.Costa
