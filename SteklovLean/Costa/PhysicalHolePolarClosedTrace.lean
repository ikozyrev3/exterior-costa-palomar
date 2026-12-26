module

public import SteklovLean.Costa.PhysicalHolePolarSourceDerivative

@[expose] public section

/-! Continuous closed-carrier traces of the actual polar Green fields on the
closed local annulus from the genuine physical frontier to a fixed circle. -/
noncomputable section
set_option maxHeartbeats 5000000
namespace SteklovLean.Costa

open Set
open scoped ContDiff Topology NNReal

/-- The angle in the compact parameter square for a full polar period. -/
def costaPhysicalHolePolarTraceAngle (p : unitInterval × unitInterval) : ℝ :=
  (2 * Real.pi) * p.1.1

/-- The radial interpolation from the actual physical frontier to a fixed
local circle. The inner edge is included, so this chart retains the frontier
trace. -/
def costaPhysicalHolePolarTraceRadius (radius R : ℝ → ℝ) (p : unitInterval × unitInterval) : ℝ :=
  radius (costaPhysicalHolePolarTraceAngle p) + p.2.1 *
    (R (costaPhysicalHolePolarTraceAngle p) / 2 -
      radius (costaPhysicalHolePolarTraceAngle p))

/-- The closed-carrier radial component of the Green field. -/
def costaPhysicalHoleCarrierPolarRadialFlux
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) (θ : ℝ) : ℝ :=
  costaPhysicalHoleWeightedSourceValue hHM ε hε α v q *
    u.val.2.1 q (costaPolarUnitDirection θ)

/-- The closed-carrier angular component of the Green field. -/
def costaPhysicalHoleCarrierPolarAngularFlux
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) (θ : ℝ) : ℝ :=
  costaPhysicalHoleWeightedSourceValue hHM ε hε α v q *
    u.val.2.1 q ((Complex.I : ℂ) • costaPolarUnitDirection θ)

/-- The actual source flux fields extend continuously to the closed local
polar annulus when evaluated through their closed carrier values. On its
frontier edge the extension is the actual physical source trace; at every
positive radial parameter it agrees with the original open-lift flux. -/
theorem costaPhysicalHolePolarGreen_closedAnnulusFluxExtension
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧ R ≤ 1 / 4 ∧
      ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₀ →
        ∀ (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α),
          ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
            (∀ θ : ℝ, radius (θ + 2 * Real.pi) = radius θ) ∧
            (∀ θ : ℝ,
              radius θ ∈ Set.Ioo 0 costaEuclideanPositionSqRadialRadius ∧
              ‖costaEuclideanCover
                (omega + radius θ • costaPolarUnitDirection θ)‖ = ε) ∧
            (∀ θ : ℝ, radius θ < R / 2) ∧
            (∀ θ : ℝ, radius θ < 3 * ε / Real.pi) ∧
            (∀ θ r, r ∈ Set.Ioo 0 R → radius θ < r →
              omega + r • costaPolarUnitDirection θ ∈
                costaPhysicalHoleInteriorLift ε) ∧
            ∃ q : unitInterval × unitInterval → CostaPhysicalHoleCarrier ε,
              Continuous q ∧
              (∀ p, (q p).val = costaTorusProjection
                (omega + costaPhysicalHolePolarTraceRadius radius (fun _ => R) p •
                  costaPolarUnitDirection (costaPhysicalHolePolarTraceAngle p))) ∧
              (∀ p, 0 < p.2.1 →
                (q p).val ∈ interior (costaPhysicalHoleDomain ε)) ∧
              Continuous (fun p => costaPhysicalHoleCarrierPolarRadialFlux
                hHM ε hε α u v (q p) (costaPhysicalHolePolarTraceAngle p)) ∧
              Continuous (fun p => costaPhysicalHoleCarrierPolarAngularFlux
                hHM ε hε α u v (q p) (costaPhysicalHolePolarTraceAngle p)) ∧
              (∀ p, 0 < p.2.1 →
                costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
                    (costaPhysicalHolePolarTraceAngle p,
                      costaPhysicalHolePolarTraceRadius radius (fun _ => R) p) =
                  costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v
                    (q p) (costaPhysicalHolePolarTraceAngle p)) ∧
              (∀ p, 0 < p.2.1 →
                costaPhysicalHolePolarAngularFluxField hHM ε hε α u v
                    (costaPhysicalHolePolarTraceAngle p,
                      costaPhysicalHolePolarTraceRadius radius (fun _ => R) p) =
                  costaPhysicalHoleCarrierPolarAngularFlux hHM ε hε α u v
                    (q p) (costaPhysicalHolePolarTraceAngle p)) ∧
              (∀ t : unitInterval,
                (q (t, ⟨0, by norm_num⟩)).val ∈
                  frontier (costaPhysicalHoleDomain ε)) := by
  obtain ⟨R, εlocal, hR, hεlocal, hRpos, hRquarter, hlocal⟩ :=
    costaPhysicalHole_radialThreshold hHM
  obtain ⟨εray, _Rray, hεray, _hRray, hray⟩ :=
    costaPhysicalHoleBoundary_meets_every_saddle_ray hHM (1 / 2)
      (by norm_num) (by norm_num)
  obtain ⟨Rf, εfront, hRf, hεfront, hRfPos, _hRfQuarter, hfrontSmall, hglobal⟩ :=
    costaPhysicalHoleBoundary_exists_global_smooth_polar_radius hHM
  let ε₀ := min (min (min εlocal εray) εfront) (Real.pi * R / 6)
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min (lt_min (lt_min hεlocal hεray) hεfront) (by positivity)
  refine ⟨R, ε₀, hR, hε₀, hRquarter, ?_⟩
  intro ε hε hεsmall α u v
  have hεsmallTriple : ε < min (min εlocal εray) εfront :=
    lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεsmallPair : ε < min εlocal εray :=
    lt_of_lt_of_le hεsmallTriple (min_le_left _ _)
  have hεsmallLocal : ε < εlocal :=
    lt_of_lt_of_le hεsmallPair (min_le_left _ _)
  have hεsmallRay : ε < εray :=
    lt_of_lt_of_le hεsmallPair (min_le_right _ _)
  have hεsmallFront : ε < εfront :=
    lt_of_lt_of_le hεsmallTriple (min_le_right _ _)
  have hεsmallScale : ε < Real.pi * R / 6 :=
    lt_of_lt_of_le hεsmall (min_le_right _ _)
  have hεsmallBound : 2 * ε / Real.pi < R / 2 := by
    apply (div_lt_iff₀ Real.pi_pos).2
    nlinarith [hεsmallScale]
  have hεsmallLower : 0 < 3 * ε / Real.pi := by positivity
  have hεsmallOuter : 3 * ε / Real.pi < R / 2 := by
    apply (div_lt_iff₀ Real.pi_pos).2
    nlinarith [hεsmallScale]
  obtain ⟨radius, hradius, hradiusPeriod, hradiusSpec⟩ :=
    hglobal ε hε hεsmallFront
  let angle := costaPhysicalHolePolarTraceAngle
  let radial := costaPhysicalHolePolarTraceRadius radius (fun _ => R)
  let lift : unitInterval × unitInterval → ℂ := fun p =>
    omega + radial p • costaPolarUnitDirection (angle p)
  have hdir : ContDiff ℝ ∞ costaPolarUnitDirection := by
    rw [contDiff_iff_contDiffAt]
    exact fun θ => costaPolarUnitDirection_contDiffAt θ
  have hangle : Continuous angle := by
    dsimp [angle, costaPhysicalHolePolarTraceAngle]
    exact continuous_const.mul (continuous_subtype_val.comp continuous_fst)
  have hradiusCont : Continuous radius := hradius.continuous
  have hradialCont : Continuous radial := by
    dsimp [radial, costaPhysicalHolePolarTraceRadius]
    exact (hradiusCont.comp hangle).add
      ((continuous_subtype_val.comp continuous_snd).mul
        (show Continuous (fun p : unitInterval × unitInterval =>
          R / 2 - radius (angle p)) from
            continuous_const.sub (hradiusCont.comp hangle)))
  have hdirComp : Continuous (fun p : unitInterval × unitInterval =>
      costaPolarUnitDirection (angle p)) :=
    hdir.continuous.comp hangle
  have hlift : Continuous lift := by
    dsimp [lift]
    exact continuous_const.add (hradialCont.smul hdirComp)
  have hproj : Continuous (fun p : unitInterval × unitInterval =>
      costaTorusProjection (lift p)) :=
    isCoveringMap_costaTorusProjection.continuous.comp hlift
  have hprofileData (θ : ℝ) :
      (radius θ ∈ Set.Ioo 0 Rf ∧
        costaInvariantTorusSaddleScale
          (costaTorusProjection (omega + radius θ • costaPolarUnitDirection θ)) = ε ∧
        ‖costaEuclideanCover
          (omega + radius θ • costaPolarUnitDirection θ)‖ = ε ∧
        costaTorusProjection
          (omega + radius θ • costaPolarUnitDirection θ) ∈
            frontier (costaPhysicalHoleDomain ε)) ∧
        ∀ t : ℝ, t ∈ Set.Ioo 0 Rf →
          (costaTorusProjection
            (omega + t • costaPolarUnitDirection θ) ∈
              frontier (costaPhysicalHoleDomain ε) ↔ t = radius θ) :=
    hradiusSpec θ
  have hdomain (p : unitInterval × unitInterval) :
      costaTorusProjection (lift p) ∈ costaPhysicalHoleDomain ε := by
    let θ := angle p
    let y := costaPolarUnitDirection θ
    let r := radial p
    have hy : ‖y‖ = 1 := costaPolarUnitDirection_norm θ
    obtain ⟨tε, htε, _hrootScale, hrootNorm, hthreshold, hscale⟩ :=
      hlocal ε hε hεsmallLocal y hy
    obtain ⟨tfront, htfrontPos, _hfrontLower, hfrontUpper, qfront,
      hqfront, hqfrontEq⟩ := hray ε hε hεsmallRay y hy
    have hfrontUpper' : Real.pi * tfront / ε ≤ 2 := by
      norm_num at hfrontUpper
      exact hfrontUpper
    have htfrontBound : tfront ≤ 2 * ε / Real.pi := by
      apply (le_div_iff₀ Real.pi_pos).2
      calc
        tfront * Real.pi = Real.pi * tfront := by ring
        _ ≤ 2 * ε := (div_le_iff₀ hε).mp hfrontUpper'
    have htfrontR : tfront < R := by
      calc
        tfront ≤ 2 * ε / Real.pi := htfrontBound
        _ < R := by
          apply (div_lt_iff₀ Real.pi_pos).2
          nlinarith [hεsmallScale]
    have hqfront' : costaTorusProjection (omega + tfront • y) ∈
        frontier (costaPhysicalHoleDomain ε) := by
      rw [← hqfrontEq]
      exact hqfront
    have hfrontDomain : costaTorusProjection (omega + tfront • y) ∈
        costaPhysicalHoleDomain ε := by
      have hclosed := costaPhysicalHoleDomain_isClosed ε
      have hclosure := frontier_subset_closure hqfront'
      rw [hclosed.closure_eq] at hclosure
      exact hclosure
    have htεlefront : tε ≤ tfront :=
      (hthreshold tfront ⟨htfrontPos, htfrontR⟩).mp hfrontDomain
    have htfrontLtBound : tfront < 3 * ε / Real.pi := by
      apply (lt_div_iff₀ Real.pi_pos).2
      calc
        tfront * Real.pi = Real.pi * tfront := by ring
        _ ≤ 2 * ε := (div_le_iff₀ hε).mp hfrontUpper'
        _ < 3 * ε := by nlinarith
    have htεLtBound : tε < 3 * ε / Real.pi :=
      htεlefront.trans_lt htfrontLtBound
    have hprofile := hprofileData θ
    have hrootEq : radius θ = tε := by
      rcases lt_trichotomy (radius θ) tε with hlt | heq | hgt
      · have hradPos : radius θ ∈ Set.Ioo 0
            costaEuclideanPositionSqRadialRadius :=
          ⟨hprofile.1.1.1, lt_of_lt_of_le hprofile.1.1.2 hRfPos⟩
        have htPos : tε ∈ Set.Ioo 0 costaEuclideanPositionSqRadialRadius :=
          ⟨htε.1, lt_of_lt_of_le htε.2 hRpos⟩
        have hmono := costaEuclideanPosition_radial_strictMonoOn y hy
          hradPos htPos hlt
        change ‖costaEuclideanCover
              (omega + radius θ • costaPolarUnitDirection θ)‖ <
            ‖costaEuclideanCover (omega + tε • y)‖ at hmono
        rw [hprofile.1.2.2.1, hrootNorm] at hmono
        exact False.elim (lt_irrefl ε hmono)
      · exact heq
      · have htPos : tε ∈ Set.Ioo 0 costaEuclideanPositionSqRadialRadius :=
          ⟨htε.1, lt_of_lt_of_le htε.2 hRpos⟩
        have hradPos : radius θ ∈ Set.Ioo 0
            costaEuclideanPositionSqRadialRadius :=
          ⟨hprofile.1.1.1, lt_of_lt_of_le hprofile.1.1.2 hRfPos⟩
        have hmono := costaEuclideanPosition_radial_strictMonoOn y hy
          htPos hradPos hgt
        change ‖costaEuclideanCover (omega + tε • y)‖ <
            ‖costaEuclideanCover
              (omega + radius θ • costaPolarUnitDirection θ)‖ at hmono
        rw [hrootNorm, hprofile.1.2.2.1] at hmono
        exact False.elim (lt_irrefl ε hmono)
    have hrootBound : radius θ < 3 * ε / Real.pi := by
      simpa [hrootEq] using htεLtBound
    have houterProfile : radius θ < R / 2 :=
      hrootBound.trans hεsmallOuter
    have hs0 : 0 ≤ (p.2 : ℝ) := p.2.2.1
    have hs1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
    have hgap : 0 < R / 2 - radius θ := by linarith
    have hradialLower : radius θ ≤ r := by
      dsimp [θ, r, radial, costaPhysicalHolePolarTraceRadius]
      have hgap' : 0 < R / 2 - radius (angle p) := by simpa [angle] using hgap
      nlinarith [mul_nonneg hs0 (le_of_lt hgap')]
    have hradialUpper : r ≤ R / 2 := by
      dsimp [θ, r, radial, costaPhysicalHolePolarTraceRadius]
      have hgap' : 0 < R / 2 - radius (angle p) := by simpa [angle] using hgap
      nlinarith [mul_nonneg (sub_nonneg.mpr hs1)
        (le_of_lt hgap')]
    have hrpos : 0 < r := lt_of_lt_of_le hprofile.1.1.1 hradialLower
    have hrltR : r < R := by linarith [hradialUpper, hR]
    have hrmem : r ∈ Set.Ioo 0 R := ⟨hrpos, hrltR⟩
    have hrootLe : tε ≤ r := by rw [← hrootEq]; exact hradialLower
    have hdomainOnRay := (hthreshold r hrmem).mpr hrootLe
    simpa [θ, y, r, lift, angle, radial, costaPhysicalHolePolarTraceAngle,
      costaPhysicalHolePolarTraceRadius] using hdomainOnRay
  let q : unitInterval × unitInterval → CostaPhysicalHoleCarrier ε :=
    fun p => ⟨costaTorusProjection (lift p), hdomain p⟩
  have hq : Continuous q := hproj.subtype_mk _
  have hqval (p : unitInterval × unitInterval) :
      (q p).val = costaTorusProjection
        (omega + costaPhysicalHolePolarTraceRadius radius (fun _ => R) p •
          costaPolarUnitDirection (costaPhysicalHolePolarTraceAngle p)) := rfl
  have hdirContDiff : ContDiff ℝ ∞ costaPolarUnitDirection := hdir
  have hdirCont : Continuous (fun p : unitInterval × unitInterval =>
      costaPolarUnitDirection (angle p)) := hdirContDiff.continuous.comp hangle
  have hvalueCont : Continuous (fun p : unitInterval × unitInterval =>
      costaPhysicalHoleWeightedSourceValue hHM ε hε α v (q p)) :=
    (costaPhysicalHoleWeightedSourceValue hHM ε hε α v).continuous.comp hq
  have hgradientCont : Continuous (fun p : unitInterval × unitInterval =>
      u.val.2.1 (q p)) := u.val.2.1.continuous.comp hq
  have hradialPairingCont : Continuous (fun p : unitInterval × unitInterval =>
      u.val.2.1 (q p) (costaPolarUnitDirection (angle p))) :=
    hgradientCont.clm_apply hdirCont
  have htangentCont : Continuous (fun p : unitInterval × unitInterval =>
      (Complex.I : ℂ) • costaPolarUnitDirection (angle p)) := by
    change Continuous (fun p : unitInterval × unitInterval =>
      Complex.I * costaPolarUnitDirection (angle p))
    exact continuous_const.mul hdirCont
  have hangularPairingCont : Continuous (fun p : unitInterval × unitInterval =>
      u.val.2.1 (q p) ((Complex.I : ℂ) • costaPolarUnitDirection (angle p))) :=
    hgradientCont.clm_apply htangentCont
  have hPcont : Continuous (fun p : unitInterval × unitInterval =>
      costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v (q p) (angle p)) := by
    exact hvalueCont.mul hradialPairingCont
  have hBcont : Continuous (fun p : unitInterval × unitInterval =>
      costaPhysicalHoleCarrierPolarAngularFlux hHM ε hε α u v (q p) (angle p)) := by
    exact hvalueCont.mul hangularPairingCont
  have hInterior (p : unitInterval × unitInterval) (hs : 0 < p.2.1) :
      lift p ∈ costaPhysicalHoleInteriorLift ε := by
    let θ := angle p
    let y := costaPolarUnitDirection θ
    let r := radial p
    obtain ⟨tε, htε, _hrootScale, hrootNorm, hthreshold, hscale⟩ :=
      hlocal ε hε hεsmallLocal y (costaPolarUnitDirection_norm θ)
    have hprofile := hprofileData θ
    have hrootEq : radius θ = tε := by
      rcases lt_trichotomy (radius θ) tε with hlt | heq | hgt
      · have hradPos : radius θ ∈ Set.Ioo 0
            costaEuclideanPositionSqRadialRadius :=
          ⟨hprofile.1.1.1, lt_of_lt_of_le hprofile.1.1.2 hRfPos⟩
        have htPos : tε ∈ Set.Ioo 0 costaEuclideanPositionSqRadialRadius :=
          ⟨htε.1, lt_of_lt_of_le htε.2 hRpos⟩
        have hmono := costaEuclideanPosition_radial_strictMonoOn y
          (costaPolarUnitDirection_norm θ) hradPos htPos hlt
        change ‖costaEuclideanCover
              (omega + radius θ • costaPolarUnitDirection θ)‖ <
            ‖costaEuclideanCover (omega + tε • y)‖ at hmono
        rw [hprofile.1.2.2.1, hrootNorm] at hmono
        exact False.elim (lt_irrefl ε hmono)
      · exact heq
      · have htPos : tε ∈ Set.Ioo 0 costaEuclideanPositionSqRadialRadius :=
          ⟨htε.1, lt_of_lt_of_le htε.2 hRpos⟩
        have hradPos : radius θ ∈ Set.Ioo 0
            costaEuclideanPositionSqRadialRadius :=
          ⟨hprofile.1.1.1, lt_of_lt_of_le hprofile.1.1.2 hRfPos⟩
        have hmono := costaEuclideanPosition_radial_strictMonoOn y
          (costaPolarUnitDirection_norm θ) htPos hradPos hgt
        change ‖costaEuclideanCover (omega + tε • y)‖ <
            ‖costaEuclideanCover
              (omega + radius θ • costaPolarUnitDirection θ)‖ at hmono
        rw [hrootNorm, hprofile.1.2.2.1] at hmono
        exact False.elim (lt_irrefl ε hmono)
    obtain ⟨tfront, htfrontPos, _hfrontLower, hfrontUpper, qfront,
      hqfront, hqfrontEq⟩ := hray ε hε hεsmallRay y
        (costaPolarUnitDirection_norm θ)
    have hfrontUpper' : Real.pi * tfront / ε ≤ 2 := by
      norm_num at hfrontUpper
      exact hfrontUpper
    have htfrontBound : tfront ≤ 2 * ε / Real.pi := by
      apply (le_div_iff₀ Real.pi_pos).2
      calc
        tfront * Real.pi = Real.pi * tfront := by ring
        _ ≤ 2 * ε := (div_le_iff₀ hε).mp hfrontUpper'
    have htfrontR : tfront < R := by
      calc
        tfront ≤ 2 * ε / Real.pi := htfrontBound
        _ < R := by
          apply (div_lt_iff₀ Real.pi_pos).2
          nlinarith [hεsmallScale]
    have hqfront' : costaTorusProjection (omega + tfront • y) ∈
        frontier (costaPhysicalHoleDomain ε) := by
      rw [← hqfrontEq]
      exact hqfront
    have hfrontDomain : costaTorusProjection (omega + tfront • y) ∈
        costaPhysicalHoleDomain ε := by
      have hclosed := costaPhysicalHoleDomain_isClosed ε
      have hclosure := frontier_subset_closure hqfront'
      rw [hclosed.closure_eq] at hclosure
      exact hclosure
    have htεlefront : tε ≤ tfront :=
      (hthreshold tfront ⟨htfrontPos, htfrontR⟩).mp hfrontDomain
    have htfrontLtBound : tfront < 3 * ε / Real.pi := by
      apply (lt_div_iff₀ Real.pi_pos).2
      calc
        tfront * Real.pi = Real.pi * tfront := by ring
        _ ≤ 2 * ε := (div_le_iff₀ hε).mp hfrontUpper'
        _ < 3 * ε := by nlinarith
    have hrootBound : radius θ < 3 * ε / Real.pi := by
      calc
        radius θ = tε := hrootEq
        _ ≤ tfront := htεlefront
        _ < 3 * ε / Real.pi := htfrontLtBound
    have houterProfile : radius θ < R / 2 :=
      hrootBound.trans hεsmallOuter
    have hs0 : 0 ≤ (p.2 : ℝ) := p.2.2.1
    have hs1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
    have hgap : 0 < R / 2 - radius θ := by linarith [houterProfile]
    have hradialLower : radius θ ≤ r := by
      dsimp [θ, r, radial, costaPhysicalHolePolarTraceRadius]
      have hgap' : 0 < R / 2 - radius (angle p) := by simpa [angle] using hgap
      nlinarith [mul_nonneg hs0 (le_of_lt hgap')]
    have hradialUpper : r ≤ R / 2 := by
      dsimp [θ, r, radial, costaPhysicalHolePolarTraceRadius]
      have hgap' : 0 < R / 2 - radius (angle p) := by simpa [angle] using hgap
      nlinarith [mul_nonneg (sub_nonneg.mpr hs1)
        (le_of_lt hgap')]
    have hrootlt : radius θ < r := by
      have hs' : 0 < (p.2 : ℝ) := hs
      dsimp [θ, r, radial, costaPhysicalHolePolarTraceRadius]
      have hgap' : 0 < R / 2 - radius (angle p) := by simpa [angle] using hgap
      nlinarith [mul_pos hs' hgap']
    have hrpos : 0 < r := lt_of_lt_of_le hprofile.1.1.1 hradialLower
    have hrltR : r < R := lt_of_le_of_lt hradialUpper (by linarith [hR])
    have hrmem : r ∈ Set.Ioo 0 R := ⟨hrpos, hrltR⟩
    have hmono := costaEuclideanPosition_radial_strictMonoOn y
      (costaPolarUnitDirection_norm θ)
      ⟨htε.1, lt_of_lt_of_le htε.2 hRpos⟩
      ⟨hrpos, lt_of_lt_of_le hrltR hRpos⟩ (by rw [← hrootEq]; exact hrootlt)
    change ‖costaEuclideanCover (omega + tε • y)‖ <
      ‖costaEuclideanCover (omega + r • y)‖ at hmono
    rw [hrootNorm] at hmono
    have hscaleR := hscale r hrmem
    have hscaleStrict : ε < costaInvariantTorusSaddleScale
        (costaTorusProjection (omega + r • y)) := by
      rw [hscaleR]
      exact hmono
    have hUopen : IsOpen {q : CostaParameterTorus |
        ε < costaInvariantTorusSaddleScale q} :=
      isOpen_lt continuous_const costaInvariantTorusSaddleScale_continuous
    have hUsub : {q : CostaParameterTorus |
        ε < costaInvariantTorusSaddleScale q} ⊆ costaPhysicalHoleDomain ε := by
      intro q hq
      change ε < costaInvariantTorusSaddleScale q at hq
      exact (le_of_lt hq)
    have hUinterior : {q : CostaParameterTorus |
        ε < costaInvariantTorusSaddleScale q} ⊆
          interior (costaPhysicalHoleDomain ε) :=
      hUopen.subset_interior_iff.mpr hUsub
    change costaTorusProjection (lift p) ∈ interior (costaPhysicalHoleDomain ε)
    have hprojection : costaTorusProjection (omega + r • y) ∈
        interior (costaPhysicalHoleDomain ε) := hUinterior hscaleStrict
    simpa [r, y, θ, lift] using hprojection
  have hPagree (p : unitInterval × unitInterval) (hs : 0 < p.2.1) :
      costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
          (angle p, radial p) =
        costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v (q p) (angle p) := by
    let qInterior : costaPhysicalHoleInteriorLift ε := ⟨lift p, hInterior p hs⟩
    have hfields := costaPhysicalHolePolarGreenFluxFields_eq_carrier
      hHM ε hε α u v qInterior (radial p) (angle p) rfl
    have hcarrier : q p = costaPhysicalHoleInteriorReading ε qInterior := by
      apply Subtype.ext
      rfl
    calc
      costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (angle p, radial p) =
          costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v
            (costaPhysicalHoleInteriorReading ε qInterior) (angle p) := hfields.1
      _ = costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v (q p) (angle p) := by
        rw [hcarrier]
  have hBagree (p : unitInterval × unitInterval) (hs : 0 < p.2.1) :
      costaPhysicalHolePolarAngularFluxField hHM ε hε α u v
          (angle p, radial p) =
        costaPhysicalHoleCarrierPolarAngularFlux hHM ε hε α u v (q p) (angle p) := by
    let qInterior : costaPhysicalHoleInteriorLift ε := ⟨lift p, hInterior p hs⟩
    have hfields := costaPhysicalHolePolarGreenFluxFields_eq_carrier
      hHM ε hε α u v qInterior (radial p) (angle p) rfl
    have hcarrier : q p = costaPhysicalHoleInteriorReading ε qInterior := by
      apply Subtype.ext
      rfl
    calc
      costaPhysicalHolePolarAngularFluxField hHM ε hε α u v (angle p, radial p) =
          costaPhysicalHoleCarrierPolarAngularFlux hHM ε hε α u v
            (costaPhysicalHoleInteriorReading ε qInterior) (angle p) := hfields.2
      _ = costaPhysicalHoleCarrierPolarAngularFlux hHM ε hε α u v (q p) (angle p) := by
        rw [hcarrier]
  have hfrontier (t : unitInterval) :
      (q (t, ⟨0, by norm_num⟩)).val ∈ frontier (costaPhysicalHoleDomain ε) := by
    have hspec := hprofileData (angle (t, ⟨0, by norm_num⟩))
    have hfront := hspec.1.2.2.2
    simpa [hqval, lift, angle, radial, costaPhysicalHolePolarTraceAngle,
      costaPhysicalHolePolarTraceRadius] using hfront
  have hqInterior (p : unitInterval × unitInterval) (hs : 0 < p.2.1) :
      (q p).val ∈ interior (costaPhysicalHoleDomain ε) := by
    change costaTorusProjection (lift p) ∈ interior (costaPhysicalHoleDomain ε)
    exact hInterior p hs
  have hprofileActual (θ : ℝ) :
      radius θ ∈ Set.Ioo 0 costaEuclideanPositionSqRadialRadius ∧
        ‖costaEuclideanCover
          (omega + radius θ • costaPolarUnitDirection θ)‖ = ε := by
    have hspec := hprofileData θ
    exact ⟨⟨hspec.1.1.1, lt_of_lt_of_le hspec.1.1.2 hRfPos⟩,
      hspec.1.2.2.1⟩
  have hprofileRoot (θ : ℝ) :
      ∃ tε, tε = radius θ ∧ tε ∈ Set.Ioo 0 R ∧
        ‖costaEuclideanCover
          (omega + tε • costaPolarUnitDirection θ)‖ = ε ∧
        (∀ r, r ∈ Set.Ioo 0 R →
          costaInvariantTorusSaddleScale
            (costaTorusProjection
              (omega + r • costaPolarUnitDirection θ)) =
            ‖costaEuclideanCover
              (omega + r • costaPolarUnitDirection θ)‖) ∧
        (∀ r, r ∈ Set.Ioo 0 R →
          (costaTorusProjection
            (omega + r • costaPolarUnitDirection θ) ∈
              costaPhysicalHoleDomain ε ↔ tε ≤ r)) := by
    let y := costaPolarUnitDirection θ
    obtain ⟨tε, htε, _hrootScale, hrootNorm, hthreshold, hscale⟩ :=
      hlocal ε hε hεsmallLocal y (costaPolarUnitDirection_norm θ)
    have hprofile := hprofileData θ
    have hrootEq : radius θ = tε := by
      rcases lt_trichotomy (radius θ) tε with hlt | heq | hgt
      · have hradPos : radius θ ∈ Set.Ioo 0
            costaEuclideanPositionSqRadialRadius :=
          ⟨hprofile.1.1.1, lt_of_lt_of_le hprofile.1.1.2 hRfPos⟩
        have htPos : tε ∈ Set.Ioo 0 costaEuclideanPositionSqRadialRadius :=
          ⟨htε.1, lt_of_lt_of_le htε.2 hRpos⟩
        have hmono := costaEuclideanPosition_radial_strictMonoOn y
          (costaPolarUnitDirection_norm θ) hradPos htPos hlt
        change ‖costaEuclideanCover
              (omega + radius θ • costaPolarUnitDirection θ)‖ <
            ‖costaEuclideanCover (omega + tε • y)‖ at hmono
        rw [hprofile.1.2.2.1, hrootNorm] at hmono
        exact False.elim (lt_irrefl ε hmono)
      · exact heq
      · have htPos : tε ∈ Set.Ioo 0 costaEuclideanPositionSqRadialRadius :=
          ⟨htε.1, lt_of_lt_of_le htε.2 hRpos⟩
        have hradPos : radius θ ∈ Set.Ioo 0
            costaEuclideanPositionSqRadialRadius :=
          ⟨hprofile.1.1.1, lt_of_lt_of_le hprofile.1.1.2 hRfPos⟩
        have hmono := costaEuclideanPosition_radial_strictMonoOn y
          (costaPolarUnitDirection_norm θ) htPos hradPos hgt
        change ‖costaEuclideanCover (omega + tε • y)‖ <
            ‖costaEuclideanCover
              (omega + radius θ • costaPolarUnitDirection θ)‖ at hmono
        rw [hrootNorm, hprofile.1.2.2.1] at hmono
        exact False.elim (lt_irrefl ε hmono)
    refine ⟨tε, hrootEq.symm, htε, hrootNorm, ?_, ?_⟩
    · intro r hr
      exact hscale r hr
    · intro r hr
      exact hthreshold r hr
  have hprofileBounds (θ : ℝ) : radius θ < R / 2 ∧
      radius θ < 3 * ε / Real.pi := by
    obtain ⟨tε, hrootEq, htε, _hrootNorm, _hscale, hthreshold⟩ :=
      hprofileRoot θ
    let y := costaPolarUnitDirection θ
    obtain ⟨tfront, htfrontPos, _hfrontLower, hfrontUpper, qfront,
      hqfront, hqfrontEq⟩ := hray ε hε hεsmallRay y
        (costaPolarUnitDirection_norm θ)
    have hfrontUpper' : Real.pi * tfront / ε ≤ 2 := by
      norm_num at hfrontUpper
      exact hfrontUpper
    have htfrontBound : tfront ≤ 2 * ε / Real.pi := by
      apply (le_div_iff₀ Real.pi_pos).2
      calc
        tfront * Real.pi = Real.pi * tfront := by ring
        _ ≤ 2 * ε := (div_le_iff₀ hε).mp hfrontUpper'
    have htfrontR : tfront < R := by
      calc
        tfront ≤ 2 * ε / Real.pi := htfrontBound
        _ < R := by
          apply (div_lt_iff₀ Real.pi_pos).2
          nlinarith [hεsmallScale]
    have hqfront' : costaTorusProjection (omega + tfront • y) ∈
        frontier (costaPhysicalHoleDomain ε) := by
      rw [← hqfrontEq]
      exact hqfront
    have hfrontDomain : costaTorusProjection (omega + tfront • y) ∈
        costaPhysicalHoleDomain ε := by
      have hclosed := costaPhysicalHoleDomain_isClosed ε
      have hclosure := frontier_subset_closure hqfront'
      rw [hclosed.closure_eq] at hclosure
      exact hclosure
    have htεlefront : tε ≤ tfront :=
      (hthreshold tfront ⟨htfrontPos, htfrontR⟩).mp hfrontDomain
    have htfrontLtBound : tfront < 3 * ε / Real.pi := by
      apply (lt_div_iff₀ Real.pi_pos).2
      calc
        tfront * Real.pi = Real.pi * tfront := by ring
        _ ≤ 2 * ε := (div_le_iff₀ hε).mp hfrontUpper'
        _ < 3 * ε := by nlinarith
    have hprofileBound : radius θ < 3 * ε / Real.pi := by
      calc
        radius θ = tε := hrootEq.symm
        _ ≤ tfront := htεlefront
        _ < 3 * ε / Real.pi := htfrontLtBound
    exact ⟨hprofileBound.trans hεsmallOuter, hprofileBound⟩
  have hprofileOuter (θ : ℝ) : radius θ < R / 2 :=
    (hprofileBounds θ).1
  have hprofileScaleBound (θ : ℝ) : radius θ < 3 * ε / Real.pi :=
    (hprofileBounds θ).2
  have hprofileInterior (θ r : ℝ) (hr : r ∈ Set.Ioo 0 R)
      (hprofileLt : radius θ < r) :
      omega + r • costaPolarUnitDirection θ ∈ costaPhysicalHoleInteriorLift ε := by
    obtain ⟨tε, hrootEq, htε, hrootNorm, hscale, _hthreshold⟩ :=
      hprofileRoot θ
    have hrootLt : tε < r := by
      rw [← hrootEq] at hprofileLt
      exact hprofileLt
    have htεPosition : tε ∈ Set.Ioo 0 costaEuclideanPositionSqRadialRadius :=
      ⟨htε.1, lt_of_lt_of_le htε.2 hRpos⟩
    have hrPosition : r ∈ Set.Ioo 0 costaEuclideanPositionSqRadialRadius :=
      ⟨hr.1, lt_of_lt_of_le hr.2 hRpos⟩
    have hmono := costaEuclideanPosition_radial_strictMonoOn
      (costaPolarUnitDirection θ) (costaPolarUnitDirection_norm θ)
      htεPosition hrPosition hrootLt
    change ‖costaEuclideanCover
        (omega + tε • costaPolarUnitDirection θ)‖ <
      ‖costaEuclideanCover (omega + r • costaPolarUnitDirection θ)‖ at hmono
    rw [hrootNorm] at hmono
    have hscaleR := hscale r hr
    have hscaleStrict : ε < costaInvariantTorusSaddleScale
        (costaTorusProjection
          (omega + r • costaPolarUnitDirection θ)) := by
      rw [hscaleR]
      exact hmono
    have hUopen : IsOpen {q : CostaParameterTorus |
        ε < costaInvariantTorusSaddleScale q} :=
      isOpen_lt continuous_const costaInvariantTorusSaddleScale_continuous
    have hUsub : {q : CostaParameterTorus |
        ε < costaInvariantTorusSaddleScale q} ⊆ costaPhysicalHoleDomain ε := by
      intro q hq
      change ε < costaInvariantTorusSaddleScale q at hq
      exact hq.le
    have hUinterior : {q : CostaParameterTorus |
        ε < costaInvariantTorusSaddleScale q} ⊆
          interior (costaPhysicalHoleDomain ε) :=
      hUopen.subset_interior_iff.mpr hUsub
    change costaTorusProjection
      (omega + r • costaPolarUnitDirection θ) ∈
        interior (costaPhysicalHoleDomain ε)
    exact hUinterior hscaleStrict
  refine ⟨radius, hradius, hradiusPeriod, hprofileActual, hprofileOuter,
    hprofileScaleBound, hprofileInterior, q, hq, hqval, hqInterior, ?_, ?_, hPagree, hBagree,
    hfrontier⟩
  · simpa [costaPhysicalHoleCarrierPolarRadialFlux] using hPcont
  · simpa [costaPhysicalHoleCarrierPolarAngularFlux] using hBcont

end SteklovLean.Costa
