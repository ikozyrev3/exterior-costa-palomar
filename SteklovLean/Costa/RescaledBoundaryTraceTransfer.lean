module

public import SteklovLean.Costa.RescaledBoundaryRayCoverage
public import SteklovLean.Costa.RescaledBoundaryTrace
public import SteklovLean.Costa.WeightedNormalDerivative

@[expose] public section

/-! One-sided radial derivatives of the rescaled source value on the true
moving boundary, using an actual interior ray segment. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace SteklovLean.Costa

open Set
open scoped Topology NNReal

/-- Along an actual ray entering the moving-hole interior, the right radial
derivative of the closed, rescaled weighted source value at its true boundary
crossing is exactly the rescaled boundary gradient paired with the ray. The
source remains on its actual closed physical carrier. -/
lemma costaPhysicalHoleRescaledBoundaryValue_radial_hasDerivWithinAt
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (a : ℝ) (y : ℂ) (t : ℝ) (htouter : t < a * ε / Real.pi)
    (q : CostaParameterTorus)
    (hqfront : q ∈ frontier (costaPhysicalHoleDomain ε))
    (hqeq : q = costaTorusProjection (omega + t • y))
    (hsegment : ∀ s : ℝ, t < s → s ≤ a * ε / Real.pi →
      omega + s • y ∈ costaPhysicalHoleInteriorLift ε) :
    ε⁻¹ * openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
      (omega + t • y) =
        costaPhysicalHoleRescaledBoundaryValue hHM ε hε α u ⟨q, hqfront⟩ ∧
    HasDerivWithinAt
      (fun r : ℝ => ε⁻¹ * openLiftReading (costaPhysicalHoleClosedLift ε)
        (costaPhysicalHoleClosedReading ε)
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
        (omega + t • y + r • ((ε / Real.pi) • y)))
      (costaPhysicalHoleRescaledBoundaryGradient hHM ε hε α u
        ⟨q, hqfront⟩ y) (Ici 0) 0 := by
  let z : ℂ := omega + t • y
  let T := costaPhysicalHoleClosedLift ε
  let πc := costaPhysicalHoleClosedReading ε
  let W := localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1
  let D := u.val.2.1
  let c : ℝ := ε / Real.pi
  let δ : ℝ := (a * ε / Real.pi - t) / c
  have hc : 0 < c := div_pos hε Real.pi_pos
  have hδ : 0 < δ := div_pos (sub_pos.mpr htouter) hc
  have hzt : z ∈ T := by
    change costaTorusProjection z ∈ costaPhysicalHoleDomain ε
    rw [← hqeq]
    exact (costaPhysicalHoleDomain_isClosed ε).frontier_subset hqfront
  have hπc : Continuous πc := costaPhysicalHoleClosedReading_continuous ε
  have henter (r : ℝ) (hr : r ∈ Ioo 0 δ) :
      z + r • (c • y) ∈ costaPhysicalHoleInteriorLift ε := by
    have hscaled : c * r < a * ε / Real.pi - t := by
      have h := (lt_div_iff₀ hc).mp hr.2
      nlinarith [h]
    have hrs : t < t + c * r := by
      nlinarith [mul_pos hc hr.1]
    have hrsle : t + c * r ≤ a * ε / Real.pi := by linarith
    have hinside := hsegment (t + c * r) hrs hrsle
    have hcurve : z + r • (c • y) = omega + (t + c * r) • y := by
      dsimp [z]
      calc
        omega + t • y + r • (c • y) = omega + (t • y + (r * c) • y) := by
          rw [smul_smul, add_assoc]
        _ = omega + (t + r * c) • y := by rw [← add_smul]
        _ = omega + (t + c * r) • y := by congr 2; ring
    rw [hcurve]
    exact hinside
  have hbase := hasDerivWithinAt_Ici_open_lift_ray
    (costaPhysicalHoleInteriorLift ε) T
    (costaPhysicalHoleInteriorLift_isOpen ε)
    (costaPhysicalHoleInteriorLift_subset_closed ε)
    πc hπc W D u.property.1 z hzt (c • y) δ hδ henter
  have hcarrier : πc ⟨z, hzt⟩ = costaPhysicalBoundaryToHole ε ⟨q, hqfront⟩ := by
    apply Subtype.ext
    change costaTorusProjection z = q
    exact hqeq.symm
  have hrootfront : (πc ⟨z, hzt⟩).val ∈ frontier (costaPhysicalHoleDomain ε) := by
    rw [hcarrier]
    exact hqfront
  have hw : costaPhysicalHoleWeight hHM ε (πc ⟨z, hzt⟩) = ε :=
    costaPhysicalHoleWeight_on_frontier hHM ε hεscale (πc ⟨z, hzt⟩) hrootfront
  have hvalue : ε⁻¹ * openLiftReading T πc W z =
      costaPhysicalHoleRescaledBoundaryValue hHM ε hε α u ⟨q, hqfront⟩ := by
    rw [openLiftReading_mem T πc W ⟨z, hzt⟩]
    change ε⁻¹ * (costaPhysicalHoleWeight hHM ε (πc ⟨z, hzt⟩) *
      u.val.1 (πc ⟨z, hzt⟩)) = _
    rw [hw, hcarrier,
      costaPhysicalHoleRescaledBoundaryValue_apply hHM ε hε hεscale α u ⟨q, hqfront⟩]
    field_simp [ne_of_gt hε]
  have hderivEq : ε⁻¹ * D (πc ⟨z, hzt⟩) (c • y) =
      costaPhysicalHoleRescaledBoundaryGradient hHM ε hε α u
        ⟨q, hqfront⟩ y := by
    rw [map_smul, hcarrier]
    change ε⁻¹ * ((ε / Real.pi) *
        u.val.2.1 (costaPhysicalBoundaryToHole ε ⟨q, hqfront⟩) y) =
      (1 / Real.pi) *
        u.val.2.1 (costaPhysicalBoundaryToHole ε ⟨q, hqfront⟩) y
    field_simp [Real.pi_ne_zero, ne_of_gt hε]
  have hscaled := hbase.const_mul (ε⁻¹)
  have hscaled' : HasDerivWithinAt
      (fun r : ℝ => ε⁻¹ * openLiftReading T πc W (z + r • (c • y)))
      (ε⁻¹ * D (πc ⟨z, hzt⟩) (c • y)) (Ici 0) 0 := by
    simpa [T, πc, W, D, mul_comm] using hscaled
  rw [hderivEq] at hscaled'
  exact ⟨by simpa [T, πc, W, z] using hvalue, by simpa [z, c] using hscaled'⟩


/-- Along the actual moving-interior segment, the normalized physical-boundary
value differs from the rescaled source value at any fixed outer ray radius by
at most the segment length divided by ε times the source X norm. This is the
quantitative value-transfer estimate; it retains the true frontier crossing
and the actual closed physical carrier. -/
theorem costaPhysicalHoleRescaledBoundaryValue_radial_close_to_outer_readout
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (a : ℝ) (y : ℂ) (hy : ‖y‖ = 1) (t : ℝ)
    (htouter : t < a * ε / Real.pi) (q : CostaParameterTorus)
    (hqfront : q ∈ frontier (costaPhysicalHoleDomain ε))
    (hqeq : q = costaTorusProjection (omega + t • y))
    (hsegment : ∀ s : ℝ, t < s → s ≤ a * ε / Real.pi →
      omega + s • y ∈ costaPhysicalHoleInteriorLift ε) :
    ‖costaPhysicalHoleRescaledBoundaryValue hHM ε hε α u ⟨q, hqfront⟩ -
        costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u (a • y)‖ ≤
      ((a * ε / Real.pi - t) / ε) * ‖u‖ := by
  classical
  let L : ℝ := a * ε / Real.pi - t
  let z : ℂ := omega + t • y
  let T := costaPhysicalHoleClosedLift ε
  let πc := costaPhysicalHoleClosedReading ε
  let πi := costaPhysicalHoleInteriorReading ε
  let W := localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1
  let D := u.val.2.1
  let S : Set ℝ := Ioo 0 L
  let ψ : ℝ → ℂ := fun r => z + r • y
  let target₁ : ℂ := omega + (a * ε / Real.pi) • y
  let target₂ : ℂ := omega + (ε / Real.pi) • (a • y)
  have hL : 0 < L := by dsimp [L]; exact sub_pos.mpr htouter
  have hclosure : closure S = Icc 0 L := by
    dsimp [S]
    rw [closure_Ioo hL.ne]
  have hzt : z ∈ T := by
    change costaTorusProjection z ∈ costaPhysicalHoleDomain ε
    rw [show z = omega + t • y from rfl, ← hqeq]
    exact (costaPhysicalHoleDomain_isClosed ε).frontier_subset hqfront
  have hcurve_eq (r : ℝ) : ψ r = omega + (t + r) • y := by
    calc
      ψ r = omega + (t • y + r • y) := by simp [ψ, z, add_assoc]
      _ = omega + (t + r) • y := by rw [← add_smul]
  have hψT : MapsTo ψ (closure S) T := by
    intro r hr
    rw [hclosure] at hr
    by_cases hr0 : r = 0
    · subst r
      simpa [ψ, z] using hzt
    · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      have hphysical : t + r ≤ a * ε / Real.pi := by
        dsimp [L] at hr
        linarith [hr.2]
      have hinside := hsegment (t + r) (by linarith) hphysical
      rw [hcurve_eq]
      exact costaPhysicalHoleInteriorLift_subset_closed ε hinside
  have hψU : MapsTo ψ S (costaPhysicalHoleInteriorLift ε) := by
    intro r hr
    change r ∈ Ioo 0 L at hr
    have hphysical : t + r ≤ a * ε / Real.pi := by
      dsimp [L] at hr
      linarith [hr.2]
    have hinside := hsegment (t + r) (by linarith [hr.1]) hphysical
    rw [hcurve_eq]
    exact hinside
  have hψ : ContDiffOn ℝ 1 ψ Set.univ := by
    intro r hr
    fun_prop
  have hsource := (weightedOpenC2Graph_norm_iff α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) (costaPhysicalHoleInteriorLift ε) πi u
    ‖u‖ (norm_nonneg u)).1 le_rfl
  have hDnorm (p : CostaPhysicalHoleCarrier ε) : ‖D p‖ ≤ ‖u‖ := by
    exact hsource.2.1 p
  have hpull (r : ℝ) (hr : r ∈ closure S) :
      HasFDerivWithinAt (openLiftReading T πc W ∘ ψ)
        ((openLiftReading T πc D (ψ r)).comp (fderiv ℝ ψ r))
        (closure S) r := by
    exact hasFDerivWithinAt_pullback_closure_of_lifted_derivative
      (costaPhysicalHoleInteriorLift ε) T
      (costaPhysicalHoleInteriorLift_isOpen ε)
      (costaPhysicalHoleInteriorLift_subset_closed ε)
      πc (costaPhysicalHoleClosedReading_continuous ε) W D u.property.1
      S Set.univ isOpen_Ioo (convex_Ioo 0 L) isOpen_univ (by simp)
      ψ hψ hψT hψU hr
  let F : ℝ → ℝ := fun r => ε⁻¹ * openLiftReading T πc W (ψ r)
  let F' : ℝ → ℝ := fun r =>
    if hr : ψ r ∈ T then ε⁻¹ * D (πc ⟨ψ r, hr⟩) y else 0
  have hderiv (r : ℝ) (hr : r ∈ Icc 0 L) :
      HasDerivWithinAt F (F' r) (Icc 0 L) r := by
    have hrcl : r ∈ closure S := by rw [hclosure]; exact hr
    have hscale := (hpull r hrcl).const_mul (ε⁻¹)
    have hψat : HasDerivAt ψ y r := by
      dsimp [ψ]
      simpa [z, add_comm] using (hasDerivAt_id r).smul_const y |>.const_add z
    have hψfderiv : fderiv ℝ ψ r = ContinuousLinearMap.toSpanSingleton ℝ y :=
      hψat.hasFDerivAt.fderiv
    have hformula :
        ((D (πc ⟨ψ r, hψT hrcl⟩)).comp (fderiv ℝ ψ r)) 1 =
          D (πc ⟨ψ r, hψT hrcl⟩) y := by
      rw [hψfderiv]
      simp [ContinuousLinearMap.comp_apply]
    have hscaled := hscale.hasDerivWithinAt
    rw [hclosure] at hscaled
    have hderivEq :
        (ε⁻¹ • ((openLiftReading T πc D (ψ r)).comp (fderiv ℝ ψ r))) 1 =
          ε⁻¹ * D (πc ⟨ψ r, hψT hrcl⟩) y := by
      rw [openLiftReading_mem T πc D ⟨ψ r, hψT hrcl⟩,
        smul_apply, hformula, smul_eq_mul]
    have hscaled' : HasDerivWithinAt F
        (ε⁻¹ * D (πc ⟨ψ r, hψT hrcl⟩) y) (Icc 0 L) r := by
      simpa [F, Function.comp_apply, hderivEq] using hscaled
    have hF' : F' r = ε⁻¹ * D (πc ⟨ψ r, hψT hrcl⟩) y := by
      simp [F', hψT hrcl]
    rw [hF']
    exact hscaled'
  have hbound (r : ℝ) (hr : r ∈ Ico 0 L) : ‖F' r‖ ≤ ‖u‖ / ε := by
    have hrcl : r ∈ closure S := by rw [hclosure]; exact Ico_subset_Icc_self hr
    have hq : ψ r ∈ T := hψT hrcl
    have hDval : ‖(D (πc ⟨ψ r, hq⟩)) y‖ ≤ ‖D (πc ⟨ψ r, hq⟩)‖ * ‖y‖ :=
      (D (πc ⟨ψ r, hq⟩)).le_opNorm y
    simp only [F', dite_eq_left hq]
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    calc
      ε⁻¹ * ‖(D (πc ⟨ψ r, hq⟩)) y‖ ≤
          ε⁻¹ * (‖D (πc ⟨ψ r, hq⟩)‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left hDval (by positivity)
      _ ≤ ε⁻¹ * ‖u‖ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa [hy] using hDnorm (πc ⟨ψ r, hq⟩)
      _ = ‖u‖ / ε := by rw [div_eq_mul_inv]; ring
  have hcontinuous : ContinuousOn F (Icc 0 L) := by
    have hψcontinuous : ContinuousOn ψ (Icc 0 L) :=
      hψ.continuousOn.mono (subset_univ _)
    have hbase := (openLiftReading_continuousOn T πc
      (costaPhysicalHoleClosedReading_continuous ε) W).comp hψcontinuous
      (fun r hr => hψT (by rw [hclosure]; exact hr))
    simpa [F] using hbase.const_mul (ε⁻¹)
  have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment hcontinuous
    (fun r hr => (hderiv r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hr)) hbound L (⟨le_of_lt hL, le_rfl⟩)
  have htrace := costaPhysicalHoleRescaledBoundaryValue_radial_hasDerivWithinAt
    hHM ε hε hεscale α u a y t htouter q hqfront hqeq hsegment
  have hstart : F 0 = costaPhysicalHoleRescaledBoundaryValue hHM ε hε α u ⟨q, hqfront⟩ := by
    simpa [F, ψ, z, T, πc, W] using htrace.1
  have hsum : t + L = a * ε / Real.pi := by dsimp [L]; ring
  have htarget₁ : z + L • y = target₁ := by
    calc
      z + L • y = ψ L := by simp [ψ, z]
      _ = omega + (t + L) • y := hcurve_eq L
      _ = target₁ := by rw [hsum]
  have htarget₂ : target₁ = target₂ := by
    apply congrArg (fun x : ℂ => omega + x)
    rw [smul_smul]
    congr 1
    ring
  have htargetInside : omega + (a * ε / Real.pi) • y ∈
      costaPhysicalHoleInteriorLift ε := by
    have hsum : t + L = a * ε / Real.pi := by dsimp [L]; ring
    have h := hsegment (t + L) (by rw [hsum]; linarith [hL]) (le_of_eq hsum)
    simpa only [hsum] using h
  have htarget₂Inside : target₂ ∈ costaPhysicalHoleInteriorLift ε := by
    rw [← htarget₂]
    exact htargetInside
  have htargetCarrier :
      πc ⟨target₁, costaPhysicalHoleInteriorLift_subset_closed ε htargetInside⟩ =
        πi ⟨target₂, htarget₂Inside⟩ := by
    apply Subtype.ext
    dsimp [πc, πi, costaPhysicalHoleClosedReading, costaPhysicalHoleInteriorReading]
    rw [htarget₂]
  have hend : F L = costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u (a • y) := by
    change ε⁻¹ * openLiftReading T πc W (ψ L) = _
    rw [show ψ L = target₁ by
      calc
        ψ L = z + L • y := by rfl
        _ = target₁ := htarget₁]
    rw [openLiftReading_mem T πc W
      ⟨target₁, costaPhysicalHoleInteriorLift_subset_closed ε htargetInside⟩,
      costaPhysicalHoleRescaledJacobiReadout, openLiftReading_mem _ _ W
        ⟨target₂, htarget₂Inside⟩]
    rw [htargetCarrier]
  have hdiff := hmv
  calc
    ‖costaPhysicalHoleRescaledBoundaryValue hHM ε hε α u ⟨q, hqfront⟩ -
        costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u (a • y)‖ =
        ‖F L - F 0‖ := by rw [hend, hstart, norm_sub_rev]
    _ ≤ (‖u‖ / ε) * (L - 0) := hdiff
    _ = ((a * ε / Real.pi - t) / ε) * ‖u‖ := by
      dsimp [L]
      ring

/-- The same radial transfer estimate starts at any actual interior point of
the moving domain, not only at its physical boundary. This lets a later
contradiction argument compare sequence-dependent points near the shrinking
hole with values on a fixed exterior annulus. -/
theorem costaPhysicalHoleRescaledJacobiReadout_radial_close_to_outer_readout
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (a : ℝ) (y : ℂ) (hy : ‖y‖ = 1) (t : ℝ)
    (htouter : t < a * ε / Real.pi)
    (hstart : omega + t • y ∈ costaPhysicalHoleInteriorLift ε)
    (hsegment : ∀ s : ℝ, t < s → s ≤ a * ε / Real.pi →
      omega + s • y ∈ costaPhysicalHoleInteriorLift ε) :
    ‖costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u
        ((Real.pi * t / ε) • y) -
      costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u (a • y)‖ ≤
      ((a * ε / Real.pi - t) / ε) * ‖u‖ := by
  classical
  let L : ℝ := a * ε / Real.pi - t
  let z : ℂ := omega + t • y
  let T := costaPhysicalHoleClosedLift ε
  let πc := costaPhysicalHoleClosedReading ε
  let πi := costaPhysicalHoleInteriorReading ε
  let W := localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1
  let D := u.val.2.1
  let S : Set ℝ := Ioo 0 L
  let ψ : ℝ → ℂ := fun r => z + r • y
  let target₁ : ℂ := omega + (a * ε / Real.pi) • y
  let target₂ : ℂ := omega + (ε / Real.pi) • (a • y)
  have hL : 0 < L := by dsimp [L]; exact sub_pos.mpr htouter
  have hclosure : closure S = Icc 0 L := by
    dsimp [S]
    rw [closure_Ioo hL.ne]
  have hzt : z ∈ T := by
    exact costaPhysicalHoleInteriorLift_subset_closed ε hstart
  have hcurve_eq (r : ℝ) : ψ r = omega + (t + r) • y := by
    calc
      ψ r = omega + (t • y + r • y) := by simp [ψ, z, add_assoc]
      _ = omega + (t + r) • y := by rw [← add_smul]
  have hψT : MapsTo ψ (closure S) T := by
    intro r hr
    rw [hclosure] at hr
    by_cases hr0 : r = 0
    · subst r
      simpa [ψ, z] using hzt
    · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      have hphysical : t + r ≤ a * ε / Real.pi := by
        dsimp [L] at hr
        linarith [hr.2]
      have hinside := hsegment (t + r) (by linarith) hphysical
      rw [hcurve_eq]
      exact costaPhysicalHoleInteriorLift_subset_closed ε hinside
  have hψU : MapsTo ψ S (costaPhysicalHoleInteriorLift ε) := by
    intro r hr
    change r ∈ Ioo 0 L at hr
    have hphysical : t + r ≤ a * ε / Real.pi := by
      dsimp [L] at hr
      linarith [hr.2]
    have hinside := hsegment (t + r) (by linarith [hr.1]) hphysical
    rw [hcurve_eq]
    exact hinside
  have hψ : ContDiffOn ℝ 1 ψ Set.univ := by
    intro r hr
    fun_prop
  have hsource := (weightedOpenC2Graph_norm_iff α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) (costaPhysicalHoleInteriorLift ε) πi u
    ‖u‖ (norm_nonneg u)).1 le_rfl
  have hDnorm (p : CostaPhysicalHoleCarrier ε) : ‖D p‖ ≤ ‖u‖ := by
    exact hsource.2.1 p
  have hpull (r : ℝ) (hr : r ∈ closure S) :
      HasFDerivWithinAt (openLiftReading T πc W ∘ ψ)
        ((openLiftReading T πc D (ψ r)).comp (fderiv ℝ ψ r))
        (closure S) r := by
    exact hasFDerivWithinAt_pullback_closure_of_lifted_derivative
      (costaPhysicalHoleInteriorLift ε) T
      (costaPhysicalHoleInteriorLift_isOpen ε)
      (costaPhysicalHoleInteriorLift_subset_closed ε)
      πc (costaPhysicalHoleClosedReading_continuous ε) W D u.property.1
      S Set.univ isOpen_Ioo (convex_Ioo 0 L) isOpen_univ (by simp)
      ψ hψ hψT hψU hr
  let F : ℝ → ℝ := fun r => ε⁻¹ * openLiftReading T πc W (ψ r)
  let F' : ℝ → ℝ := fun r =>
    if hr : ψ r ∈ T then ε⁻¹ * D (πc ⟨ψ r, hr⟩) y else 0
  have hderiv (r : ℝ) (hr : r ∈ Icc 0 L) :
      HasDerivWithinAt F (F' r) (Icc 0 L) r := by
    have hrcl : r ∈ closure S := by rw [hclosure]; exact hr
    have hscale := (hpull r hrcl).const_mul (ε⁻¹)
    have hψat : HasDerivAt ψ y r := by
      dsimp [ψ]
      simpa [z, add_comm] using (hasDerivAt_id r).smul_const y |>.const_add z
    have hψfderiv : fderiv ℝ ψ r = ContinuousLinearMap.toSpanSingleton ℝ y :=
      hψat.hasFDerivAt.fderiv
    have hformula :
        ((D (πc ⟨ψ r, hψT hrcl⟩)).comp (fderiv ℝ ψ r)) 1 =
          D (πc ⟨ψ r, hψT hrcl⟩) y := by
      rw [hψfderiv]
      simp [ContinuousLinearMap.comp_apply]
    have hscaled := hscale.hasDerivWithinAt
    rw [hclosure] at hscaled
    have hderivEq :
        (ε⁻¹ • ((openLiftReading T πc D (ψ r)).comp (fderiv ℝ ψ r))) 1 =
          ε⁻¹ * D (πc ⟨ψ r, hψT hrcl⟩) y := by
      rw [openLiftReading_mem T πc D ⟨ψ r, hψT hrcl⟩,
        smul_apply, hformula, smul_eq_mul]
    have hscaled' : HasDerivWithinAt F
        (ε⁻¹ * D (πc ⟨ψ r, hψT hrcl⟩) y) (Icc 0 L) r := by
      simpa [F, Function.comp_apply, hderivEq] using hscaled
    have hF' : F' r = ε⁻¹ * D (πc ⟨ψ r, hψT hrcl⟩) y := by
      simp [F', hψT hrcl]
    rw [hF']
    exact hscaled'
  have hbound (r : ℝ) (hr : r ∈ Ico 0 L) : ‖F' r‖ ≤ ‖u‖ / ε := by
    have hrcl : r ∈ closure S := by rw [hclosure]; exact Ico_subset_Icc_self hr
    have hq : ψ r ∈ T := hψT hrcl
    have hDval : ‖(D (πc ⟨ψ r, hq⟩)) y‖ ≤ ‖D (πc ⟨ψ r, hq⟩)‖ * ‖y‖ :=
      (D (πc ⟨ψ r, hq⟩)).le_opNorm y
    simp only [F', dite_eq_left hq]
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    calc
      ε⁻¹ * ‖(D (πc ⟨ψ r, hq⟩)) y‖ ≤
          ε⁻¹ * (‖D (πc ⟨ψ r, hq⟩)‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left hDval (by positivity)
      _ ≤ ε⁻¹ * ‖u‖ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa [hy] using hDnorm (πc ⟨ψ r, hq⟩)
      _ = ‖u‖ / ε := by rw [div_eq_mul_inv]; ring
  have hcontinuous : ContinuousOn F (Icc 0 L) := by
    have hψcontinuous : ContinuousOn ψ (Icc 0 L) :=
      hψ.continuousOn.mono (subset_univ _)
    have hbase := (openLiftReading_continuousOn T πc
      (costaPhysicalHoleClosedReading_continuous ε) W).comp hψcontinuous
      (fun r hr => hψT (by rw [hclosure]; exact hr))
    simpa [F] using hbase.const_mul (ε⁻¹)
  have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment hcontinuous
    (fun r hr => (hderiv r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hr)) hbound L (⟨le_of_lt hL, le_rfl⟩)
  have hbaseScale :
      omega + (ε / Real.pi) • ((Real.pi * t / ε) • y) = z := by
    rw [smul_smul]
    congr 1
    field_simp [ne_of_gt hε, Real.pi_ne_zero]
  have hstart : F 0 = costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u
      ((Real.pi * t / ε) • y) := by
    have hcarrier : πc ⟨z, hzt⟩ =
        πi ⟨z, hstart⟩ := by
      apply Subtype.ext
      rfl
    change ε⁻¹ * openLiftReading T πc W (ψ 0) = _
    simp only [ψ, zero_smul, add_zero]
    rw [openLiftReading_mem T πc W ⟨z, hzt⟩,
      costaPhysicalHoleRescaledJacobiReadout, hbaseScale,
      openLiftReading_mem _ _ W ⟨z, hstart⟩]
    rw [hcarrier]
  have hsum : t + L = a * ε / Real.pi := by dsimp [L]; ring
  have htarget₁ : z + L • y = target₁ := by
    calc
      z + L • y = ψ L := by simp [ψ, z]
      _ = omega + (t + L) • y := hcurve_eq L
      _ = target₁ := by rw [hsum]
  have htarget₂ : target₁ = target₂ := by
    apply congrArg (fun x : ℂ => omega + x)
    rw [smul_smul]
    congr 1
    ring
  have htargetInside : omega + (a * ε / Real.pi) • y ∈
      costaPhysicalHoleInteriorLift ε := by
    have hsum : t + L = a * ε / Real.pi := by dsimp [L]; ring
    have h := hsegment (t + L) (by rw [hsum]; linarith [hL]) (le_of_eq hsum)
    simpa only [hsum] using h
  have htarget₂Inside : target₂ ∈ costaPhysicalHoleInteriorLift ε := by
    rw [← htarget₂]
    exact htargetInside
  have htargetCarrier :
      πc ⟨target₁, costaPhysicalHoleInteriorLift_subset_closed ε htargetInside⟩ =
        πi ⟨target₂, htarget₂Inside⟩ := by
    apply Subtype.ext
    dsimp [πc, πi, costaPhysicalHoleClosedReading, costaPhysicalHoleInteriorReading]
    rw [htarget₂]
  have hend : F L = costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u (a • y) := by
    change ε⁻¹ * openLiftReading T πc W (ψ L) = _
    rw [show ψ L = target₁ by
      calc
        ψ L = z + L • y := by rfl
        _ = target₁ := htarget₁]
    rw [openLiftReading_mem T πc W
      ⟨target₁, costaPhysicalHoleInteriorLift_subset_closed ε htargetInside⟩,
      costaPhysicalHoleRescaledJacobiReadout, openLiftReading_mem _ _ W
        ⟨target₂, htarget₂Inside⟩]
    rw [htargetCarrier]
  calc
    ‖costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u
        ((Real.pi * t / ε) • y) -
        costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u (a • y)‖ =
        ‖F L - F 0‖ := by rw [hend, hstart, norm_sub_rev]
    _ ≤ (‖u‖ / ε) * (L - 0) := hmv
    _ = ((a * ε / Real.pi - t) / ε) * ‖u‖ := by
      dsimp [L]
      ring

/-- The radial transfer estimate now applies directly to any actual interior
point on a sufficiently small saddle blow-up ray. The geometry lemma locates
that point beyond the true physical boundary crossing and supplies the whole
interior segment required by the analytic estimate. -/
theorem costaPhysicalHoleRescaledJacobiReadout_radial_close_to_outer_readout_of_interior_start
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a : ℝ) (ha : 1 < a) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
      ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
        (y : ℂ), ‖y‖ = 1 → ∀ t : ℝ, 0 < t → t < a * ε / Real.pi →
          omega + t • y ∈ costaPhysicalHoleInteriorLift ε →
          ‖costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u
              ((Real.pi * t / ε) • y) -
            costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u (a • y)‖ ≤
            ((a * ε / Real.pi - t) / ε) * ‖u‖ := by
  obtain ⟨ε₀, hε₀, hsegment⟩ :=
    costaPhysicalHoleInteriorLift_radial_segment_from_interior hHM a ha
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε₀' α u y hy t ht htouter hstart
  have hphysicalSegment := hsegment ε hε hε₀' y hy t ht htouter hstart
  exact costaPhysicalHoleRescaledJacobiReadout_radial_close_to_outer_readout
    hHM ε hε α u a y hy t htouter hstart hphysicalSegment

/-- Exact gradient formula for the article-rescaled interior readout. The
coordinate change contributes precisely `1 / π` to the actual source
covector. -/
lemma costaPhysicalHoleRescaledJacobiReadout_fderiv_eq_source_gradient
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (y : ℂ)
    (hy : omega + (ε / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε) :
    fderiv ℝ (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u) y =
      (1 / Real.pi) • u.val.2.1
        (costaPhysicalHoleInteriorReading ε ⟨
          omega + (ε / Real.pi) • y, hy⟩) := by
  let S := costaPhysicalHoleInteriorLift ε
  let c : ℝ := ε / Real.pi
  let x : ℂ := omega + c • y
  let q : CostaPhysicalHoleCarrier ε := costaPhysicalHoleInteriorReading ε ⟨x, by
    simpa [x, c] using hy⟩
  let F : ℂ → ℝ := openLiftReading S (costaPhysicalHoleInteriorReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
  let D : ℂ →L[ℝ] ℝ := u.val.2.1 q
  have hF : HasFDerivAt F D x := by
    dsimp [F, D, q, S]
    exact weightedOpenC2Graph_first_derivative α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) u ⟨x, by simpa [x, c] using hy⟩
  have hlin : HasFDerivAt (fun z : ℂ => c • z)
      (c • ContinuousLinearMap.id ℝ ℂ) y :=
    (c • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt
  have haffine : HasFDerivAt (fun z : ℂ => omega + c • z)
      (c • ContinuousLinearMap.id ℝ ℂ) y := by
    convert hlin.const_add omega using 1
  have hscaled := (hF.comp y haffine).const_mul (ε⁻¹)
  have hderiv : fderiv ℝ (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u) y =
      ε⁻¹ • (D.comp (c • ContinuousLinearMap.id ℝ ℂ)) := by
    apply HasFDerivAt.fderiv
    change HasFDerivAt (fun z : ℂ => ε⁻¹ * F (omega + c • z)) _ y
    exact hscaled
  have hq : q = costaPhysicalHoleInteriorReading ε ⟨
      omega + (ε / Real.pi) • y, hy⟩ := by
    apply Subtype.ext
    simp [q, x, c]
  apply ContinuousLinearMap.ext
  intro v
  rw [hderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  dsimp [c]
  field_simp [ne_of_gt hε, Real.pi_ne_zero]
  change (u.val.2.1 q) v =
    (u.val.2.1 (costaPhysicalHoleInteriorReading ε
      ⟨omega + (ε / Real.pi) • y, hy⟩)) v
  rw [hq]

/-- The radial component of the true rescaled boundary gradient is close to
the exterior rescaled gradient along the actual moving-interior segment. The
weighted X norm controls the second source jet, and the physical weight is at
least ε on the whole closed carrier. -/
theorem costaPhysicalHoleRescaledBoundaryGradient_radial_close_to_outer_derivative
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (a : ℝ) (y : ℂ) (hy : ‖y‖ = 1) (t : ℝ)
    (htouter : t < a * ε / Real.pi) (q : CostaParameterTorus)
    (hqfront : q ∈ frontier (costaPhysicalHoleDomain ε))
    (hqeq : q = costaTorusProjection (omega + t • y))
    (hsegment : ∀ s : ℝ, t < s → s ≤ a * ε / Real.pi →
      omega + s • y ∈ costaPhysicalHoleInteriorLift ε) :
    ‖costaPhysicalHoleRescaledBoundaryGradient hHM ε hε α u ⟨q, hqfront⟩ y -
        fderiv ℝ (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u)
          (a • y) y‖ ≤ ((a * ε / Real.pi - t) / (ε * Real.pi)) * ‖u‖ := by
  classical
  let L : ℝ := a * ε / Real.pi - t
  let z : ℂ := omega + t • y
  let T := costaPhysicalHoleClosedLift ε
  let πc := costaPhysicalHoleClosedReading ε
  let πi := costaPhysicalHoleInteriorReading ε
  let G := u.val.2.1
  let H := scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
  let S : Set ℝ := Ioo 0 L
  let ψ : ℝ → ℂ := fun r => z + r • y
  let target₁ : ℂ := omega + (a * ε / Real.pi) • y
  let target₂ : ℂ := omega + (ε / Real.pi) • (a • y)
  have hL : 0 < L := by dsimp [L]; exact sub_pos.mpr htouter
  have hclosure : closure S = Icc 0 L := by
    dsimp [S]
    rw [closure_Ioo hL.ne]
  have hzt : z ∈ T := by
    change costaTorusProjection z ∈ costaPhysicalHoleDomain ε
    rw [show z = omega + t • y from rfl, ← hqeq]
    exact (costaPhysicalHoleDomain_isClosed ε).frontier_subset hqfront
  have hcurve_eq (r : ℝ) : ψ r = omega + (t + r) • y := by
    calc
      ψ r = omega + (t • y + r • y) := by simp [ψ, z, add_assoc]
      _ = omega + (t + r) • y := by rw [← add_smul]
  have hψT : MapsTo ψ (closure S) T := by
    intro r hr
    rw [hclosure] at hr
    by_cases hr0 : r = 0
    · subst r
      simpa [ψ, z] using hzt
    · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      have hphysical : t + r ≤ a * ε / Real.pi := by
        dsimp [L] at hr
        linarith [hr.2]
      have hinside := hsegment (t + r) (by linarith) hphysical
      rw [hcurve_eq]
      exact costaPhysicalHoleInteriorLift_subset_closed ε hinside
  have hψU : MapsTo ψ S (costaPhysicalHoleInteriorLift ε) := by
    intro r hr
    change r ∈ Ioo 0 L at hr
    have hphysical : t + r ≤ a * ε / Real.pi := by
      dsimp [L] at hr
      linarith [hr.2]
    have hinside := hsegment (t + r) (by linarith [hr.1]) hphysical
    rw [hcurve_eq]
    exact hinside
  have hψ : ContDiffOn ℝ 1 ψ Set.univ := by
    intro r hr
    fun_prop
  have hsource := (weightedOpenC2Graph_norm_iff α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) (costaPhysicalHoleInteriorLift ε) πi u
    ‖u‖ (norm_nonneg u)).1 le_rfl
  have hHweighted (p : CostaPhysicalHoleCarrier ε) :
      costaPhysicalHoleWeight hHM ε p * ‖H p‖ ≤ ‖u‖ := hsource.2.2.1 p
  have hHnorm (p : CostaPhysicalHoleCarrier ε) : ‖H p‖ ≤ ‖u‖ / ε := by
    apply (le_div_iff₀ hε).2
    calc
      ‖H p‖ * ε = ε * ‖H p‖ := by ring
      _ ≤ costaPhysicalHoleWeight hHM ε p * ‖H p‖ :=
        mul_le_mul_of_nonneg_right
          (costaPhysicalHoleWeight_lower_bound hHM ε hεscale p) (norm_nonneg (H p))
      _ ≤ ‖u‖ := hHweighted p
  have hpull (r : ℝ) (hr : r ∈ closure S) :
      HasFDerivWithinAt (openLiftReading T πc G ∘ ψ)
        ((openLiftReading T πc H (ψ r)).comp (fderiv ℝ ψ r))
        (closure S) r := by
    exact hasFDerivWithinAt_pullback_closure_of_lifted_derivative
      (costaPhysicalHoleInteriorLift ε) T
      (costaPhysicalHoleInteriorLift_isOpen ε)
      (costaPhysicalHoleInteriorLift_subset_closed ε)
      πc (costaPhysicalHoleClosedReading_continuous ε) G H u.property.2
      S Set.univ isOpen_Ioo (convex_Ioo 0 L) isOpen_univ (by simp)
      ψ hψ hψT hψU hr
  let F : ℝ → ℝ := fun r => (1 / Real.pi) *
    (openLiftReading T πc G (ψ r)) y
  let F' : ℝ → ℝ := fun r =>
    if hr : ψ r ∈ T then (1 / Real.pi) * (H (πc ⟨ψ r, hr⟩) y y) else 0
  have hderiv (r : ℝ) (hr : r ∈ Icc 0 L) :
      HasDerivWithinAt F (F' r) (Icc 0 L) r := by
    have hrcl : r ∈ closure S := by rw [hclosure]; exact hr
    have hψat : HasDerivAt ψ y r := by
      dsimp [ψ]
      simpa [z, add_comm] using (hasDerivAt_id r).smul_const y |>.const_add z
    have hψfderiv : fderiv ℝ ψ r = ContinuousLinearMap.toSpanSingleton ℝ y :=
      hψat.hasFDerivAt.fderiv
    have hconst : HasFDerivWithinAt (fun _ : ℝ => y) 0 (closure S) r :=
      hasFDerivWithinAt_const (𝕜 := ℝ) y r (closure S)
    have happly := (hpull r hrcl).clm_apply hconst
    have happly' := happly.hasDerivWithinAt
    rw [hclosure] at happly'
    have hformula :
        (((openLiftReading T πc H (ψ r)).comp (fderiv ℝ ψ r)).flip y) 1 =
          H (πc ⟨ψ r, hψT hrcl⟩) y y := by
      rw [openLiftReading_mem T πc H ⟨ψ r, hψT hrcl⟩, hψfderiv]
      simp [ContinuousLinearMap.comp_apply]
    have hraw : HasDerivWithinAt
        (fun s : ℝ => (openLiftReading T πc G (ψ s)) y)
        (H (πc ⟨ψ r, hψT hrcl⟩) y y) (Icc 0 L) r := by
      simpa [openLiftReading_mem T πc G ⟨ψ r, hψT hrcl⟩,
        openLiftReading_mem T πc H ⟨ψ r, hψT hrcl⟩,
        hψfderiv, hformula, ContinuousLinearMap.comp_apply] using happly'
    have hscaled := hraw.const_mul (1 / Real.pi)
    have hscaled' : HasDerivWithinAt F
        ((1 / Real.pi) * (H (πc ⟨ψ r, hψT hrcl⟩) y y)) (Icc 0 L) r := by
      simpa [F] using hscaled
    have hF' : F' r = (1 / Real.pi) * (H (πc ⟨ψ r, hψT hrcl⟩) y y) := by
      simp [F', hψT hrcl]
    rw [hF']
    exact hscaled'
  have hbound (r : ℝ) (hr : r ∈ Ico 0 L) :
      ‖F' r‖ ≤ ‖u‖ / (Real.pi * ε) := by
    have hrcl : r ∈ closure S := by rw [hclosure]; exact Ico_subset_Icc_self hr
    have hq : ψ r ∈ T := hψT hrcl
    have hHbound : ‖(H (πc ⟨ψ r, hq⟩) y) y‖ ≤ ‖u‖ / ε := by
      calc
        ‖(H (πc ⟨ψ r, hq⟩) y) y‖ ≤ ‖H (πc ⟨ψ r, hq⟩) y‖ * ‖y‖ :=
          (H (πc ⟨ψ r, hq⟩) y).le_opNorm y
        _ ≤ (‖H (πc ⟨ψ r, hq⟩)‖ * ‖y‖) * ‖y‖ :=
          mul_le_mul_of_nonneg_right
            ((H (πc ⟨ψ r, hq⟩)).le_opNorm y) (norm_nonneg y)
        _ = ‖H (πc ⟨ψ r, hq⟩)‖ := by rw [hy]; ring
        _ ≤ ‖u‖ / ε := hHnorm _
    simp only [F', dite_eq_left hq]
    rw [norm_mul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1 / Real.pi)]
    calc
      (1 / Real.pi) * ‖((H (πc ⟨ψ r, hq⟩) y) y)‖ ≤
          (1 / Real.pi) * (‖u‖ / ε) :=
        mul_le_mul_of_nonneg_left hHbound (by positivity)
      _ = ‖u‖ / (Real.pi * ε) := by ring
  have hψcontinuous : ContinuousOn ψ (Icc 0 L) :=
    hψ.continuousOn.mono (subset_univ _)
  have hbase := (openLiftReading_continuousOn T πc
    (costaPhysicalHoleClosedReading_continuous ε) G).comp hψcontinuous
    (fun r hr => hψT (by rw [hclosure]; exact hr))
  have hconstant : ContinuousOn (fun _ : ℝ => y) (Icc 0 L) := continuousOn_const
  have hrawContinuous := hbase.clm_apply hconstant
  have hcontinuous : ContinuousOn F (Icc 0 L) := by
    simpa [F] using hrawContinuous.const_mul (1 / Real.pi)
  have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment hcontinuous
    (fun r hr => (hderiv r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hr)) hbound L ⟨le_of_lt hL, le_rfl⟩
  let qB : CostaPhysicalHoleBoundary ε := ⟨q, hqfront⟩
  have hcarrier : πc ⟨z, hzt⟩ = costaPhysicalBoundaryToHole ε qB := by
    apply Subtype.ext
    exact hqeq.symm
  have hstart : F 0 = costaPhysicalHoleRescaledBoundaryGradient hHM ε hε α u qB y := by
    simp only [F, ψ, zero_smul, add_zero]
    rw [openLiftReading_mem T πc G ⟨z, hzt⟩, hcarrier]
    simp [costaPhysicalHoleRescaledBoundaryGradient,
      costaWeightedSourceBoundaryGradient, G, smul_eq_mul]
  have hsum : t + L = a * ε / Real.pi := by dsimp [L]; ring
  have htarget₁ : z + L • y = target₁ := by
    calc
      z + L • y = ψ L := by simp [ψ, z]
      _ = omega + (t + L) • y := hcurve_eq L
      _ = target₁ := by rw [hsum]
  have htarget₂ : target₁ = target₂ := by
    apply congrArg (fun x : ℂ => omega + x)
    rw [smul_smul]
    congr 1
    ring
  have htargetInside : omega + (a * ε / Real.pi) • y ∈
      costaPhysicalHoleInteriorLift ε := by
    have h := hsegment (t + L) (by rw [hsum]; linarith [hL]) (le_of_eq hsum)
    simpa only [hsum] using h
  have htarget₂Inside : target₂ ∈ costaPhysicalHoleInteriorLift ε := by
    rw [← htarget₂]
    exact htargetInside
  have htargetCarrier :
      πc ⟨target₁, costaPhysicalHoleInteriorLift_subset_closed ε htargetInside⟩ =
        πi ⟨target₂, htarget₂Inside⟩ := by
    apply Subtype.ext
    dsimp [πc, πi, costaPhysicalHoleClosedReading, costaPhysicalHoleInteriorReading]
    rw [htarget₂]
  have hrescaledGradient :=
    costaPhysicalHoleRescaledJacobiReadout_fderiv_eq_source_gradient
      hHM ε hε α u (a • y) (by simpa [target₂, smul_smul] using htarget₂Inside)
  have hend : F L = fderiv ℝ
      (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u) (a • y) y := by
    change (1 / Real.pi) * (openLiftReading T πc G (ψ L)) y = _
    rw [show ψ L = target₁ by
      calc
        ψ L = z + L • y := by rfl
        _ = target₁ := htarget₁]
    rw [openLiftReading_mem T πc G
      ⟨target₁, costaPhysicalHoleInteriorLift_subset_closed ε htargetInside⟩]
    rw [show fderiv ℝ (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u)
        (a • y) y =
        ((1 / Real.pi) • u.val.2.1 (πi ⟨target₂, htarget₂Inside⟩)) y by
          rw [hrescaledGradient]]
    rw [← htargetCarrier]
    simp [G, smul_eq_mul]
  have hdiff := hmv
  calc
    ‖costaPhysicalHoleRescaledBoundaryGradient hHM ε hε α u qB y -
        fderiv ℝ (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u)
          (a • y) y‖ = ‖F L - F 0‖ := by rw [hend, hstart, norm_sub_rev]
    _ ≤ (‖u‖ / (Real.pi * ε)) * (L - 0) := hdiff
    _ = ((a * ε / Real.pi - t) / (ε * Real.pi)) * ‖u‖ := by
      dsimp [L]
      ring

/-- Uniformly in every unit saddle direction, each sufficiently small true
physical boundary crossing has both the value and radial-gradient transfer
estimates to the actual rescaled readout at any fixed outer radius `a > 1`.
The true frontier point and the actual interior segment are retained. -/
theorem costaPhysicalHoleRescaledBoundary_radial_data_close_to_outer_readout
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a : ℝ) (ha : 1 < a) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
      ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
        (y : ℂ), ‖y‖ = 1 →
        ∃ t : ℝ, 0 < t ∧ t < a * ε / Real.pi ∧
          |Real.pi * t / ε - 1| < a - 1 ∧
          ∃ q : CostaParameterTorus,
            ∃ hqfront : q ∈ frontier (costaPhysicalHoleDomain ε),
              (‖costaPhysicalHoleRescaledBoundaryValue hHM ε hε α u
                  ⟨q, hqfront⟩ -
                costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u (a • y)‖ ≤
                  ((a * ε / Real.pi - t) / ε) * ‖u‖ ∧
                ‖costaPhysicalHoleRescaledBoundaryGradient hHM ε hε α u
                    ⟨q, hqfront⟩ y -
                  fderiv ℝ (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u)
                    (a • y) y‖ ≤
                  ((a * ε / Real.pi - t) / (ε * Real.pi)) * ‖u‖) ∧
              (‖costaPhysicalHoleRescaledBoundaryValue hHM ε hε α u
                  ⟨q, hqfront⟩ -
                costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u (a • y)‖ ≤
                  (2 * (a - 1) / Real.pi) * ‖u‖ ∧
                ‖costaPhysicalHoleRescaledBoundaryGradient hHM ε hε α u
                    ⟨q, hqfront⟩ y -
                  fderiv ℝ (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u)
                    (a • y) y‖ ≤
                  (2 * (a - 1) / Real.pi ^ 2) * ‖u‖) ∧
              q = costaTorusProjection (omega + t • y) := by
  obtain ⟨εrad, hεrad, hrays⟩ :=
    costaPhysicalHoleInteriorLift_radial_segment_after_boundary hHM a ha
  let ε₀ := min εrad (costaArticleScaleRadius hHM)
  have hε₀ : 0 < ε₀ :=
    lt_min hεrad (costaArticleScaleRadius_pos hHM)
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε₀' α u y hy
  have hεrad' : ε < εrad := lt_of_lt_of_le hε₀' (min_le_left _ _)
  have hεscale : ε < costaArticleScaleRadius hHM :=
    lt_of_lt_of_le hε₀' (min_le_right _ _)
  obtain ⟨t, ht, htouter, hclose, q, hqfront, hqeq, hsegment⟩ :=
    hrays ε hε hεrad' y hy
  have hvalue := costaPhysicalHoleRescaledBoundaryValue_radial_close_to_outer_readout
    hHM ε hε hεscale α u a y hy t htouter q hqfront hqeq hsegment
  have hgradient :=
    costaPhysicalHoleRescaledBoundaryGradient_radial_close_to_outer_derivative
      hHM ε hε hεscale α u a y hy t htouter q hqfront hqeq hsegment
  have hratioLower : 2 - a < Real.pi * t / ε := by
    rw [abs_lt] at hclose
    linarith
  have hvalueFactor :
      (a * ε / Real.pi - t) / ε < 2 * (a - 1) / Real.pi := by
    have heq : (a * ε / Real.pi - t) / ε =
        (a - Real.pi * t / ε) / Real.pi := by
      field_simp [ne_of_gt hε, Real.pi_ne_zero]
    rw [heq]
    apply div_lt_div_of_pos_right _ Real.pi_pos
    linarith
  have hgradFactor :
      (a * ε / Real.pi - t) / (ε * Real.pi) <
        2 * (a - 1) / Real.pi ^ 2 := by
    have heq : (a * ε / Real.pi - t) / (ε * Real.pi) =
        ((a * ε / Real.pi - t) / ε) / Real.pi := by
      field_simp [ne_of_gt hε, Real.pi_ne_zero]
    rw [heq]
    calc
      ((a * ε / Real.pi - t) / ε) / Real.pi <
          (2 * (a - 1) / Real.pi) / Real.pi :=
        div_lt_div_of_pos_right hvalueFactor Real.pi_pos
      _ = 2 * (a - 1) / Real.pi ^ 2 := by ring
  have hvalueClose :
      ‖costaPhysicalHoleRescaledBoundaryValue hHM ε hε α u ⟨q, hqfront⟩ -
        costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u (a • y)‖ ≤
          (2 * (a - 1) / Real.pi) * ‖u‖ := by
    exact hvalue.trans (mul_le_mul_of_nonneg_right hvalueFactor.le (norm_nonneg u))
  have hgradientClose :
      ‖costaPhysicalHoleRescaledBoundaryGradient hHM ε hε α u ⟨q, hqfront⟩ y -
        fderiv ℝ (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u)
          (a • y) y‖ ≤ (2 * (a - 1) / Real.pi ^ 2) * ‖u‖ := by
    exact hgradient.trans
      (mul_le_mul_of_nonneg_right hgradFactor.le (norm_nonneg u))
  exact ⟨t, ht, htouter, hclose, q, hqfront,
    ⟨⟨hvalue, hgradient⟩, ⟨hvalueClose, hgradientClose⟩, hqeq⟩⟩

end SteklovLean.Costa
