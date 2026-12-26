module

public import SteklovLean.Costa.RescaledMovingHoleJacobi

@[expose] public section

/-! The weighted Holder component of the actual Costa source, transported to
the article's moving-hole blow-up coordinates. -/
noncomputable section
set_option maxHeartbeats 5000000
namespace SteklovLean.Costa
open scoped Topology NNReal

abbrev CostaRescaledGradientCLM := ℂ →L[ℝ] ℝ
abbrev CostaRescaledHessianCLM := ℂ →L[ℝ] CostaRescaledGradientCLM

lemma costaRescaledHolderCancel (ε p a s r : ℝ)
    (hε : ε ≠ 0) (hp : p ≠ 0) (ha : ε ^ a ≠ 0) :
    (ε / p ^ 2) * ((s * (ε ^ a * r)) / (ε * ε ^ a)) =
      (s / p ^ 2) * r := by
  field_simp [hε, hp, ha]

/-- One derivative of the article affine blow-up, including the scalar
`ε⁻¹` in the rescaled readout. -/
def costaPhysicalHoleGradientRescale (ε : ℝ) (hε : 0 < ε) :
    CostaRescaledGradientCLM →L[ℝ] CostaRescaledGradientCLM := by
  let c : ℝ := ε / Real.pi
  let L : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
  let A : CostaRescaledGradientCLM →ₗ[ℝ] CostaRescaledGradientCLM := {
    toFun := fun D => ε⁻¹ • (D.comp L)
    map_add' := by
      intro D E
      ext z
      simp [ContinuousLinearMap.comp_apply]
    map_smul' := by
      intro a D
      ext z
      simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_smul]
      simp only [RingHom.id_apply]
      ring }
  have hL : ‖L‖ = c := by
    dsimp [L]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε Real.pi_pos)]
    simp [c]
  have hbound (D : CostaRescaledGradientCLM) : ‖A D‖ ≤ (1 / Real.pi) * ‖D‖ := by
    dsimp [A]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    calc
      ε⁻¹ * ‖D.comp L‖ ≤ ε⁻¹ * (‖D‖ * ‖L‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le D L) (by positivity)
      _ = ε⁻¹ * (‖D‖ * c) := by rw [hL]
      _ = (1 / Real.pi) * ‖D‖ := by
        dsimp [c]
        field_simp [ne_of_gt hε, Real.pi_ne_zero]
  exact A.mkContinuous (1 / Real.pi) hbound

lemma costaPhysicalHoleGradientRescale_apply (ε : ℝ) (hε : 0 < ε)
    (D : CostaRescaledGradientCLM) :
    costaPhysicalHoleGradientRescale ε hε D =
      ε⁻¹ • (D.comp ((ε / Real.pi) • ContinuousLinearMap.id ℝ ℂ)) := rfl

lemma costaPhysicalHoleGradientRescale_norm_le (ε : ℝ) (hε : 0 < ε) :
    ‖costaPhysicalHoleGradientRescale ε hε‖ ≤ 1 / Real.pi := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro D
  rw [costaPhysicalHoleGradientRescale_apply]
  let L : ℂ →L[ℝ] ℂ := (ε / Real.pi) • ContinuousLinearMap.id ℝ ℂ
  have hL : ‖L‖ = ε / Real.pi := by
    dsimp [L]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε Real.pi_pos)]
    simp
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
  calc
    ε⁻¹ * ‖D.comp L‖ ≤ ε⁻¹ * (‖D‖ * ‖L‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le D L) (by positivity)
    _ = ε⁻¹ * (‖D‖ * (ε / Real.pi)) := by rw [hL]
    _ = (1 / Real.pi) * ‖D‖ := by
      field_simp [ne_of_gt hε, Real.pi_ne_zero]

/-- Two derivatives of the blow-up, acting on an actual source Hessian. Its
operator norm is at most `ε/π²`. -/
def costaPhysicalHoleHessianRescale (ε : ℝ) (hε : 0 < ε) :
    CostaRescaledHessianCLM →L[ℝ] CostaRescaledHessianCLM := by
  let c : ℝ := ε / Real.pi
  let L : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
  let T := costaPhysicalHoleGradientRescale ε hε
  let A : CostaRescaledHessianCLM →ₗ[ℝ] CostaRescaledHessianCLM := {
    toFun := fun H => T.comp (H.comp L)
    map_add' := by
      intro H K
      ext v z
      simp [ContinuousLinearMap.comp_apply]
    map_smul' := by
      intro a H
      ext v z
      simp only [ContinuousLinearMap.comp_apply, smul_apply]
      rw [map_smul]
      rfl }
  have hbound (H : CostaRescaledHessianCLM) :
      ‖A H‖ ≤ (ε / Real.pi ^ 2) * ‖H‖ := by
    dsimp [A]
    have hL : ‖L‖ = c := by
      dsimp [L]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε Real.pi_pos)]
      simp [c]
    calc
      ‖T.comp (H.comp L)‖ ≤ ‖T‖ * ‖H.comp L‖ :=
        ContinuousLinearMap.opNorm_comp_le T (H.comp L)
      _ ≤ (1 / Real.pi) * (‖H‖ * ‖L‖) :=
        mul_le_mul (costaPhysicalHoleGradientRescale_norm_le ε hε)
          (ContinuousLinearMap.opNorm_comp_le H L) (norm_nonneg (H.comp L)) (by positivity)
      _ = (ε / Real.pi ^ 2) * ‖H‖ := by
        rw [hL]
        dsimp [c]
        field_simp [Real.pi_ne_zero]
  exact LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := CostaRescaledHessianCLM) (F := CostaRescaledHessianCLM)
    A (ε / Real.pi ^ 2) hbound

lemma costaPhysicalHoleHessianRescale_apply (ε : ℝ) (hε : 0 < ε)
    (H : CostaRescaledHessianCLM) :
    costaPhysicalHoleHessianRescale ε hε H =
      (costaPhysicalHoleGradientRescale ε hε).comp
        (H.comp ((ε / Real.pi) • ContinuousLinearMap.id ℝ ℂ)) := rfl

lemma costaPhysicalHoleHessianRescale_norm_le (ε : ℝ) (hε : 0 < ε)
    (H : CostaRescaledHessianCLM) :
    ‖costaPhysicalHoleHessianRescale ε hε H‖ ≤ (ε / Real.pi ^ 2) * ‖H‖ := by
  rw [costaPhysicalHoleHessianRescale_apply]
  let L : ℂ →L[ℝ] ℂ := (ε / Real.pi) • ContinuousLinearMap.id ℝ ℂ
  have hL : ‖L‖ = ε / Real.pi := by
    dsimp [L]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε Real.pi_pos)]
    simp
  calc
    ‖(costaPhysicalHoleGradientRescale ε hε).comp (H.comp L)‖ ≤
        ‖costaPhysicalHoleGradientRescale ε hε‖ * ‖H.comp L‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 / Real.pi) * (‖H‖ * ‖L‖) :=
      mul_le_mul (costaPhysicalHoleGradientRescale_norm_le ε hε)
        (ContinuousLinearMap.opNorm_comp_le H L) (norm_nonneg (H.comp L)) (by positivity)
    _ = (ε / Real.pi ^ 2) * ‖H‖ := by
      rw [hL]
      field_simp [Real.pi_ne_zero]

/-- Exact second derivative formula for the actual open-lift article
readout. The only input is the derivative compatibility built into the
weighted source; the asserted point must lie in its moving interior. -/
theorem costaPhysicalHoleRescaledJacobiReadout_second_fderiv_eq
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (y : ℂ)
    (hy : omega + (ε / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε) :
    fderiv ℝ (fun z => fderiv ℝ
      (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u) z) y =
      costaPhysicalHoleHessianRescale ε hε
        (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
          (costaPhysicalHoleInteriorReading ε ⟨
            omega + (ε / Real.pi) • y, hy⟩)) := by
  let S := costaPhysicalHoleInteriorLift ε
  let c : ℝ := ε / Real.pi
  let A : ℂ → ℂ := fun z => omega + c • z
  let L : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
  let x : ℂ := A y
  let qS : S := ⟨x, by simpa [x, A, c] using hy⟩
  let q : CostaPhysicalHoleCarrier ε := costaPhysicalHoleInteriorReading ε qS
  let F : ℂ → ℝ := openLiftReading S (costaPhysicalHoleInteriorReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
  let G : ℂ → CostaRescaledGradientCLM :=
    openLiftReading S (costaPhysicalHoleInteriorReading ε) u.val.2.1
  let H : C(CostaPhysicalHoleCarrier ε, CostaRescaledHessianCLM) :=
    scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
  let T := costaPhysicalHoleGradientRescale ε hε
  have hGderiv : HasFDerivAt G (H q) x := by
    dsimp [G, H, x, A, S]
    exact weightedOpenC2Graph_second_derivative α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) u qS
  have hSopen : IsOpen S := costaPhysicalHoleInteriorLift_isOpen ε
  have heq : fderiv ℝ F =ᶠ[𝓝 x] G := by
    filter_upwards [hSopen.mem_nhds qS.property] with z hz
    have hqz : fderiv ℝ F z = u.val.2.1 (costaPhysicalHoleInteriorReading ε ⟨z, hz⟩) := by
      dsimp [F, S]
      exact (weightedOpenC2Graph_first_derivative α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε) u ⟨z, hz⟩).fderiv
    rw [hqz]
    exact (openLiftReading_mem S (costaPhysicalHoleInteriorReading ε) u.val.2.1
      ⟨z, hz⟩).symm
  have hFderivFderiv : HasFDerivAt (fderiv ℝ F) (H q) x :=
    hGderiv.congr_of_eventuallyEq heq
  have hA (z : ℂ) : HasFDerivAt A L z := by
    have hlin : HasFDerivAt (fun z : ℂ => c • z) L z := L.hasFDerivAt
    simpa [A] using hlin.const_add omega
  have hcomp := hFderivFderiv.comp y (hA y)
  have hTcomp : HasFDerivAt (fun z => T (fderiv ℝ F (A z)))
      (T.comp ((H q).comp L)) y := T.hasFDerivAt.comp y hcomp
  have hRdef : costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u =
      fun z => ε⁻¹ * F (A z) := by
    funext z
    rfl
  have hlocal : fderiv ℝ (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u) =ᶠ[𝓝 y]
      fun z => T (fderiv ℝ F (A z)) := by
    have hpre : IsOpen (A ⁻¹' S) := hSopen.preimage (by
      dsimp [A]
      fun_prop)
    filter_upwards [hpre.mem_nhds (by
      change A y ∈ S
      exact qS.property)] with z hz
    let qzS : S := ⟨A z, hz⟩
    let qz : CostaPhysicalHoleCarrier ε := costaPhysicalHoleInteriorReading ε qzS
    have hFz : HasFDerivAt F (u.val.2.1 qz) (A z) := by
      dsimp [F, S]
      exact weightedOpenC2Graph_first_derivative α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε) u qzS
    have hscaled := (hFz.comp z (hA z)).const_mul (ε⁻¹)
    have hreadout : HasFDerivAt (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u)
        (T (u.val.2.1 qz)) z := by
      rw [hRdef]
      rw [show T (u.val.2.1 qz) = ε⁻¹ • ((u.val.2.1 qz).comp L) from
        costaPhysicalHoleGradientRescale_apply ε hε (u.val.2.1 qz)]
      exact hscaled
    rw [hreadout.fderiv, hFz.fderiv]
  have hsecond := hTcomp.congr_of_eventuallyEq hlocal
  have hsecondEq : fderiv ℝ (fun z => fderiv ℝ
      (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u) z) y =
      T.comp ((H q).comp L) := hsecond.fderiv
  change fderiv ℝ (fun z => fderiv ℝ
    (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u) z) y = _
  rw [hsecondEq]
  rw [costaPhysicalHoleHessianRescale_apply]

/-- The X norm's actual local Holder quotient gives a uniform Holder
estimate for the rescaled Hessian at close blow-up points. The hypotheses
retain the two moving-interior memberships and the physical scale regime;
the `1/8` threshold is exactly the article ball radius `ϑ/(8π)` after using
`ϑ ≥ ε` and the flat quotient metric. -/
theorem costaPhysicalHoleRescaledJacobiReadout_hessian_holder_close
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (y z : ℂ)
    (hy : omega + (ε / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε)
    (hz : omega + (ε / Real.pi) • z ∈ costaPhysicalHoleInteriorLift ε)
    (hclose : ‖y-z‖ < 1/8) :
    ‖fderiv ℝ (fun t => fderiv ℝ
        (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u) t) y -
      fderiv ℝ (fun t => fderiv ℝ
        (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u) t) z‖ ≤
      (‖u‖ / Real.pi ^ 2) * (‖y-z‖ / Real.pi) ^ (α : ℝ) := by
  by_cases hyz : y = z
  · subst z
    have hzero :
        ‖fderiv ℝ (fun t => fderiv ℝ
            (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u) t) y -
          fderiv ℝ (fun t => fderiv ℝ
            (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u) t) y‖ = 0 :=
      by
        rw [sub_self]
        exact ContinuousLinearMap.opNorm_zero
    have hR : 0 ≤ (‖u‖ / Real.pi ^ 2) * (‖y-y‖ / Real.pi) ^ (α : ℝ) :=
      mul_nonneg (div_nonneg (norm_nonneg u) (sq_nonneg Real.pi))
        (Real.rpow_nonneg
          (div_nonneg (norm_nonneg (y-y)) Real.pi_pos.le) (α : ℝ))
    rw [hzero]
    exact hR
  let S := costaPhysicalHoleInteriorLift ε
  let c : ℝ := ε / Real.pi
  let A : ℂ → ℂ := fun t => omega + c • t
  let qyS : S := ⟨A y, by simpa [A, c] using hy⟩
  let qzS : S := ⟨A z, by simpa [A, c] using hz⟩
  let qy : CostaPhysicalHoleCarrier ε := costaPhysicalHoleInteriorReading ε qyS
  let qz : CostaPhysicalHoleCarrier ε := costaPhysicalHoleInteriorReading ε qzS
  let w : ℝ := costaPhysicalHoleWeight hHM ε qy
  let H : C(CostaPhysicalHoleCarrier ε, CostaRescaledHessianCLM) :=
    scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
  let β : ℝ := 1 + (α : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hr : 0 < ‖y-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
  have hA_diff : A y - A z = c • (y-z) := by
    dsimp [A]
    ring
  have hcoverdist : ‖A y-A z‖ = c * ‖y-z‖ := by
    rw [hA_diff, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hscaleBound : costaArticleScaleRadius hHM ≤ Real.pi / 192 := by
    calc
      costaArticleScaleRadius hHM ≤ costaSaddleScaleRho := costaArticleScaleRadius_le hHM
      _ = Real.pi * costaSaddleScaleRadius / 24 := rfl
      _ ≤ Real.pi * (1 / 8) / 24 := by
        apply div_le_div_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left costaSaddleScaleRadius_le Real.pi_pos.le
        · norm_num
      _ = Real.pi / 192 := by ring
  have hεBound : ε ≤ Real.pi / 192 := (le_of_lt hεscale).trans hscaleBound
  have hcoverSmall : ‖A y-A z‖ ≤ 1/2 := by
    rw [hcoverdist]
    calc
      c * ‖y-z‖ ≤ c * (1/8) := (mul_lt_mul_of_pos_left hclose hc).le
      _ = ε / (8 * Real.pi) := by dsimp [c]; ring
      _ ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 8 * Real.pi)).2 (by nlinarith)
  have hdist : dist qy qz = c * ‖y-z‖ := by
    change dist (costaTorusProjection (A y)) (costaTorusProjection (A z)) = _
    rw [costaTorusProjection_dist_eq_of_norm_sub_le hcoverSmall, dist_eq_norm, hA_diff,
      norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hdistpos : 0 < dist qy qz := by rw [hdist]; exact mul_pos hc hr
  have hneq : qy ≠ qz := by
    intro he
    exact (ne_of_gt hdistpos) (by simpa [he])
  have hwpos : 0 < w := by
    dsimp [w]
    exact costaPhysicalHoleWeight_pos hHM ε hε qy
  have hwlower : ε ≤ w := by
    dsimp [w]
    exact costaPhysicalHoleWeight_lower_bound hHM ε hεscale qy
  have hdistRho : c * ‖y-z‖ < ε / (8 * Real.pi) := by
    calc
      c * ‖y-z‖ < c * (1/8) := mul_lt_mul_of_pos_left hclose hc
      _ = ε / (8 * Real.pi) := by dsimp [c]; ring
  let p : LocalWeightedHolderPairs (CostaPhysicalHoleCarrier ε)
      (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi)) :=
    ⟨(qy, (qy, qz)), ⟨hneq, by
      constructor
      · have hradius : 0 < costaPhysicalHoleWeight hHM ε qy / (8 * Real.pi) :=
          div_pos hwpos (by positivity)
        simpa using hradius
      · rw [dist_comm, hdist]
        exact hdistRho.trans_le
          (div_le_div_of_nonneg_right hwlower (by positivity))⟩⟩
  have hsource := (weightedOpenC2Graph_norm_iff α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) S (costaPhysicalHoleInteriorReading ε) u
    ‖u‖ (norm_nonneg u)).1 le_rfl
  have hholder : ‖localWeightedHolderDifference α
      (fun q => costaPhysicalHoleWeight hHM ε q ^ β)
      (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi)) H p‖ ≤ ‖u‖ := by
    simpa only [β] using hsource.2.2.2 p
  have hquot : ‖localWeightedHolderDifference α
      (fun q => costaPhysicalHoleWeight hHM ε q ^ β)
      (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi)) H p‖ =
      w ^ β * ‖H qy-H qz‖ / dist qy qz ^ (α : ℝ) := by
    simpa [p, w, β] using localWeightedHolderDifference_norm α
      (fun q => costaPhysicalHoleWeight hHM ε q ^ β)
      (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))
      (by
        intro q
        exact Real.rpow_nonneg
          (costaPhysicalHoleWeight_pos hHM ε hε q).le β) H p
  have hdiv : w ^ β * ‖H qy-H qz‖ / dist qy qz ^ (α : ℝ) ≤ ‖u‖ := by
    rw [← hquot]
    exact hholder
  have hdPowpos : 0 < dist qy qz ^ (α : ℝ) := Real.rpow_pos_of_pos hdistpos _
  have hweighted : w ^ β * ‖H qy-H qz‖ ≤ ‖u‖ * dist qy qz ^ (α : ℝ) :=
    (div_le_iff₀ hdPowpos).mp hdiv
  have hεPow : 0 < ε ^ β := Real.rpow_pos_of_pos hε β
  have hbasepow : ε ^ β ≤ w ^ β :=
    Real.rpow_le_rpow hε.le hwlower (by dsimp [β]; positivity)
  have hweightedε : ε ^ β * ‖H qy-H qz‖ ≤ ‖u‖ * dist qy qz ^ (α : ℝ) := by
    calc
      ε ^ β * ‖H qy-H qz‖ ≤ w ^ β * ‖H qy-H qz‖ :=
        mul_le_mul_of_nonneg_right hbasepow (norm_nonneg (H qy-H qz))
      _ ≤ ‖u‖ * dist qy qz ^ (α : ℝ) := hweighted
  have hHdiff : ‖H qy-H qz‖ ≤
      (‖u‖ * dist qy qz ^ (α : ℝ)) / (ε ^ β) := by
    apply (le_div_iff₀ hεPow).2
    simpa only [mul_comm (‖H qy-H qz‖) (ε ^ β)] using hweightedε
  have hdistPow : dist qy qz ^ (α : ℝ) =
      ε ^ (α : ℝ) * (‖y-z‖ / Real.pi) ^ (α : ℝ) := by
    rw [hdist]
    have hprod : c * ‖y-z‖ = ε * (‖y-z‖ / Real.pi) := by dsimp [c]; ring
    rw [hprod, Real.mul_rpow hε.le (div_nonneg (norm_nonneg _) Real.pi_pos.le)]
  have hpowadd : ε ^ β = ε * ε ^ (α : ℝ) := by
    dsimp [β]
    rw [Real.rpow_add hε, Real.rpow_one]
  have hyEq := costaPhysicalHoleRescaledJacobiReadout_second_fderiv_eq
    hHM ε hε α u y hy
  have hzEq := costaPhysicalHoleRescaledJacobiReadout_second_fderiv_eq
    hHM ε hε α u z hz
  rw [hyEq, hzEq]
  change ‖costaPhysicalHoleHessianRescale ε hε (H qy) -
      costaPhysicalHoleHessianRescale ε hε (H qz)‖ ≤ _
  have hmap : costaPhysicalHoleHessianRescale ε hε (H qy-H qz) =
      costaPhysicalHoleHessianRescale ε hε (H qy) -
        costaPhysicalHoleHessianRescale ε hε (H qz) :=
    map_sub (costaPhysicalHoleHessianRescale ε hε) (H qy) (H qz)
  calc
    ‖costaPhysicalHoleHessianRescale ε hε (H qy) -
        costaPhysicalHoleHessianRescale ε hε (H qz)‖ =
      ‖costaPhysicalHoleHessianRescale ε hε (H qy-H qz)‖ := by rw [← hmap]
    _ ≤
        (ε / Real.pi ^ 2) * ‖H qy-H qz‖ :=
      costaPhysicalHoleHessianRescale_norm_le ε hε (H qy-H qz)
    _ ≤ (ε / Real.pi ^ 2) *
        ((‖u‖ * dist qy qz ^ (α : ℝ)) / (ε ^ β)) :=
      mul_le_mul_of_nonneg_left hHdiff (by positivity)
    _ = (‖u‖ / Real.pi ^ 2) * (‖y-z‖ / Real.pi) ^ (α : ℝ) := by
      rw [hdistPow, hpowadd]
      exact costaRescaledHolderCancel ε Real.pi (α : ℝ) ‖u‖
        ((‖y-z‖ / Real.pi) ^ (α : ℝ)) (ne_of_gt hε) Real.pi_ne_zero
        (ne_of_gt (Real.rpow_pos_of_pos hε (α : ℝ)))

end SteklovLean.Costa
