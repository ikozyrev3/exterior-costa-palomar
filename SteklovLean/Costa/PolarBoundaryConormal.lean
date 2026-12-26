module

public import SteklovLean.Costa.PhysicalHoleRadialBoundarySpeed

@[expose] public section

/-! Exact conormal formula for a regular polar level curve. -/
noncomputable section
namespace SteklovLean.Costa

open Set
open scoped ContDiff InnerProductSpace Manifold Topology Bundle
set_option linter.style.haveILetI false

/-- A nonzero level covector with positive radial derivative and tangent
`a d + r i d` has outward unit normal given by the rotated polar tangent.
The positivity fixes the orientation and `r > 0` keeps the radial chart
regular. -/
lemma complexCovectorUnitOutward_eq_polar_tangent
    (B : ℂ →L[ℝ] ℝ) (d : ℂ) (a r : ℝ)
    (hd : ‖d‖ = 1) (hr : 0 < r)
    (htangent : B (a • d + r • (Complex.I * d)) = 0)
    (hradial : 0 < B d) :
    complexCovectorUnitOutward B =
      ‖a • d + r • (Complex.I * d)‖⁻¹ •
        (Complex.I * (a • d + r • (Complex.I * d))) := by
  let G := complexCovectorGradientVector B
  let w := a • d + r • (Complex.I * d)
  let u := B d
  have hu : 0 < u := hradial
  have hBne : B ≠ 0 := by
    intro h
    have : B d = 0 := by rw [h]; simp
    linarith
  rcases d with ⟨x, y⟩
  have hunit : x ^ 2 + y ^ 2 = 1 := by
    calc
      x ^ 2 + y ^ 2 = Complex.normSq (⟨x, y⟩ : ℂ) := by
        simp [Complex.normSq_apply]
        ring
      _ = ‖(⟨x, y⟩ : ℂ)‖ ^ 2 := by rw [Complex.sq_norm]
      _ = 1 := by rw [hd]; norm_num
  have huFormula : u = B 1 * x + B Complex.I * y := by
    simpa [u, mul_comm, mul_left_comm, mul_assoc] using
      complexCovector_apply_re_im B ⟨x, y⟩
  have hvFormula : B (Complex.I * (⟨x, y⟩ : ℂ)) =
      B 1 * (-y) + B Complex.I * x := by
    rw [complexCovector_apply_re_im]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have htangent' : a * u + r * B (Complex.I * (⟨x, y⟩ : ℂ)) = 0 := by
    calc
      a * u + r * B (Complex.I * (⟨x, y⟩ : ℂ)) =
          B (a • (⟨x, y⟩ : ℂ) + r • (Complex.I * (⟨x, y⟩ : ℂ))) := by
            simp only [u, map_add, map_smul, smul_eq_mul]
      _ = 0 := htangent
  have hunit' : x ^ 2 + y ^ 2 - 1 = 0 := by linarith [hunit]
  have hcoordReIdentity :
      u * (r * x + a * y) - r * B 1 =
        y * (a * u + r * B (Complex.I * (⟨x, y⟩ : ℂ))) +
          r * B 1 * (x ^ 2 + y ^ 2 - 1) := by
    rw [huFormula, hvFormula]
    ring
  have hcoordImIdentity :
      u * (r * y - a * x) - r * B Complex.I =
        -x * (a * u + r * B (Complex.I * (⟨x, y⟩ : ℂ))) +
          r * B Complex.I * (x ^ 2 + y ^ 2 - 1) := by
    rw [huFormula, hvFormula]
    ring
  have hcoordRe : r * B 1 = u * (r * x + a * y) := by
    rw [hunit', htangent'] at hcoordReIdentity
    linarith
  have hcoordIm : r * B Complex.I = u * (r * y - a * x) := by
    rw [hunit', htangent'] at hcoordImIdentity
    linarith
  have hGcoord : r • G = u • (r • (⟨x, y⟩ : ℂ) - a • (Complex.I * ⟨x, y⟩)) := by
    apply Complex.ext <;>
      simp [G, complexCovectorGradientVector, Complex.mul_re, Complex.mul_im,
        hcoordRe, hcoordIm]
  have hV : r • (⟨x, y⟩ : ℂ) - a • (Complex.I * ⟨x, y⟩) = -Complex.I * w := by
    apply Complex.ext <;>
      simp [w, Complex.mul_re, Complex.mul_im] <;> ring
  have hGne : G ≠ 0 := by
    intro h
    have : B (⟨x, y⟩ : ℂ) = 0 := by
      rw [complexCovectorGradientVector_apply]
      simp [G, h]
    linarith
  have hWnorm : 0 < ‖w‖ := by
    have hnorm := congrArg norm hGcoord
    have hnorm' : r * ‖G‖ = u * ‖r • (⟨x, y⟩ : ℂ) - a • (Complex.I * ⟨x, y⟩)‖ := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hu] using hnorm
    rw [hV] at hnorm'
    have hnorm'' : r * ‖G‖ = u * ‖w‖ := by
      simpa [norm_mul] using hnorm'
    have hGpos : 0 < ‖G‖ := norm_pos_iff.mpr hGne
    nlinarith
  have hnormG : r * ‖G‖ = u * ‖w‖ := by
    have hnorm := congrArg norm hGcoord
    have hnorm' : r * ‖G‖ = u * ‖r • (⟨x, y⟩ : ℂ) - a • (Complex.I * ⟨x, y⟩)‖ := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hu] using hnorm
    rw [hV] at hnorm'
    simpa [norm_mul] using hnorm'
  have hGform : G = (u / r) • (-Complex.I * w) := by
    calc
      G = r⁻¹ • (r • G) := by
        rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      _ = r⁻¹ • (u • (r • (⟨x, y⟩ : ℂ) - a • (Complex.I * ⟨x, y⟩))) := by
        rw [hGcoord]
      _ = (u / r) • (-Complex.I * w) := by
        rw [hV]
        simp [div_eq_mul_inv, mul_assoc, mul_comm]
        ring
  rw [complexCovectorUnitOutward_eq_neg_gradient]
  have hnormGpos : 0 < ‖G‖ := norm_pos_iff.mpr hGne
  have hcoeff : ‖G‖⁻¹ * (u / r) = ‖w‖⁻¹ := by
    field_simp [hr.ne', hnormGpos.ne', hWnorm.ne']
    nlinarith [hnormG]
  calc
    (-‖G‖⁻¹ : ℝ) • G =
        (‖G‖⁻¹ * (u / r)) • (Complex.I * w) := by
          rw [hGform]
          simp [div_eq_mul_inv, mul_assoc, mul_comm]
    _ = ‖w‖⁻¹ • (Complex.I * w) := by rw [hcoeff]

/-- The exact derivative of a smooth Costa polar lift. -/
lemma costaPolarRadialLift_deriv
    (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (θ : ℝ) :
    deriv (fun s : ℝ => omega + ρ s • costaPolarUnitDirection s) θ =
      deriv ρ θ • costaPolarUnitDirection θ +
        ρ θ • (Complex.I * costaPolarUnitDirection θ) := by
  let d : ℝ → ℂ := costaPolarUnitDirection
  let curve : ℝ → ℂ := fun s => omega + ρ s • d s
  have hdEq : d = saddleUnitCircleDirection (1 : ℂ) := by
    funext s
    simp [d, costaPolarUnitDirection, saddleUnitCircleDirection,
      Complex.real_smul]
  have hρderiv : HasDerivAt ρ (deriv ρ θ) θ :=
    (hρ.contDiffAt (x := θ)).differentiableAt (by norm_num) |>.hasDerivAt
  have hdderiv : HasDerivAt d (fderiv ℝ d θ 1) θ := by
    exact (costaPolarUnitDirection_contDiffAt θ).differentiableAt
      (by norm_num) |>.hasDerivAt
  have hcurveDeriv : HasDerivAt curve
      (ρ θ • fderiv ℝ d θ 1 + deriv ρ θ • d θ) θ := by
    convert HasDerivAt.const_add omega (hρderiv.smul hdderiv) using 1
  have hdAngular : fderiv ℝ d θ 1 = Complex.I * d θ := by
    rw [hdEq]
    rw [saddleUnitCircleDirection_fderiv_one]
    apply Complex.ext <;>
      simp [saddleUnitCircleDirection, Complex.real_smul,
        Complex.mul_re, Complex.mul_im]
  have hderiv : deriv curve θ =
      ρ θ • (Complex.I * d θ) + deriv ρ θ • d θ := by
    rw [hcurveDeriv.deriv, hdAngular]
  simpa [curve, d, add_comm] using hderiv

/-- Along the actual physical-hole polar frontier, the flat outward conormal
is the rotated unit polar tangent. The orientation follows from the genuine
positive radial derivative of the Costa immersion norm. -/
theorem costaPhysicalHoleBoundary_globalPolarRadius_outwardNormal_formula
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, ∃ hε₀atlas : ε₀ ≤ costaBoundaryAtlasRadius hHM,
        0 < ε₀ ∧
        ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ hεsmall : ε < ε₀,
          let hεatlas : ε < costaBoundaryAtlasRadius hHM :=
            lt_of_lt_of_le hεsmall hε₀atlas
          letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
            costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
          letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
            costaPhysicalBoundary_isManifold hHM ε hε hεatlas
          ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
            (∀ θ : ℝ, radius (θ + 2 * Real.pi) = radius θ) ∧
            ∃ hfront : ∀ t : ℝ,
              costaTorusProjection
                (omega + radius t • costaPolarUnitDirection t) ∈
                  frontier (costaPhysicalHoleDomain ε),
              (∀ θ : ℝ,
                radius θ ∈ Ioo 0 costaEuclideanPositionSqRadialRadius ∧
                ‖costaEuclideanCover
                  (omega + radius θ • costaPolarUnitDirection θ)‖ = ε) ∧
              ∀ θ : ℝ,
                costaBoundaryFlatOutwardNormal ε
                  (costaPhysicalHoleFrontierCurve ε
                    (fun t => omega + radius t • costaPolarUnitDirection t)
                    hfront θ) =
                  ‖deriv (fun t => omega + radius t •
                    costaPolarUnitDirection t) θ‖⁻¹ •
                    (Complex.I * deriv (fun t => omega + radius t •
                      costaPolarUnitDirection t) θ) := by
  obtain ⟨ε₀, hε₀atlas, hε₀, hcurve⟩ :=
    costaPhysicalHoleBoundary_globalPolarRadius_speed_sq hHM
  refine ⟨ε₀, hε₀atlas, hε₀, ?_⟩
  intro ε hε hεsmall
  let hεatlas := lt_of_lt_of_le hεsmall hε₀atlas
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  obtain ⟨radius, hradius, hperiod, hfront, hspec⟩ :=
    hcurve ε hε hεsmall
  refine ⟨radius, hradius, hperiod, hfront, ?_, ?_⟩
  · intro θ
    have hroot := (hspec θ)
    exact ⟨hroot.1, hroot.2.2.1⟩
  · intro θ
    let z : ℝ → ℂ := fun t => omega + radius t • costaPolarUnitDirection t
    let q : CostaPhysicalHoleBoundary ε :=
      costaPhysicalHoleFrontierCurve ε z hfront θ
    have hq : costaTorusProjection (z θ) = q.val := rfl
    have hnorm : ‖costaEuclideanCover (z θ)‖ = ε := (hspec θ).2.2.1
    have hradpos : 0 < radius θ := (hspec θ).1.1
    have hRrad : radius θ < costaEuclideanPositionSqRadialRadius :=
      (hspec θ).1.2
    have hdist : ‖z θ - omega‖ = radius θ := by
      simp [z, Real.norm_eq_abs, abs_of_pos hradpos,
        costaPolarUnitDirection_norm]
    have hzball : z θ ∈ Metric.ball omega costaEuclideanPositionSqRadialRadius := by
      rw [Metric.mem_ball, dist_eq_norm, hdist]
      exact hRrad
    have hradialData :=
      (costaEuclideanPositionSq_exists_radial_regular_radius).choose_spec.2
        (z θ) hzball
    have hreg : z θ ∈ costaRegularParameters := hradialData.1
    have hzne : z θ ≠ omega := by
      intro hz
      have : ‖z θ - omega‖ = 0 := by rw [hz, sub_self, norm_zero]
      rw [hdist] at this
      linarith
    have hPpositive :
        0 < fderiv ℝ (fun w : ℂ => ‖costaEuclideanCover w‖ ^ 2)
          (z θ) (z θ - omega) := hradialData.2 hzne
    have hcoverne : costaEuclideanCover (z θ) ≠ 0 := by
      intro hzero
      have : ‖costaEuclideanCover (z θ)‖ = 0 := by rw [hzero, norm_zero]
      rw [hnorm] at this
      linarith
    let F : ℂ → ℝ := fun w => ‖costaEuclideanCover w‖
    let B : ℂ →L[ℝ] ℝ := fderiv ℝ F (z θ)
    have hFexplicit := hasFDerivAt_norm_comp
      (hasFDerivAt_costaEuclideanCover hreg) hcoverne
    have hBeq : B =
        (‖costaEuclideanCover (z θ)‖)⁻¹ •
          (innerSL ℝ (costaEuclideanCover (z θ))).comp
            (costaEuclideanDifferential (z θ)) := by
      dsimp [B, F]
      exact hFexplicit.fderiv
    have hFderiv : HasFDerivAt F B (z θ) := by
      rw [hBeq]
      exact hFexplicit
    have hPderiv := hasFDerivAt_costaEuclideanPositionSq hreg
    have hPformula :
        fderiv ℝ (fun w : ℂ => ‖costaEuclideanCover w‖ ^ 2)
            (z θ) (costaPolarUnitDirection θ) =
          2 * inner ℝ (costaEuclideanCover (z θ))
            (costaEuclideanDifferential (z θ)
              (costaPolarUnitDirection θ)) := by
      rw [hPderiv.fderiv]
      simp
    have hBformula : B (costaPolarUnitDirection θ) =
        (‖costaEuclideanCover (z θ)‖)⁻¹ *
          inner ℝ (costaEuclideanCover (z θ))
            (costaEuclideanDifferential (z θ)
              (costaPolarUnitDirection θ)) := by
      rw [hBeq]
      simp [ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
    have hradialVector : z θ - omega =
        radius θ • costaPolarUnitDirection θ := by
      simp [z]
    have hPpositiveDir :
        0 < fderiv ℝ (fun w : ℂ => ‖costaEuclideanCover w‖ ^ 2)
          (z θ) (costaPolarUnitDirection θ) := by
      rw [hradialVector, map_smul, smul_eq_mul] at hPpositive
      exact (mul_pos_iff_of_pos_left hradpos).mp hPpositive
    have hBpositive : 0 < B (costaPolarUnitDirection θ) := by
      have hBformula' : B (costaPolarUnitDirection θ) =
          ε⁻¹ * inner ℝ (costaEuclideanCover (z θ))
            (costaEuclideanDifferential (z θ)
              (costaPolarUnitDirection θ)) := by
        simpa [hnorm] using hBformula
      have hinner : inner ℝ (costaEuclideanCover (z θ))
          (costaEuclideanDifferential (z θ)
            (costaPolarUnitDirection θ)) =
          ε * B (costaPolarUnitDirection θ) := by
        rw [hBformula']
        field_simp [hε.ne']
      have hPrel :
          fderiv ℝ (fun w : ℂ => ‖costaEuclideanCover w‖ ^ 2)
              (z θ) (costaPolarUnitDirection θ) =
            2 * ε * B (costaPolarUnitDirection θ) := by
        rw [hPformula, hinner]
        ring
      nlinarith [hPpositiveDir, hPrel]
    have hderivEq : deriv z θ =
        deriv radius θ • costaPolarUnitDirection θ +
          radius θ • (Complex.I * costaPolarUnitDirection θ) := by
      simpa [z] using costaPolarRadialLift_deriv radius hradius θ
    have hz : HasDerivAt z
        (deriv radius θ • costaPolarUnitDirection θ +
          radius θ • (Complex.I * costaPolarUnitDirection θ)) θ := by
      have hd : ContDiff ℝ ∞ costaPolarUnitDirection :=
        contDiff_iff_contDiffAt.mpr costaPolarUnitDirection_contDiffAt
      have hzdiff : ContDiff ℝ ∞ z := by
        dsimp [z]
        exact contDiff_const.add (hradius.smul hd)
      have h := (hzdiff.contDiffAt (x := θ)).differentiableAt (by norm_num) |>.hasDerivAt
      rw [hderivEq] at h
      exact h
    have hlevel : ∀ t : ℝ, F (z t) = ε := by
      intro t
      exact (hspec t).2.2.1
    have hconstant : (fun t : ℝ => F (z t)) = fun _ => ε := by
      funext t
      exact hlevel t
    have htangent :
        B (deriv radius θ • costaPolarUnitDirection θ +
          radius θ • (Complex.I * costaPolarUnitDirection θ)) = 0 := by
      have hcomp := hFderiv.comp_hasDerivAt θ hz
      have hzero : deriv (fun t : ℝ => F (z t)) θ = 0 := by
        rw [hconstant]
        simp
      have hval := hcomp.deriv
      simpa only [Function.comp_def, hzero] using hval.symm
    have hpolar := complexCovectorUnitOutward_eq_polar_tangent
      B (costaPolarUnitDirection θ) (deriv radius θ) (radius θ)
      (costaPolarUnitDirection_norm θ) hradpos htangent hBpositive
    have hposition := costaPhysicalBoundary_flatOutwardNormal_eq_positionNorm
      hHM ε hε hεatlas q (z θ) hq
    rw [hposition]
    have hpolar' : complexCovectorUnitOutward (fderiv ℝ F (z θ)) =
        ‖deriv radius θ • costaPolarUnitDirection θ +
          radius θ • (Complex.I * costaPolarUnitDirection θ)‖⁻¹ •
          (Complex.I * (deriv radius θ • costaPolarUnitDirection θ +
            radius θ • (Complex.I * costaPolarUnitDirection θ))) := by
      simpa only [B] using hpolar
    calc
      complexCovectorUnitOutward (fderiv ℝ F (z θ)) =
          ‖deriv radius θ • costaPolarUnitDirection θ +
            radius θ • (Complex.I * costaPolarUnitDirection θ)‖⁻¹ •
            (Complex.I * (deriv radius θ • costaPolarUnitDirection θ +
              radius θ • (Complex.I * costaPolarUnitDirection θ))) := hpolar'
      _ = ‖deriv z θ‖⁻¹ • (Complex.I * deriv z θ) := by rw [hderivEq]

end SteklovLean.Costa
