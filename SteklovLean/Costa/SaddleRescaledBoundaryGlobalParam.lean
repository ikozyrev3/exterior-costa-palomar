module

public import SteklovLean.Costa.PhysicalBoundaryAngleDerivatives

@[expose] public section

/-! A global smooth radial parametrization of the actual rescaled graph-sphere
level in horizontal graph coordinates. -/

noncomputable section
namespace SteklovLean.Costa

open Filter Set
open scoped Topology ContDiff RealInnerProductSpace

/-- The unique actual radial intersection of the rescaled graph with the unit
sphere in the direction obtained by rotating a fixed unit vector. -/
theorem saddleRescaledSphereLevel_exists_global_smooth_radial_parameter :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          ∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
      ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                  saddleGraphHeight
                    (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 := by
  obtain ⟨εu, hεu, hunique⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  obtain ⟨K, hK, εlocal, hεlocal, hlocal⟩ :=
    saddleRescaledSphereLevel_smooth_local_radial_parameter
  let ε₀ := min εu εlocal
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεu hεlocal
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεu' : ε < εu := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεlocal' : ε < εlocal := lt_of_lt_of_le hεsmall (min_le_right _ _)
  let γ : ℝ → ℂ := saddleUnitCircleDirection y
  have hγnorm (t : ℝ) : ‖γ t‖ = 1 := by
    exact saddleUnitCircleDirection_norm hy t
  let rootExists : ∀ z : ℂ, ‖z‖ = 1 → ∃! r : ℝ,
      r ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (r • z) ∈ saddleHorizontalChart.target ∧
          ‖ε • (r • z)‖ ^ 2 + saddleGraphHeight (ε • (r • z)) ^ 2 = ε ^ 2 :=
    fun z hz => hunique ε hε hεu' z hz
  let rootAt : ∀ z : ℂ, ‖z‖ = 1 → ℝ := fun z hz => Classical.choose (rootExists z hz)
  have rootAt_spec (z : ℂ) (hz : ‖z‖ = 1) :
      rootAt z hz ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (rootAt z hz • z) ∈ saddleHorizontalChart.target ∧
          ‖ε • (rootAt z hz • z)‖ ^ 2 +
            saddleGraphHeight (ε • (rootAt z hz • z)) ^ 2 = ε ^ 2 :=
    (Classical.choose_spec (rootExists z hz)).1
  let radius : ℝ → ℝ := fun t => rootAt (γ t) (hγnorm t)
  have radius_spec (t : ℝ) :
      radius t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radius t • γ t) ∈ saddleHorizontalChart.target ∧
          ‖ε • (radius t • γ t)‖ ^ 2 +
            saddleGraphHeight (ε • (radius t • γ t)) ^ 2 = ε ^ 2 := by
    exact rootAt_spec (γ t) (hγnorm t)
  have hγsmooth (t : ℝ) : ContDiffAt ℝ ∞ γ t := by
    have hcos : ContDiffAt ℝ ∞ Real.cos t := Real.contDiff_cos.contDiffAt
    have hsin : ContDiffAt ℝ ∞ Real.sin t := Real.contDiff_sin.contDiffAt
    change ContDiffAt ℝ ∞
      (fun s : ℝ ↦ Real.cos s • y + Real.sin s • ((Complex.I : ℂ) • y)) t
    exact (hcos.smul contDiffAt_const).add (hsin.smul contDiffAt_const)
  have hradiusAt (t₀ : ℝ) : ContDiffAt ℝ ∞ radius t₀ := by
    have hcross := radius_spec t₀
    obtain ⟨ψ, hψroot, hψsmooth, _hlevelAt, _hψlevel, hψnear,
        _hderiv, _htangent⟩ :=
      hlocal ε hε hεlocal' (γ t₀) (hγnorm t₀)
        (radius t₀) hcross.1 hcross.2.1 hcross.2.2
    have hψnearT : ∀ᶠ t in 𝓝 t₀,
        ‖γ t‖ = 1 →
          (ψ (γ t) ∈ Ioo (1 / 2) (3 / 2) ∧
            ε • (ψ (γ t) • γ t) ∈ saddleHorizontalChart.target ∧
            ‖ε • (ψ (γ t) • γ t)‖ ^ 2 +
              saddleGraphHeight (ε • (ψ (γ t) • γ t)) ^ 2 = ε ^ 2 ∧
            ∀ s : ℝ, s ∈ Ioo (1 / 2) (3 / 2) →
              ε • (s • γ t) ∈ saddleHorizontalChart.target →
              ‖ε • (s • γ t)‖ ^ 2 +
                saddleGraphHeight (ε • (s • γ t)) ^ 2 = ε ^ 2 →
                  s = ψ (γ t)) := by
      exact (hγsmooth t₀).continuousAt hψnear
    have heq : (fun t ↦ radius t) =ᶠ[𝓝 t₀] (fun t ↦ ψ (γ t)) := by
      filter_upwards [hψnearT] with t ht
      have hroot := radius_spec t
      exact (ht (hγnorm t)).2.2.2 (radius t) hroot.1 hroot.2.1 hroot.2.2
    have hcomp : ContDiffAt ℝ ∞ (fun t ↦ ψ (γ t)) t₀ :=
      hψsmooth.comp t₀ (hγsmooth t₀)
    exact hcomp.congr_of_eventuallyEq heq
  have hradius : ContDiff ℝ ∞ radius :=
    contDiff_iff_contDiffAt.mpr hradiusAt
  refine ⟨radius, hradius, ?_, ?_⟩
  · intro t
    have hdir : γ (t + 2 * Real.pi) = γ t := by
      dsimp [γ, saddleUnitCircleDirection]
      rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
    simp [radius, hdir]
  · intro t
    simpa [γ] using radius_spec t

/-- The angular derivative of the unit-circle direction at every parameter. -/
lemma saddleUnitCircleDirection_fderiv_one (y : ℂ) (t : ℝ) :
    fderiv ℝ (saddleUnitCircleDirection y) t 1 =
      -Real.sin t • y + Real.cos t • ((Complex.I : ℂ) • y) := by
  let γ : ℝ → ℂ := saddleUnitCircleDirection y
  have hcos := (Real.hasDerivAt_cos t).smul_const y
  have hsin := (Real.hasDerivAt_sin t).smul_const ((Complex.I : ℂ) • y)
  have hγeq : γ = fun s : ℝ ↦ Real.cos s • y + Real.sin s • ((Complex.I : ℂ) • y) := by
    funext s
    rfl
  have hsumEq :
      (fun s : ℝ ↦ Real.cos s • y) +
          (fun s : ℝ ↦ Real.sin s • ((Complex.I : ℂ) • y)) =
        (fun s : ℝ ↦ Real.cos s • y + Real.sin s • ((Complex.I : ℂ) • y)) := by
    funext s
    rfl
  change deriv γ t = _
  rw [hγeq, ← hsumEq]
  exact (hcos.add hsin).deriv

/-- The angular velocity of the unit-circle direction is tangent to the unit
circle. -/
lemma saddleUnitCircleDirection_fderiv_one_inner_eq_zero
    {y : ℂ} (hy : ‖y‖ = 1) (t : ℝ) :
    inner ℝ (saddleUnitCircleDirection y t)
      (fderiv ℝ (saddleUnitCircleDirection y) t 1) = 0 := by
  let γ : ℝ → ℂ := saddleUnitCircleDirection y
  have hγnorm (s : ℝ) : ‖γ s‖ = 1 := by
    exact saddleUnitCircleDirection_norm hy s
  have hγsmooth (s : ℝ) : ContDiffAt ℝ 1 γ s := by
    have hcos : ContDiffAt ℝ 1 Real.cos s := Real.contDiff_cos.contDiffAt
    have hsin : ContDiffAt ℝ 1 Real.sin s := Real.contDiff_sin.contDiffAt
    change ContDiffAt ℝ 1
      (fun r : ℝ ↦ Real.cos r • y + Real.sin r • ((Complex.I : ℂ) • y)) s
    exact (hcos.smul contDiffAt_const).add (hsin.smul contDiffAt_const)
  have hcomp := fderiv_comp t
    (hasStrictFDerivAt_norm_sq (γ t)).differentiableAt
    ((hγsmooth t).differentiableAt (by norm_num))
  have hnormcomp :
      (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ γ = fun _ ↦ (1 : ℝ) := by
    funext s
    simp [hγnorm s]
  have hconstant' : fderiv ℝ ((fun z : ℂ ↦ ‖z‖ ^ 2) ∘ γ) t 1 = 0 := by
    rw [hnormcomp]
    simp
  have h := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hcomp
  simp only [ContinuousLinearMap.comp_apply, fderiv_norm_sq_apply,
    smul_apply, innerSL_apply_apply] at h
  rw [hconstant'] at h
  have ht := (smul_eq_zero.mp h.symm).resolve_left (by norm_num)
  simpa [γ] using ht

/-- The angular velocity of a unit-circle direction has unit norm. -/
lemma saddleUnitCircleDirection_fderiv_one_norm {y : ℂ} (hy : ‖y‖ = 1) (t : ℝ) :
    ‖fderiv ℝ (saddleUnitCircleDirection y) t 1‖ = 1 := by
  have hγnorm := saddleUnitCircleDirection_norm hy t
  have hform : fderiv ℝ (saddleUnitCircleDirection y) t 1 =
      (Complex.I : ℂ) * saddleUnitCircleDirection y t := by
    rw [saddleUnitCircleDirection_fderiv_one]
    change -Real.sin t • y + Real.cos t • ((Complex.I : ℂ) • y) =
      (Complex.I : ℂ) * ((Real.cos t : ℂ) * y +
        (Real.sin t : ℂ) * ((Complex.I : ℂ) * y))
    simp only [Complex.real_smul]
    have hI2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
    have hIY : (Complex.I : ℂ) * ((Complex.I : ℂ) * y) = -y := by
      calc
        (Complex.I : ℂ) * ((Complex.I : ℂ) * y) =
            ((Complex.I : ℂ) * Complex.I) * y := by rw [← mul_assoc]
        _ = -y := by rw [hI2]; simp
    have hcosI : (Real.cos t : ℂ) * ((Complex.I : ℂ) * y) =
        (Complex.I : ℂ) * ((Real.cos t : ℂ) * y) := by ring
    have hsinI : (Complex.I : ℂ) *
        ((Real.sin t : ℂ) * ((Complex.I : ℂ) * y)) =
          -(Real.sin t : ℂ) * y := by
      calc
        _ = (Real.sin t : ℂ) * ((Complex.I : ℂ) * ((Complex.I : ℂ) * y)) := by ring
        _ = (Real.sin t : ℂ) * (-y) := by rw [hIY]
        _ = -(Real.sin t : ℂ) * y := by ring
    calc
      _ = -(Real.sin t : ℂ) * y + (Real.cos t : ℂ) * ((Complex.I : ℂ) * y) := by
        simp only [smul_eq_mul]
        push_cast
        ring
      _ = (Complex.I : ℂ) * ((Real.cos t : ℂ) * y) +
          (Complex.I : ℂ) * ((Real.sin t : ℂ) * ((Complex.I : ℂ) * y)) := by
        rw [hcosI, hsinI]
        ring
      _ = _ := by rw [mul_add]
  rw [hform, norm_mul]
  simp [hγnorm]

set_option maxHeartbeats 1200000 in
/-- The global radial parameter of the actual rescaled graph-sphere boundary
is uniformly `O(ε²)` close to the unit circle in value and angular derivative.
The estimate is in the horizontal graph coordinates used to define the Costa
surface. -/
theorem saddleRescaledSphereLevel_global_radial_parameter_C1_estimates :
    ∃ Kvalue > 0, ∃ Kderiv > 0, ∃ ε₀ > 0,
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          ∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                  saddleGraphHeight
                    (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
              |radius t - 1| ≤ Kvalue * ε ^ 2 ∧
              |deriv radius t| ≤ Kderiv * ε ^ 2 := by
  obtain ⟨Kvalue, hKvalue, εvalue, hεvalue, hvalue⟩ :=
    saddleRescaledSphereLevel_radial_root_quadratic_error
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  obtain ⟨Klocal, hKlocal, εlocal, hεlocal, hlocal⟩ :=
    saddleRescaledSphereLevel_smooth_local_radial_parameter
  obtain ⟨εglobal, hεglobal, hglobal⟩ :=
    saddleRescaledSphereLevel_exists_global_smooth_radial_parameter
  let ε₀ := min (min εglobal εroot) (min εvalue εlocal)
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min (lt_min hεglobal hεroot) (lt_min hεvalue hεlocal)
  refine ⟨Kvalue, hKvalue, 4 * Klocal, by positivity, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεglobal' : ε < εglobal := lt_of_lt_of_le hεsmall
    (le_trans (min_le_left _ _) (min_le_left _ _))
  have hεroot' : ε < εroot := lt_of_lt_of_le hεsmall
    (le_trans (min_le_left _ _) (min_le_right _ _))
  have hεvalue' : ε < εvalue := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεlocal' : ε < εlocal := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨radius, hradius, hperiodic, hradiusSpec⟩ :=
    hglobal ε hε hεglobal' y hy
  let γ : ℝ → ℂ := saddleUnitCircleDirection y
  have hγnorm (t : ℝ) : ‖γ t‖ = 1 := saddleUnitCircleDirection_norm hy t
  have hγsmooth (t : ℝ) : ContDiffAt ℝ ∞ γ t := by
    have hcos : ContDiffAt ℝ ∞ Real.cos t := Real.contDiff_cos.contDiffAt
    have hsin : ContDiffAt ℝ ∞ Real.sin t := Real.contDiff_sin.contDiffAt
    change ContDiffAt ℝ ∞
      (fun s : ℝ ↦ Real.cos s • y + Real.sin s • ((Complex.I : ℂ) • y)) t
    exact (hcos.smul contDiffAt_const).add (hsin.smul contDiffAt_const)
  refine ⟨radius, hradius, hperiodic, ?_⟩
  intro t
  obtain ⟨hinterval, htarget, hlevel⟩ := hradiusSpec t
  refine ⟨hinterval, htarget, hlevel, ?_, ?_⟩
  · obtain ⟨rerr, hrerr, _huniqueErr⟩ :=
      hvalue ε hε hεvalue' (γ t) (hγnorm t)
    obtain ⟨rroot, hrroot, huniqueRoot⟩ :=
      hroot ε hε hεroot' (γ t) (hγnorm t)
    have hradiusRoot : radius t = rroot :=
      huniqueRoot (radius t) ⟨hinterval, htarget, hlevel⟩
    have herrRoot : rerr = rroot := huniqueRoot rerr
      ⟨hrerr.1, hrerr.2.1, hrerr.2.2.1⟩
    have hradiusErr : radius t = rerr := hradiusRoot.trans herrRoot.symm
    have herr : |rerr ^ 2 - 1| ≤ Kvalue * ε ^ 2 := hrerr.2.2.2
    have herrFactor : |rerr - 1| * |rerr + 1| ≤ Kvalue * ε ^ 2 := by
      rw [show rerr ^ 2 - 1 = (rerr - 1) * (rerr + 1) by ring,
        abs_mul] at herr
      exact herr
    have hfactorLower : 1 ≤ |rerr + 1| := by
      rw [abs_of_pos (by linarith [hrerr.1.1])]
      linarith [hrerr.1.1]
    rw [hradiusErr]
    calc
      |rerr - 1| = |rerr - 1| * 1 := by ring
      _ ≤ |rerr - 1| * |rerr + 1| :=
        mul_le_mul_of_nonneg_left hfactorLower (abs_nonneg _)
      _ ≤ Kvalue * ε ^ 2 := herrFactor
  · have hbase := hradiusSpec t
    obtain ⟨ψ, hψroot, hψsmooth, _hlevelAt, _hψlevel, hψnear,
        _hderivBound, hψtangentBound⟩ :=
      hlocal ε hε hεlocal' (γ t) (hγnorm t) (radius t)
        hbase.1 hbase.2.1 hbase.2.2
    have hψnearT : ∀ᶠ s in 𝓝 t,
        ‖γ s‖ = 1 →
          ψ (γ s) ∈ Ioo (1 / 2) (3 / 2) ∧
            ε • (ψ (γ s) • γ s) ∈ saddleHorizontalChart.target ∧
            ‖ε • (ψ (γ s) • γ s)‖ ^ 2 +
              saddleGraphHeight (ε • (ψ (γ s) • γ s)) ^ 2 = ε ^ 2 ∧
            ∀ r : ℝ, r ∈ Ioo (1 / 2) (3 / 2) →
              ε • (r • γ s) ∈ saddleHorizontalChart.target →
              ‖ε • (r • γ s)‖ ^ 2 +
                saddleGraphHeight (ε • (r • γ s)) ^ 2 = ε ^ 2 →
                  r = ψ (γ s) :=
      (hγsmooth t).continuousAt hψnear
    have heq : (fun s : ℝ ↦ radius s) =ᶠ[𝓝 t]
        (fun s ↦ ψ (γ s)) := by
      filter_upwards [hψnearT] with s hs
      have hsroot := hradiusSpec s
      exact (hs (hγnorm s)).2.2.2 (radius s)
        hsroot.1 hsroot.2.1 hsroot.2.2
    have hderivEq : deriv radius t =
        fderiv ℝ ψ (γ t) (fderiv ℝ γ t 1) := by
      calc
        deriv radius t = deriv (fun s ↦ ψ (γ s)) t := heq.deriv_eq
        _ = fderiv ℝ (fun s ↦ ψ (γ s)) t 1 := rfl
        _ = fderiv ℝ ψ (γ t) (fderiv ℝ γ t 1) := by
          have hcomp := fderiv_comp t
            (hψsmooth.differentiableAt (by norm_num))
            ((hγsmooth t).differentiableAt (by norm_num))
          have hcomp' := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hcomp
          simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using hcomp'
    have htangent : inner ℝ (γ t) (fderiv ℝ γ t 1) = 0 := by
      simpa [γ] using saddleUnitCircleDirection_fderiv_one_inner_eq_zero hy t
    have hvelocityNorm : ‖fderiv ℝ γ t 1‖ = 1 := by
      simpa [γ] using saddleUnitCircleDirection_fderiv_one_norm hy t
    have hψbound := hψtangentBound (fderiv ℝ γ t 1) htangent
    rw [hderivEq]
    calc
      |fderiv ℝ ψ (γ t) (fderiv ℝ γ t 1)| ≤
          4 * Klocal * ε ^ 2 * ‖fderiv ℝ γ t 1‖ := hψbound
      _ = 4 * Klocal * ε ^ 2 := by rw [hvelocityNorm]; ring


end SteklovLean.Costa
