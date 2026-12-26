module

public import SteklovLean.Costa.PhysicalHoleSaddlePolarThreshold
public import SteklovLean.Costa.RescaledBoundaryRadialAsymptotic
public import SteklovLean.Costa.SaddleRescaledBoundaryGlobalParam

@[expose] public section

/-! The local threshold for the actual physical hole is also an exact graph
description of its topological frontier. The proof uses the position germ and
radial monotonicity of the genuine Costa immersion. -/
noncomputable section
namespace SteklovLean.Costa

open Filter Set Metric
open scoped ContDiff Topology

lemma costaPolarUnitDirection_contDiffAt (θ : ℝ) :
    ContDiffAt ℝ ∞ costaPolarUnitDirection θ := by
  have hcos : ContDiffAt ℝ ∞ (fun s : ℝ => (Real.cos s : ℂ)) θ := by
    change ContDiffAt ℝ ∞ ((Complex.ofRealCLM : ℝ → ℂ) ∘ Real.cos) θ
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp θ Real.contDiff_cos.contDiffAt
  have hsin : ContDiffAt ℝ ∞ (fun s : ℝ => (Real.sin s : ℂ)) θ := by
    change ContDiffAt ℝ ∞ ((Complex.ofRealCLM : ℝ → ℂ) ∘ Real.sin) θ
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp θ Real.contDiff_sin.contDiffAt
  change ContDiffAt ℝ ∞
    ((fun s : ℝ => (Real.cos s : ℂ)) +
      (fun s : ℝ => (Real.sin s : ℂ) * Complex.I)) θ
  exact hcos.add (hsin.mul contDiffAt_const)

/-- The Euclidean speed of a smooth radial curve in the exact polar chart is
given by its radial derivative and radius. -/
theorem costaPolarRadialLift_deriv_norm_sq (ρ : ℝ → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (θ : ℝ) :
    ‖deriv (fun s : ℝ => omega + ρ s • costaPolarUnitDirection s) θ‖ ^ 2 =
      ρ θ ^ 2 + (deriv ρ θ) ^ 2 := by
  let d : ℝ → ℂ := costaPolarUnitDirection
  let curve : ℝ → ℂ := fun s => omega + ρ s • d s
  have hdNorm : ‖d θ‖ = 1 := by
    exact costaPolarUnitDirection_norm θ
  have hdEq : d = saddleUnitCircleDirection (1 : ℂ) := by
    funext s
    simp [d, costaPolarUnitDirection, saddleUnitCircleDirection,
      Complex.real_smul]
  have hdOrthogonal : inner ℝ (d θ) (fderiv ℝ d θ 1) = 0 := by
    rw [hdEq]
    exact saddleUnitCircleDirection_fderiv_one_inner_eq_zero
      (y := (1 : ℂ)) (by norm_num) θ
  have hdDerivativeNorm : ‖fderiv ℝ d θ 1‖ = 1 := by
    rw [hdEq]
    exact saddleUnitCircleDirection_fderiv_one_norm
      (y := (1 : ℂ)) (by norm_num) θ
  have hρderiv : HasDerivAt ρ (deriv ρ θ) θ := by
    exact (hρ.contDiffAt (x := θ)).differentiableAt (by norm_num) |>.hasDerivAt
  have hdderiv : HasDerivAt d (fderiv ℝ d θ 1) θ := by
    exact (costaPolarUnitDirection_contDiffAt θ).differentiableAt
      (by norm_num) |>.hasDerivAt
  have hcurveDeriv : HasDerivAt curve
      (ρ θ • fderiv ℝ d θ 1 + deriv ρ θ • d θ) θ := by
    convert HasDerivAt.const_add omega (hρderiv.smul hdderiv) using 1
  have hcurveFderiv :
      deriv curve θ = ρ θ • fderiv ℝ d θ 1 + deriv ρ θ • d θ :=
    hcurveDeriv.deriv
  let radialPart : ℂ := deriv ρ θ • d θ
  let angularPart : ℂ := ρ θ • fderiv ℝ d θ 1
  have hpartsOrthogonal : inner ℝ radialPart angularPart = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, hdOrthogonal]
    ring
  have hpartsOrthogonal' : inner ℝ angularPart radialPart = 0 := by
    calc
      inner ℝ angularPart radialPart = inner ℝ radialPart angularPart :=
        real_inner_comm _ _
      _ = 0 := hpartsOrthogonal
  have hradialNorm : ‖radialPart‖ ^ 2 = (deriv ρ θ) ^ 2 := by
    dsimp [radialPart]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hdNorm]
    simp [sq_abs]
  have hangularNorm : ‖angularPart‖ ^ 2 = (ρ θ) ^ 2 := by
    dsimp [angularPart]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hdDerivativeNorm]
    simp [sq_abs]
  have hpythagorean : ‖angularPart + radialPart‖ ^ 2 =
      ‖radialPart‖ ^ 2 + ‖angularPart‖ ^ 2 := by
    rw [norm_add_sq_real, hpartsOrthogonal']
    ring
  calc
    ‖deriv (fun s : ℝ => omega + ρ s • costaPolarUnitDirection s) θ‖ ^ 2 =
        ‖angularPart + radialPart‖ ^ 2 := by
          change ‖deriv curve θ‖ ^ 2 = ‖angularPart + radialPart‖ ^ 2
          rw [hcurveFderiv]
    _ = ‖radialPart‖ ^ 2 + ‖angularPart‖ ^ 2 := hpythagorean
    _ = ρ θ ^ 2 + (deriv ρ θ) ^ 2 := by rw [hradialNorm, hangularNorm]; ring

/-- On every sufficiently short saddle ray, the actual physical frontier has
exactly one point. Its radius is the threshold radius for the invariant scale.
All radii lie inside the regular source chart, where the invariant scale is
proved equal to the norm of the Costa immersion. -/
theorem costaPhysicalHole_radialFrontier_iff_root
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧
      R ≤ costaEuclideanPositionSqRadialRadius ∧
      R ≤ 1 / 4 ∧
      ε₀ ≤ costaPhysicalHoleFrontierRadius hHM ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
        ∃ tε : ℝ, tε ∈ Ioo 0 R ∧
          costaInvariantTorusSaddleScale
            (costaTorusProjection (omega + tε • y)) = ε ∧
          ‖costaEuclideanCover (omega + tε • y)‖ = ε ∧
          ∀ t : ℝ, t ∈ Ioo 0 R →
            (costaTorusProjection (omega + t • y) ∈
              frontier (costaPhysicalHoleDomain ε) ↔ t = tε) := by
  obtain ⟨R, εbase, hR, hεbase, hRrad, hRquarter, hthreshold⟩ :=
    costaPhysicalHole_radialThreshold hHM
  let ε₀ := min εbase (costaPhysicalHoleFrontierRadius hHM)
  have hε₀ : 0 < ε₀ :=
    lt_min hεbase (costaPhysicalHoleFrontierRadius_pos hHM)
  refine ⟨R, ε₀, hR, hε₀, hRrad, hRquarter, min_le_right _ _, ?_⟩
  intro ε hε hεsmall y hy
  have hεbase' : ε < εbase := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεfront : ε < costaPhysicalHoleFrontierRadius hHM :=
    lt_of_lt_of_le hεsmall (min_le_right _ _)
  obtain ⟨tε, htε, hscaleRoot, hnormRoot, _hdomain, hscalePosition⟩ :=
    hthreshold ε hε hεbase' y hy
  refine ⟨tε, htε, hscaleRoot, hnormRoot, ?_⟩
  intro t ht
  let z : ℂ := omega + t • y
  let q : CostaParameterTorus := costaTorusProjection z
  have hzball : z ∈ ball omega costaEuclideanPositionSqRadialRadius := by
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖(omega + t • y) - omega‖ < costaEuclideanPositionSqRadialRadius
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hy]
    simpa only [mul_one] using ht.2.trans_le hRrad
  have hzreg : z ∈ costaRegularParameters :=
    (costaEuclideanPositionSq_exists_radial_regular_radius).choose_spec.2 z hzball |>.1
  have hqreg : q ∈ costaRegularTorusDomain :=
    (mem_costaRegularTorusDomain z).mpr hzreg
  have hposition : costaTorusPositionNorm q =
      ‖costaEuclideanCover z‖ := costaTorusPositionNorm_coe hzreg
  have hfrontNorm : q ∈ frontier (costaPhysicalHoleDomain ε) ↔
      ‖costaEuclideanCover z‖ = ε := by
    rw [costaPhysicalHoleDomain_frontier_eq_sphere hHM ε hε hεfront]
    simp only [Set.mem_ofPred_eq, hqreg, true_and, hposition]
  have htεpos : tε ∈ Ioo 0 costaEuclideanPositionSqRadialRadius :=
    ⟨htε.1, lt_of_lt_of_le htε.2 hRrad⟩
  have htpos : t ∈ Ioo 0 costaEuclideanPositionSqRadialRadius :=
    ⟨ht.1, lt_of_lt_of_le ht.2 hRrad⟩
  constructor
  · intro hfront
    have hnormt : ‖costaEuclideanCover z‖ = ε := hfrontNorm.mp hfront
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono := costaEuclideanPosition_radial_strictMonoOn
        y hy htpos htεpos hlt
      change ‖costaEuclideanCover z‖ <
        ‖costaEuclideanCover (omega + tε • y)‖ at hmono
      rw [hnormt, hnormRoot] at hmono
      exact (lt_irrefl ε) hmono
    · have hmono := costaEuclideanPosition_radial_strictMonoOn
        y hy htεpos htpos hgt
      change ‖costaEuclideanCover (omega + tε • y)‖ <
        ‖costaEuclideanCover z‖ at hmono
      rw [hnormRoot, hnormt] at hmono
      exact (lt_irrefl ε) hmono
  · intro heq
    subst t
    apply hfrontNorm.mpr
    exact hnormRoot

/-- The local implicit-function descriptions of the genuine physical
frontier glue to one smooth periodic radial function in the exact
saddle-centered polar chart. The gluing uses the already-proved uniqueness of
the frontier point on each ray. -/
theorem costaPhysicalHoleBoundary_exists_global_smooth_polar_radius
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧
      R ≤ costaEuclideanPositionSqRadialRadius ∧
      R ≤ 1 / 4 ∧
      ε₀ ≤ costaPhysicalHoleFrontierRadius hHM ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ θ : ℝ, radius (θ + 2 * Real.pi) = radius θ) ∧
          ∀ θ : ℝ,
            (radius θ ∈ Ioo 0 R ∧
            costaInvariantTorusSaddleScale
              (costaTorusProjection
                (omega + radius θ • costaPolarUnitDirection θ)) = ε ∧
            ‖costaEuclideanCover
              (omega + radius θ • costaPolarUnitDirection θ)‖ = ε ∧
            costaTorusProjection
              (omega + radius θ • costaPolarUnitDirection θ) ∈
                frontier (costaPhysicalHoleDomain ε)) ∧
            ∀ t : ℝ, t ∈ Ioo 0 R →
              (costaTorusProjection
                (omega + t • costaPolarUnitDirection θ) ∈
                  frontier (costaPhysicalHoleDomain ε) ↔ t = radius θ) := by
  obtain ⟨R, ε₀, hR, hε₀, hRrad, hRquarter, hεfrontier, hfrontier⟩ :=
    costaPhysicalHole_radialFrontier_iff_root hHM
  refine ⟨R, ε₀, hR, hε₀, hRrad, hRquarter, hεfrontier, ?_⟩
  intro ε hε hεsmall
  let γ : ℝ → ℂ := fun θ =>
    (Real.cos θ : ℂ) + Real.sin θ * Complex.I
  have hγnorm (θ : ℝ) : ‖γ θ‖ = 1 := by
    simp [γ]
  let rootExists : ∀ y : ℂ, ‖y‖ = 1 →
      ∃ t : ℝ, t ∈ Ioo 0 R ∧
        costaInvariantTorusSaddleScale
          (costaTorusProjection (omega + t • y)) = ε ∧
        ‖costaEuclideanCover (omega + t • y)‖ = ε ∧
        costaTorusProjection (omega + t • y) ∈
          frontier (costaPhysicalHoleDomain ε) := by
    intro y hy
    obtain ⟨t, ht, hscale, _hnorm, hfrontiff⟩ :=
      hfrontier ε hε hεsmall y hy
    exact ⟨t, ht, hscale, _hnorm, (hfrontiff t ht).2 rfl⟩
  let rootAt : ∀ y : ℂ, ‖y‖ = 1 → ℝ :=
    fun y hy => Classical.choose (rootExists y hy)
  have rootAt_spec (y : ℂ) (hy : ‖y‖ = 1) :
      rootAt y hy ∈ Ioo 0 R ∧
        costaInvariantTorusSaddleScale
          (costaTorusProjection (omega + rootAt y hy • y)) = ε ∧
        ‖costaEuclideanCover (omega + rootAt y hy • y)‖ = ε ∧
        costaTorusProjection (omega + rootAt y hy • y) ∈
          frontier (costaPhysicalHoleDomain ε) :=
    Classical.choose_spec (rootExists y hy)
  let radius : ℝ → ℝ := fun θ => rootAt (γ θ) (hγnorm θ)
  have radius_spec (θ : ℝ) :
      radius θ ∈ Ioo 0 R ∧
        costaInvariantTorusSaddleScale
          (costaTorusProjection (omega + radius θ • γ θ)) = ε ∧
        ‖costaEuclideanCover (omega + radius θ • γ θ)‖ = ε ∧
        costaTorusProjection (omega + radius θ • γ θ) ∈
          frontier (costaPhysicalHoleDomain ε) :=
    rootAt_spec (γ θ) (hγnorm θ)
  have hγsmooth (θ : ℝ) : ContDiffAt ℝ ∞ γ θ := by
    have hcos : ContDiffAt ℝ ∞ (fun s : ℝ => (Real.cos s : ℂ)) θ := by
      change ContDiffAt ℝ ∞ ((Complex.ofRealCLM : ℝ → ℂ) ∘ Real.cos) θ
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp θ Real.contDiff_cos.contDiffAt
    have hsin : ContDiffAt ℝ ∞ (fun s : ℝ => (Real.sin s : ℂ)) θ := by
      change ContDiffAt ℝ ∞ ((Complex.ofRealCLM : ℝ → ℂ) ∘ Real.sin) θ
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp θ Real.contDiff_sin.contDiffAt
    change ContDiffAt ℝ ∞
      ((fun s : ℝ => (Real.cos s : ℂ)) +
        (fun s : ℝ => (Real.sin s : ℂ) * Complex.I)) θ
    exact hcos.add (hsin.mul contDiffAt_const)
  have hradiusAt (θ₀ : ℝ) : ContDiffAt ℝ ∞ radius θ₀ := by
    obtain ⟨ψ, hψroot, hψsmooth, hψnear, _hψlocalFrontier⟩ :=
      costaPhysicalHoleBoundary_smooth_local_ray_parameter hHM ε hε
        (hεsmall.trans_le hεfrontier)
        (γ θ₀) (hγnorm θ₀) (radius θ₀)
        ⟨(radius_spec θ₀).1.1,
          lt_of_lt_of_le (radius_spec θ₀).1.2 hRrad⟩
        (radius_spec θ₀).2.2.2
    have hψrange : ∀ᶠ v in 𝓝 (γ θ₀), ψ v ∈ Ioo 0 R :=
      hψsmooth.continuousAt (isOpen_Ioo.mem_nhds (by
        rw [hψroot]
        exact (radius_spec θ₀).1))
    have hγnear : ∀ᶠ θ in 𝓝 θ₀,
        ‖γ θ‖ = 1 →
          ψ (γ θ) ∈ Ioo 0 costaEuclideanPositionSqRadialRadius ∧
          ∃ q : CostaParameterTorus,
            q ∈ frontier (costaPhysicalHoleDomain ε) ∧
              q = costaTorusProjection (omega + ψ (γ θ) • γ θ) :=
      (hγsmooth θ₀).continuousAt hψnear
    have hψrangeAlong : ∀ᶠ θ in 𝓝 θ₀, ψ (γ θ) ∈ Ioo 0 R :=
      (hγsmooth θ₀).continuousAt hψrange
    have heq : (fun θ : ℝ => radius θ) =ᶠ[𝓝 θ₀]
        (fun θ => ψ (γ θ)) := by
      filter_upwards [hγnear, hψrangeAlong] with θ hnear hrange
      have hnear' := hnear (hγnorm θ)
      obtain ⟨_hinterval, q, hqfront, hqeq⟩ := hnear'
      obtain ⟨troot, hroot, _hscale, _hnorm, hfrontiff⟩ :=
        hfrontier ε hε hεsmall (γ θ) (hγnorm θ)
      have hψinR : ψ (γ θ) ∈ Ioo 0 R := hrange
      have hψeq : ψ (γ θ) = troot := (hfrontiff _ hψinR).mp (by
        simpa only [hqeq] using hqfront)
      have hradiusEq : radius θ = troot := by
        exact (hfrontiff _ (radius_spec θ).1).mp (radius_spec θ).2.2.2
      exact hradiusEq.trans hψeq.symm
    have hcomp : ContDiffAt ℝ ∞ (fun θ => ψ (γ θ)) θ₀ :=
      hψsmooth.comp θ₀ (hγsmooth θ₀)
    exact hcomp.congr_of_eventuallyEq heq
  have hradius : ContDiff ℝ ∞ radius :=
    contDiff_iff_contDiffAt.mpr hradiusAt
  refine ⟨radius, hradius, ?_, ?_⟩
  · intro θ
    have hdir : γ (θ + 2 * Real.pi) = γ θ := by
      dsimp [γ]
      rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
    simp [radius, hdir]
  · intro θ
    constructor
    · simpa [γ, costaPolarUnitDirection] using radius_spec θ
    · intro t ht
      obtain ⟨tε, htε, _hscale, _hnorm, hrootiff⟩ :=
        hfrontier ε hε hεsmall (costaPolarUnitDirection θ)
          (costaPolarUnitDirection_norm θ)
      have hradiusEq : radius θ = tε :=
        (hrootiff (radius θ) (radius_spec θ).1).mp (radius_spec θ).2.2.2
      calc
        _ ↔ t = tε := hrootiff t ht
        _ ↔ t = radius θ := by rw [hradiusEq.symm]

end SteklovLean.Costa
